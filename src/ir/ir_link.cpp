// MIT License, see LICENSE
// Copyright (c) 2026 Rysana, Inc.

#include "ir/ir_link.h"

#include <algorithm>
#include <cstring>

#include "support/hash.h"
#include "support/parallel.h"

namespace Ftl::IR {

namespace {

constexpr char ir_magic[8] = {'F', 'T', 'L', 'C', '-', 'I', 'R', '1'};
constexpr u32 ir_version = 2;

struct BinWriter {
    String out;
    void u8v(u8 v) { out.push_back(char(v)); }
    void u16v(u16 v) {
        char b[2];
        std::memcpy(b, &v, 2);
        out.append(b, 2);
    }
    void u32v(u32 v) {
        char b[4];
        std::memcpy(b, &v, 4);
        out.append(b, 4);
    }
    void i32v(i32 v) { u32v(u32(v)); }
    void u64v(u64 v) {
        char b[8];
        std::memcpy(b, &v, 8);
        out.append(b, 8);
    }
    void i64v(i64 v) { u64v(u64(v)); }
    void f32v(f32 v) {
        u32 u;
        std::memcpy(&u, &v, 4);
        u32v(u);
    }
    void bytes(const void* p, usize n) {
        if (n) out.append(static_cast<const char*>(p), n);
    }
    void str(StringView s) {
        u32v(u32(s.size()));
        bytes(s.data(), s.size());
    }
};

struct BinReader {
    const u8* p = nullptr;
    const u8* end = nullptr;
    bool bad = false;

    BinReader(StringView sv)
        : p(reinterpret_cast<const u8*>(sv.data())), end(reinterpret_cast<const u8*>(sv.data()) + sv.size()) {}

    bool need(usize n) {
        if (usize(end - p) < n) {
            bad = true;
            return false;
        }
        return true;
    }
    u8 u8v() { return need(1) ? *p++ : 0; }
    u16 u16v() {
        u16 v = 0;
        if (need(2)) std::memcpy(&v, p, 2), p += 2;
        return v;
    }
    u32 u32v() {
        u32 v = 0;
        if (need(4)) std::memcpy(&v, p, 4), p += 4;
        return v;
    }
    i32 i32v() { return i32(u32v()); }
    u64 u64v() {
        u64 v = 0;
        if (need(8)) std::memcpy(&v, p, 8), p += 8;
        return v;
    }
    i64 i64v() { return i64(u64v()); }
    f32 f32v() {
        u32 u = u32v();
        f32 v = 0;
        std::memcpy(&v, &u, 4);
        return v;
    }
    StringView view(usize n) {
        if (!need(n)) return {};
        StringView sv(reinterpret_cast<const char*>(p), n);
        p += n;
        return sv;
    }
    String str() {
        u32 n = u32v();
        return String(view(n));
    }
    StringView str_view() {
        u32 n = u32v();
        return view(n);
    }
};

// Pack/unpack bitflags of Function and Inst cleanly without depending on bitfield layout.
u32 pack_func_flags(const Function& f) {
    u32 bits = 0;
    auto put = [&](u32 b, bool v) { if (v) bits |= u32{1} << b; };
    put(0, f.is_runtime);
    put(1, f.c_runtime);
    put(2, f.fnptr_thunk);
    put(3, f.fnptr_unchecked);
    put(4, f.undefined);
    put(5, f.may_rem);
    put(6, f.may_div);
    put(7, f.grows);
    put(8, f.vec_alloc);
    put(9, f.calls_vec_alloc);
    put(10, f.user_body);
    put(11, f.stack_vectors);
    put(12, f.declared_inline);
    put(13, f.in_class);
    put(14, f.tmpl_inst);
    put(15, f.always_inline);
    put(16, f.raises_isa);
    put(17, f.byte_loop);
    put(18, f.o0_vector);
    put(19, f.calls_setjmp);
    put(20, f.weak_inline);
    put(21, f.no_popcnt);
    put(22, f.exc_entry_clear);
    put(23, f.keeps_exc_flag);
    put(24, f.exc_always);
    put(25, f.avx512_target);
    put(26, f.naked_asm);
    put(27, f.reg_ret);
    put(28, f.has_call_hi);
    put(29, f.ret_bool);
    put(30, f.float_selects);
    put(31, f.constant_p);
    return bits;
}

void unpack_func_flags(Function& f, u32 bits) {
    auto get = [&](u32 b) -> bool { return (bits >> b) & 1u; };
    f.is_runtime = get(0);
    f.c_runtime = get(1);
    f.fnptr_thunk = get(2);
    f.fnptr_unchecked = get(3);
    f.undefined = get(4);
    f.may_rem = get(5);
    f.may_div = get(6);
    f.grows = get(7);
    f.vec_alloc = get(8);
    f.calls_vec_alloc = get(9);
    f.user_body = get(10);
    f.stack_vectors = get(11);
    f.declared_inline = get(12);
    f.in_class = get(13);
    f.tmpl_inst = get(14);
    f.always_inline = get(15);
    f.raises_isa = get(16);
    f.byte_loop = get(17);
    f.o0_vector = get(18);
    f.calls_setjmp = get(19);
    f.weak_inline = get(20);
    f.no_popcnt = get(21);
    f.exc_entry_clear = get(22);
    f.keeps_exc_flag = get(23);
    f.exc_always = get(24);
    f.avx512_target = get(25);
    f.naked_asm = get(26);
    f.reg_ret = get(27);
    f.has_call_hi = get(28);
    f.ret_bool = get(29);
    f.float_selects = get(30);
    f.constant_p = get(31);
}

u32 pack_inst_flags(const Inst& i) {
    u32 bits = 0;
    auto put = [&](u32 b, bool v) { if (v) bits |= u32{1} << b; };
    put(0, i.mem_signed);
    put(1, i.dead);
    put(2, i.nsw);
    put(3, i.inbounds);
    put(4, i.unpredictable);
    put(5, i.extent);
    put(6, i.crossing);
    put(7, i.int_addr);
    put(8, i.call_copy);
    put(9, i.musttail);
    put(10, i.fresh);
    put(11, i.lifetime);
    put(12, i.boolean);
    return bits;
}

void unpack_inst_flags(Inst& i, u32 bits) {
    auto get = [&](u32 b) -> bool { return (bits >> b) & 1u; };
    i.mem_signed = get(0);
    i.dead = get(1);
    i.nsw = get(2);
    i.inbounds = get(3);
    i.unpredictable = get(4);
    i.extent = get(5);
    i.crossing = get(6);
    i.int_addr = get(7);
    i.call_copy = get(8);
    i.musttail = get(9);
    i.fresh = get(10);
    i.lifetime = get(11);
    i.boolean = get(12);
}

u8 pack_block_flags(const Block& b) {
    u8 bits = 0;
    if (b.cold) bits |= 1u << 0;
    if (b.dispatch) bits |= 1u << 1;
    if (b.hint_cold) bits |= 1u << 2;
    if (b.vector_loop) bits |= 1u << 3;
    if (b.in_handler) bits |= 1u << 4;
    if (b.lane_rest) bits |= 1u << 5;
    if (b.likely_case) bits |= 1u << 6;
    return bits;
}

void unpack_block_flags(Block& b, u8 bits) {
    b.cold = (bits >> 0) & 1u;
    b.dispatch = (bits >> 1) & 1u;
    b.hint_cold = (bits >> 2) & 1u;
    b.vector_loop = (bits >> 3) & 1u;
    b.in_handler = (bits >> 4) & 1u;
    b.lane_rest = (bits >> 5) & 1u;
    b.likely_case = (bits >> 6) & 1u;
}

void write_func_header(BinWriter& w, const Function& f, const FuncLinkMeta& fm) {
    w.str(f.name);
    w.str(fm.link_sym);
    w.u8v(u8(fm.kind));
    w.u8v(u8(fm.disp_kind));
    u16 mflags = 0;
    if (fm.is_main) mflags |= 1u << 0;
    if (fm.is_tu_init) mflags |= 1u << 1;
    if (fm.is_tu_tls_fini) mflags |= 1u << 2;
    if (fm.is_pure) mflags |= 1u << 3;
    if (fm.is_sret) mflags |= 1u << 4;
    if (fm.fp_noproto) mflags |= 1u << 5;
    if (fm.is_weak_undef) mflags |= 1u << 6;
    if (!f.blocks.empty()) mflags |= 1u << 7;
    if (fm.fp_can_wide) mflags |= 1u << 8;
    if (fm.is_extern_c) mflags |= 1u << 9;
    if (!fm.fp_params.empty()) mflags |= 1u << 10;
    w.u16v(mflags);
    if (fm.disp_kind != DispKind::None) {
        w.str(fm.disp_key);
        w.str(fm.aux_key);
        w.u32v(fm.cid_offset);
        w.i32v(fm.default_fn);
        w.u8v(fm.self_param);
    }
    if (fm.is_tu_init) w.u32v(fm.init_prio);
    if (!fm.fp_params.empty()) {
        w.u16v(u16(fm.fp_params.size()));
        for (const auto& [pidx, sk] : fm.fp_params) w.u16v(pidx), w.str(sk);
    }

    w.u8v(u8(f.ret_ty));
    w.u32v(u32(f.params.size()));
    for (Ty t : f.params) w.u8v(u8(t));
    w.u32v(pack_func_flags(f));
    w.u16v(f.attrs);
    w.u32v(f.align);
    w.u64v(f.target_isa);
    w.u64v(f.low_isa);
    w.u32v(f.sret_size);
    w.u32v(f.late_size);
    w.u8v(f.ret_align);
    w.u8v(u8(f.dispatch_arg));
    w.u16v(f.dispatch_targets);
    w.u32v(f.decl_line);
    w.u32v(u32(f.ret_pieces.size()));
    for (const Function::RetPiece& rp : f.ret_pieces) {
        w.u8v(rp.offset), w.u8v(u8(rp.mem)), w.u8v(u8(rp.sign));
    }
    w.u32v(u32(f.arg_pieces.size()));
    for (const Function::ArgPiece& ap : f.arg_pieces) {
        w.u8v(ap.param), w.u8v(ap.align);
        w.u8v(ap.p.offset), w.u8v(u8(ap.p.mem)), w.u8v(u8(ap.p.sign));
    }
    w.u32v(u32(f.restrict_params.size()));
    for (u8 x : f.restrict_params) w.u8v(x);
    w.u32v(u32(f.deref_params.size()));
    for (u32 x : f.deref_params) w.u32v(x);
}

void write_func_body(BinWriter& w, const Function& f, const UnorderedMap<const Function*, u32>& fn_index,
                     const Vec<i32>& glob_remap, const Vec<i32>& str_remap,
                     const UnorderedMap<u32, u32>* dbg_map = nullptr) {
    BinWriter bw;
    bw.i32v(f.next_id);
    bw.u32v(u32(f.switches.size()));
    for (const SwitchTable& st : f.switches) {
        bw.u32v(st.begin), bw.u32v(st.end), bw.u8v(u8(st.in_range)), bw.u32v(st.weights);
    }
    bw.u32v(u32(f.switch_cases.size()));
    for (const SwitchCase& sc : f.switch_cases) {
        bw.u64v(sc.lo), bw.u64v(sc.hi), bw.u32v(sc.succ);
    }
    bw.u32v(u32(f.switch_weights.size()));
    for (f32 sw : f.switch_weights) bw.f32v(sw);
    bw.u32v(u32(f.local_consts.size()));
    for (const Vec<u8>& lc : f.local_consts) {
        bw.u32v(u32(lc.size()));
        bw.bytes(lc.data(), lc.size());
    }
    bw.u32v(u32(f.fnptr_table.size()));
    for (const Function* target : f.fnptr_table) {
        auto it = fn_index.find(target);
        bw.u32v(it != fn_index.end() ? it->second : UINT32_MAX);
    }
    bw.u32v(u32(f.blocks.size()));
    for (const Block* b : f.blocks) {
        bw.i32v(b->id);
        bw.u8v(pack_block_flags(*b));
        bw.u32v(u32(b->succs.size()));
        for (const Block* s : b->succs) bw.i32v(s->id);
        bw.u32v(u32(b->preds.size()));
        for (const Block* pr : b->preds) bw.i32v(pr->id);
        bw.u32v(u32(b->insts.size()));
        for (const Inst* i : b->insts) {
            bw.u8v(u8(i->op));
            bw.u8v(u8(i->ty));
            bw.u8v(u8(i->mem));
            bw.u8v(i->tbaa);
            bw.u8v(i->align_log);
            bw.u16v(u16(pack_inst_flags(*i)));
            bw.i32v(i->id);
            if (i->op == Op::Call) {
                auto it = fn_index.find(i->callee);
                bw.u64v(it != fn_index.end() ? u64(it->second) : UINT64_MAX);
            } else if (i->op == Op::GlobalAddr || (i->op == Op::VConst && i->imm >= 0)) {
                i64 gi = (i->imm >= 0 && usize(i->imm) < glob_remap.size()) ? glob_remap[usize(i->imm)] : i->imm;
                bw.i64v(gi);
            } else if (i->op == Op::StrAddr) {
                i64 si = (i->imm >= 0 && usize(i->imm) < str_remap.size()) ? str_remap[usize(i->imm)] : i->imm;
                bw.i64v(si);
            } else if (i->op == Op::Syscall
                       && (asm_imm_kind(i->imm) == AsmOp::Blob || asm_imm_kind(i->imm) == AsmOp::NakedBlob)) {
                i64 arg = asm_imm_arg(i->imm);
                i64 dual = arg & asm_blob_dual;
                i64 raw = arg & ~asm_blob_dual;
                i64 si = (raw >= 0 && usize(raw) < str_remap.size()) ? str_remap[usize(raw)] : raw;
                bw.i64v(asm_imm(asm_imm_kind(i->imm), si | dual));
            } else {
                bw.i64v(i->imm);
            }
            bw.u32v(u32(i->ops.size()));
            for (const Inst* op : i->ops) bw.i32v(op ? op->id : -1);
        }
    }
    if (dbg_map) {
        u32 nz = 0;
        for (u32 ln : f.lines) if (ln) ++nz;
        bw.u32v(nz);
        for (usize k = 0; k < f.lines.size(); ++k) {
            u32 ln = f.lines[k];
            if (!ln) continue;
            u32 raw = ln & ~body_line_flag;
            u32 mapped = 0;
            if (auto dit = dbg_map->find(raw); dit != dbg_map->end() && dit->second)
                mapped = dit->second | (ln & body_line_flag);
            bw.u32v(u32(k));
            bw.u32v(mapped);
        }
    }
    w.u32v(u32(bw.out.size()));
    w.bytes(bw.out.data(), bw.out.size());
}

struct ParsedFuncHeader {
    StringView name;
    StringView link_sym;
    StringView disp_key;
    StringView aux_key;
    StringView body_slice;
    ThinVec<Ty> params;
    SmallVec<Function::RetPiece, 2> ret_pieces;
    ThinVec<Function::ArgPiece> arg_pieces;
    ThinVec<u8> restrict_params;
    ThinVec<u32> deref_params;
    Vec<Pair<u16, StringView>> fp_params;
    u64 key_hash = 0;
    u64 target_isa = 0, low_isa = 0;
    u32 name_off = 0, name_len = 0;
    u32 sym_off = 0, sym_len = 0;
    u32 flags = 0;
    u32 align = 0;
    u32 sret_size = 0, late_size = 0;
    u32 decl_line = 0;
    u32 cid_offset = 0;
    u32 init_prio = 0;
    i32 default_fn = -1;
    u16 attrs = 0;
    u16 dispatch_targets = 0;
    LinkKind kind = LinkKind::Strong;
    DispKind disp_kind = DispKind::None;
    Ty ret_ty = Ty::None;
    u8 ret_align = 1;
    u8 self_param = 0;
    i8 dispatch_arg = -1;
    bool has_body = false;
    bool is_main = false;
    bool is_tu_init = false;
    bool is_tu_tls_fini = false;
    bool is_pure = false;
    bool is_sret = false;
    bool fp_noproto = false;
    bool is_weak_undef = false;
    bool fp_can_wide = false;
    bool is_extern_c = false;
};

struct ParsedGlobal {
    StringView name;
    StringView link_sym;
    StringView section_name;
    StringView data_slice;
    Vec<Global::Reloc> relocs;
    u64 key_hash = 0;
    u32 name_off = 0, name_len = 0;
    u32 sym_off = 0, sym_len = 0;
    u32 size = 0, align = 8;
    LinkKind kind = LinkKind::Strong;
    bool zero = true, tls = false, lazy_guard = false, readonly = false;
};

struct ParsedFpEntry {
    i64 local_id = 0;
    StringView sig_key;
    u32 func_idx = 0;
    bool is_weak = false;
    bool can_wide = false;
};

struct ParsedPolyBase {
    StringView base_key;
    u32 offset = 0;
    u32 cid_offset = 0;
    bool is_public = true;
    bool is_ambiguous = false;
};

struct ParsedPolyVOverride {
    StringView vdisp_key;
    u32 target_func_idx = 0;
    i64 this_delta = 0;
    i64 covar_delta = 0;
    RebaseMeta rebase;
    bool covar_is_ptr = false;
};

struct ParsedPolyClass {
    i32 local_cid = 0;
    StringView type_key;
    StringView type_info_sym;
    u32 size = 0, align = 8, cid_offset = 0;
    i32 ddel_func_idx = -1, mdel_func_idx = -1;
    bool has_objects = false;
    Vec<VBaseRegionMeta> vbase_regions;
    Vec<ParsedPolyBase> bases;
    Vec<ParsedPolyVOverride> voverrides;
};

struct ParsedExcBase {
    StringView base_key;
    i64 code = 0;
};

struct ParsedExcType {
    StringView type_key;
    Vec<ParsedExcBase> catchable_bases;
    i32 local_id = 0;
    u32 header_size = 16;
    i32 dtor_func_idx = -1;
    bool is_ptr = false, is_void_ptr = false, ptr_const = false;
};

struct ParsedCallableInvoke {
    StringView wrap_key;
    i64 local_neg_id = 0;
    u32 invoke_func_idx = 0;
};

struct ParsedUnit {
    String fallback_reason;
    String key_buf;
    Vec<StringView> strings;
    Vec<ParsedGlobal> globals;
    Vec<ParsedFuncHeader> funcs;
    Vec<InstIdReloc> inst_relocs;
    Vec<GlobalIdReloc> global_id_relocs;
    Vec<ParsedFpEntry> fp_entries;
    Vec<ParsedPolyClass> poly_classes;
    Vec<ParsedExcType> exc_types;
    Vec<CallableEntryMeta> callables;
    Vec<ParsedCallableInvoke> callable_invokes;
    Vec<WeakAddrMeta> weak_addrs;
    Vec<WeakInitMeta> weak_inits;
    Vec<Pair<u32, u32>> tu_inits;
    Vec<StringView> dbg_files;
    Vec<Pair<u32, u32>> dbg_locs;
    // Per-function index into inst_relocs (sorted by func_idx)
    UnorderedMap<u32, Vec<usize>> relocs_by_fn;
    i32 exc_flag_global = -1;
    i32 first_fn_id = 16;
    i32 tu_tls_fini = -1;
    bool ok = false;
    bool cxx = false, has_coroutines = false, gnu_vectors = false, has_debug = false;
};

static inline u64 hash_sym_sv(StringView s) {
    u64 h = std::hash<StringView>{}(s);
    return h ? h : 1;
}

template <class V>
struct FlatSymMap {
    struct Entry {
        u64 hash = 0;
        StringView key;
        V val{};
    };
    Vec<Entry> tab;
    usize used = 0;
    void reserve(usize n) {
        usize cap = 64;
        while (cap < n * 2) cap <<= 1;
        if (cap > tab.size()) rehash(cap);
    }
    void rehash(usize cap) {
        Vec<Entry> next(cap);
        usize mask = cap - 1;
        for (Entry& e : tab) {
            if (!e.hash) continue;
            usize i = usize(e.hash) & mask;
            while (next[i].hash) i = (i + 1) & mask;
            next[i] = std::move(e);
        }
        tab.swap(next);
    }
    Pair<Entry*, bool> try_emplace(StringView key, u64 h) {
        if ((used + 1) * 10 >= tab.size() * 7) rehash(tab.empty() ? 64 : tab.size() * 2);
        usize mask = tab.size() - 1;
        usize i = usize(h) & mask;
        while (true) {
            Entry& e = tab[i];
            if (!e.hash) {
                e.hash = h;
                e.key = key;
                ++used;
                return {&e, true};
            }
            if (e.hash == h && e.key == key) return {&e, false};
            i = (i + 1) & mask;
        }
    }
    Entry* find(StringView key, u64 h) {
        if (tab.empty()) return nullptr;
        usize mask = tab.size() - 1;
        usize i = usize(h) & mask;
        while (true) {
            Entry& e = tab[i];
            if (!e.hash) return nullptr;
            if (e.hash == h && e.key == key) return &e;
            i = (i + 1) & mask;
        }
    }
    Entry* find(StringView key) { return find(key, hash_sym_sv(key)); }
};

bool parse_ir_unit_header(StringView blob, ParsedUnit& u) {
    BinReader r(blob);
    if (r.view(8) != StringView(ir_magic, 8)) return false;
    if (r.u32v() != ir_version) return false;
    u.fallback_reason = r.str();
    if (!u.fallback_reason.empty()) {
        u.ok = true;
        return true;
    }
    u8 uflags = r.u8v();
    u.cxx = (uflags & 1u) != 0;
    u.has_coroutines = (uflags & 2u) != 0;
    u.gnu_vectors = (uflags & 4u) != 0;
    u.has_debug = (uflags & 8u) != 0;
    u.exc_flag_global = r.i32v();
    u.first_fn_id = r.i32v();
    u.tu_tls_fini = r.i32v();

    u32 n_str = r.u32v();
    u.strings.resize(n_str);
    for (u32 i = 0; i < n_str; ++i) u.strings[i] = r.str_view();

    u32 n_glob = r.u32v();
    u.globals.resize(n_glob);
    u.key_buf.reserve(min<usize>(blob.size() / 4 + 4096, usize{2} << 20));
    auto intern_key = [&](StringView sv, u32& off, u32& len) {
        off = u32(u.key_buf.size());
        len = u32(sv.size());
        if (!sv.empty()) u.key_buf.append(sv.data(), sv.size());
    };
    for (u32 i = 0; i < n_glob; ++i) {
        ParsedGlobal& g = u.globals[i];
        StringView nm = r.str_view();
        StringView ls = r.str_view();
        intern_key(nm, g.name_off, g.name_len);
        intern_key(ls, g.sym_off, g.sym_len);
        g.key_hash = hash_sym_sv(ls.empty() ? nm : ls);
        g.kind = LinkKind(r.u8v());
        g.section_name = r.str_view();
        g.size = r.u32v();
        g.align = r.u32v();
        u8 gf = r.u8v();
        g.zero = (gf & 1u) != 0;
        g.tls = (gf & 2u) != 0;
        g.lazy_guard = (gf & 4u) != 0;
        g.readonly = (gf & 8u) != 0;
        u32 dlen = r.u32v();
        g.data_slice = r.view(dlen);
        u32 nrel = r.u32v();
        g.relocs.resize(nrel);
        for (u32 k = 0; k < nrel; ++k) {
            g.relocs[k].offset = r.u32v();
            g.relocs[k].string_index = r.i32v();
            g.relocs[k].global_index = r.i32v();
            g.relocs[k].addend = r.i64v();
        }
    }

    u32 n_fn = r.u32v();
    u.funcs.resize(n_fn);
    for (u32 i = 0; i < n_fn; ++i) {
        ParsedFuncHeader& fh = u.funcs[i];
        StringView nm = r.str_view();
        StringView ls = r.str_view();
        intern_key(nm, fh.name_off, fh.name_len);
        intern_key(ls, fh.sym_off, fh.sym_len);
        fh.key_hash = hash_sym_sv(ls.empty() ? nm : ls);
        fh.kind = LinkKind(r.u8v());
        fh.disp_kind = DispKind(r.u8v());
        u16 mf = r.u16v();
        fh.is_main = (mf & (1u << 0)) != 0;
        fh.is_tu_init = (mf & (1u << 1)) != 0;
        fh.is_tu_tls_fini = (mf & (1u << 2)) != 0;
        fh.is_pure = (mf & (1u << 3)) != 0;
        fh.is_sret = (mf & (1u << 4)) != 0;
        fh.fp_noproto = (mf & (1u << 5)) != 0;
        fh.is_weak_undef = (mf & (1u << 6)) != 0;
        fh.has_body = (mf & (1u << 7)) != 0;
        fh.fp_can_wide = (mf & (1u << 8)) != 0;
        fh.is_extern_c = (mf & (1u << 9)) != 0;
        if (fh.disp_kind != DispKind::None) {
            fh.disp_key = r.str_view();
            fh.aux_key = r.str_view();
            fh.cid_offset = r.u32v();
            fh.default_fn = r.i32v();
            fh.self_param = r.u8v();
        }
        if (fh.is_tu_init) fh.init_prio = r.u32v();
        if ((mf & (1u << 10)) != 0) {
            u16 nfp = r.u16v();
            fh.fp_params.reserve(nfp);
            for (u16 k = 0; k < nfp; ++k) {
                u16 pi = r.u16v();
                StringView sk = r.str_view();
                fh.fp_params.push_back({pi, sk});
            }
        }

        fh.ret_ty = Ty(r.u8v());
        u32 np = r.u32v();
        fh.params.resize(np);
        for (u32 k = 0; k < np; ++k) fh.params[k] = Ty(r.u8v());
        fh.flags = r.u32v();
        fh.attrs = r.u16v();
        fh.align = r.u32v();
        fh.target_isa = r.u64v();
        fh.low_isa = r.u64v();
        fh.sret_size = r.u32v();
        fh.late_size = r.u32v();
        fh.ret_align = r.u8v();
        fh.dispatch_arg = i8(r.u8v());
        fh.dispatch_targets = r.u16v();
        fh.decl_line = r.u32v();
        u32 nrp = r.u32v();
        for (u32 k = 0; k < nrp; ++k) {
            Function::RetPiece rp;
            rp.offset = r.u8v(), rp.mem = Ty(r.u8v()), rp.sign = r.u8v() != 0;
            fh.ret_pieces.push_back(rp);
        }
        u32 nap = r.u32v();
        for (u32 k = 0; k < nap; ++k) {
            Function::ArgPiece ap;
            ap.param = r.u8v(), ap.align = r.u8v();
            ap.p.offset = r.u8v(), ap.p.mem = Ty(r.u8v()), ap.p.sign = r.u8v() != 0;
            fh.arg_pieces.push_back(ap);
        }
        u32 nres = r.u32v();
        fh.restrict_params.resize(nres);
        for (u32 k = 0; k < nres; ++k) fh.restrict_params[k] = r.u8v();
        u32 ndef = r.u32v();
        fh.deref_params.resize(ndef);
        for (u32 k = 0; k < ndef; ++k) fh.deref_params[k] = r.u32v();

        if (fh.has_body) {
            u32 blen = r.u32v();
            fh.body_slice = r.view(blen);
        }
    }

    u32 n_ir = r.u32v();
    u.inst_relocs.resize(n_ir);
    for (u32 i = 0; i < n_ir; ++i) {
        InstIdReloc& ir = u.inst_relocs[i];
        ir.func_idx = r.u32v();
        ir.inst_id = r.i32v();
        ir.kind = IdRelocKind(r.u8v());
        ir.local_id = r.i64v();
        u.relocs_by_fn[ir.func_idx].push_back(i);
    }

    u32 n_gr = r.u32v();
    u.global_id_relocs.resize(n_gr);
    for (u32 i = 0; i < n_gr; ++i) {
        GlobalIdReloc& gr = u.global_id_relocs[i];
        gr.global_idx = r.u32v();
        gr.offset = r.u32v();
        gr.width = r.u8v();
        gr.kind = IdRelocKind(r.u8v());
        gr.local_id = r.i64v();
    }

    u32 n_fp = r.u32v();
    u.fp_entries.resize(n_fp);
    for (u32 i = 0; i < n_fp; ++i) {
        ParsedFpEntry& fp = u.fp_entries[i];
        fp.local_id = r.i64v();
        fp.func_idx = r.u32v();
        fp.sig_key = r.str_view();
        u8 ff = r.u8v();
        fp.is_weak = (ff & 1u) != 0;
        fp.can_wide = (ff & 2u) != 0;
    }

    u32 n_pc = r.u32v();
    u.poly_classes.resize(n_pc);
    for (u32 i = 0; i < n_pc; ++i) {
        ParsedPolyClass& pc = u.poly_classes[i];
        pc.local_cid = r.i32v();
        pc.type_key = r.str_view();
        pc.type_info_sym = r.str_view();
        pc.size = r.u32v();
        pc.align = r.u32v();
        pc.cid_offset = r.u32v();
        pc.ddel_func_idx = r.i32v();
        pc.mdel_func_idx = r.i32v();
        pc.has_objects = r.u8v() != 0;
        u32 nvr = r.u32v();
        pc.vbase_regions.resize(nvr);
        for (u32 k = 0; k < nvr; ++k) {
            pc.vbase_regions[k].offset = r.u32v();
            pc.vbase_regions[k].extent = r.u32v();
            pc.vbase_regions[k].ptr_offset = r.u32v();
        }
        u32 nb = r.u32v();
        pc.bases.resize(nb);
        for (u32 k = 0; k < nb; ++k) {
            pc.bases[k].base_key = r.str_view();
            pc.bases[k].offset = r.u32v();
            pc.bases[k].cid_offset = r.u32v();
            u8 bf = r.u8v();
            pc.bases[k].is_public = (bf & 1u) != 0;
            pc.bases[k].is_ambiguous = (bf & 2u) != 0;
        }
        u32 nv = r.u32v();
        pc.voverrides.resize(nv);
        for (u32 k = 0; k < nv; ++k) {
            pc.voverrides[k].vdisp_key = r.str_view();
            pc.voverrides[k].target_func_idx = r.u32v();
            pc.voverrides[k].this_delta = r.i64v();
            pc.voverrides[k].covar_delta = r.i64v();
            u8 vf = r.u8v();
            pc.voverrides[k].covar_is_ptr = (vf & 1u) != 0;
            pc.voverrides[k].rebase.active = (vf & 2u) != 0;
            pc.voverrides[k].rebase.from_vbase = (vf & 4u) != 0;
            pc.voverrides[k].rebase.to_vbase = (vf & 8u) != 0;
            if (pc.voverrides[k].rebase.active) {
                pc.voverrides[k].rebase.from_cid_off = r.u32v();
                pc.voverrides[k].rebase.from_at = r.u32v();
                pc.voverrides[k].rebase.to_ptr_off = r.u32v();
                pc.voverrides[k].rebase.to_off = r.u32v();
            }
        }
    }

    u32 n_et = r.u32v();
    u.exc_types.resize(n_et);
    for (u32 i = 0; i < n_et; ++i) {
        ParsedExcType& et = u.exc_types[i];
        et.local_id = r.i32v();
        et.type_key = r.str_view();
        et.header_size = r.u32v();
        u8 ef = r.u8v();
        et.is_ptr = (ef & 1u) != 0;
        et.is_void_ptr = (ef & 2u) != 0;
        et.ptr_const = (ef & 4u) != 0;
        et.dtor_func_idx = r.i32v();
        u32 nb = r.u32v();
        et.catchable_bases.resize(nb);
        for (u32 k = 0; k < nb; ++k) {
            et.catchable_bases[k].base_key = r.str_view();
            et.catchable_bases[k].code = r.i64v();
        }
    }

    u32 n_wa = r.u32v();
    u.weak_addrs.resize(n_wa);
    for (u32 i = 0; i < n_wa; ++i) {
        u.weak_addrs[i].global_idx = r.u32v();
        u.weak_addrs[i].func_idx = r.u32v();
    }

    u32 n_wi = r.u32v();
    u.weak_inits.resize(n_wi);
    for (u32 i = 0; i < n_wi; ++i) {
        u.weak_inits[i].global_idx = r.u32v();
        u.weak_inits[i].offset = r.u32v();
        u.weak_inits[i].func_idx = r.u32v();
    }

    u32 n_ce = r.u32v();
    u.callables.resize(n_ce);
    for (u32 i = 0; i < n_ce; ++i) {
        u.callables[i].local_neg_id = r.i64v();
        u.callables[i].mgr_func_idx = r.i32v();
        u.callables[i].is_inline = r.u8v() != 0;
    }

    u32 n_ci = r.u32v();
    u.callable_invokes.resize(n_ci);
    for (u32 i = 0; i < n_ci; ++i) {
        u.callable_invokes[i].wrap_key = r.str_view();
        u.callable_invokes[i].local_neg_id = r.i64v();
        u.callable_invokes[i].invoke_func_idx = r.u32v();
    }

    u32 n_ti = r.u32v();
    u.tu_inits.resize(n_ti);
    for (u32 i = 0; i < n_ti; ++i) {
        u.tu_inits[i].first = r.u32v();
        u.tu_inits[i].second = r.u32v();
    }

    if (u.has_debug) {
        u32 n_df = r.u32v();
        u.dbg_files.resize(n_df);
        for (u32 i = 0; i < n_df; ++i) u.dbg_files[i] = r.str_view();
        u32 n_dl = r.u32v();
        u.dbg_locs.resize(n_dl);
        for (u32 i = 0; i < n_dl; ++i) {
            u.dbg_locs[i].first = r.u32v();
            u.dbg_locs[i].second = r.u32v();
        }
    }

    u.ok = !r.bad;
    if (u.ok) {
        const char* kb = u.key_buf.data();
        for (ParsedGlobal& g : u.globals) {
            g.name = StringView(kb + g.name_off, g.name_len);
            g.link_sym = StringView(kb + g.sym_off, g.sym_len);
        }
        for (ParsedFuncHeader& fh : u.funcs) {
            fh.name = StringView(kb + fh.name_off, fh.name_len);
            fh.link_sym = StringView(kb + fh.sym_off, fh.sym_len);
        }
    }
    return u.ok;
}

Function* alloc_func_shell(ParsedFuncHeader& fh, StringView unique_name) {
    Function* f = arena().make<Function>();
    f->name = String(unique_name);
    f->ret_ty = fh.ret_ty;
    f->params = std::move(fh.params);
    unpack_func_flags(*f, fh.flags);
    f->attrs = fh.attrs;
    f->align = fh.align;
    f->target_isa = fh.target_isa;
    f->low_isa = fh.low_isa;
    f->sret_size = fh.sret_size;
    f->late_size = fh.late_size;
    f->ret_align = fh.ret_align;
    f->dispatch_arg = fh.dispatch_arg;
    f->dispatch_targets = fh.dispatch_targets;
    f->decl_line = fh.decl_line;
    f->ret_pieces = std::move(fh.ret_pieces);
    f->arg_pieces = std::move(fh.arg_pieces);
    f->restrict_params = std::move(fh.restrict_params);
    f->deref_params = std::move(fh.deref_params);
    return f;
}

struct MatEdges {
    Function** callees = nullptr;
    i32* globs = nullptr;
    i32* strs = nullptr;
    u32 n_callees = 0, n_globs = 0, n_strs = 0;
};

struct RemapCtx {
    const Vec<Function*>* fn_map = nullptr;
    const Vec<i32>* glob_map = nullptr;
    const Vec<i32>* str_map = nullptr;
    const UnorderedMap<i64, i64>* fp_id_map = nullptr;
    const UnorderedMap<i32, i32>* cid_map = nullptr;
    const UnorderedMap<i32, i32>* exc_id_map = nullptr;
    const UnorderedMap<i64, i64>* call_id_map = nullptr;
    const ParsedUnit* pu = nullptr;
    Vec<Pair<Inst*, i64>>* fp_consts = nullptr;
    u8* has_ext_call = nullptr;
    MatEdges* edges = nullptr;
    u32 dbg_loc_base = 0;
};

bool materialize_func_body(Function* f, const ParsedFuncHeader& fh, u32 local_fn_idx, const RemapCtx& ctx) {
    BinReader r(fh.body_slice);
    f->next_id = r.i32v();
    if (f->next_id < 0) return false;
    u32 n_sw = r.u32v();
    f->switches.resize(n_sw);
    for (u32 i = 0; i < n_sw; ++i) {
        f->switches[i].begin = r.u32v();
        f->switches[i].end = r.u32v();
        f->switches[i].in_range = r.u8v() != 0;
        f->switches[i].weights = r.u32v();
    }
    u32 n_sc = r.u32v();
    f->switch_cases.resize(n_sc);
    for (u32 i = 0; i < n_sc; ++i) {
        f->switch_cases[i].lo = r.u64v();
        f->switch_cases[i].hi = r.u64v();
        f->switch_cases[i].succ = r.u32v();
    }
    u32 n_sw_w = r.u32v();
    f->switch_weights.resize(n_sw_w);
    for (u32 i = 0; i < n_sw_w; ++i) f->switch_weights[i] = r.f32v();
    u32 n_lc = r.u32v();
    f->local_consts.resize(n_lc);
    for (u32 i = 0; i < n_lc; ++i) {
        u32 n = r.u32v();
        StringView sv = r.view(n);
        f->local_consts[i].assign(reinterpret_cast<const u8*>(sv.data()),
                                  reinterpret_cast<const u8*>(sv.data()) + sv.size());
    }
    u32 n_fpt = r.u32v();
    f->fnptr_table.resize(n_fpt, nullptr);
    for (u32 i = 0; i < n_fpt; ++i) {
        u32 lidx = r.u32v();
        if (lidx < ctx.fn_map->size()) f->fnptr_table[i] = (*ctx.fn_map)[lidx];
    }

    u32 n_blk = r.u32v();
    f->blocks.resize(n_blk, nullptr);
    for (u32 i = 0; i < n_blk; ++i) {
        Block* b = new (arena().alloc(sizeof(Block), alignof(Block))) Block();
        b->fn = f;
        f->blocks[i] = b;
    }

    Vec<Inst*> inst_by_id(usize(f->next_id), nullptr);
    struct PendingOps {
        Inst* inst;
        SmallVec<i32, 4> op_ids;
    };
    Vec<PendingOps> pending;
    pending.reserve(usize(f->next_id));
    thread_local Vec<Function*> tl_callees;
    thread_local Vec<i32> tl_globs, tl_strs;
    if (ctx.edges) tl_callees.clear(), tl_globs.clear(), tl_strs.clear();

    for (u32 bi = 0; bi < n_blk; ++bi) {
        Block* b = f->blocks[bi];
        b->id = r.i32v();
        unpack_block_flags(*b, r.u8v());
        u32 ns = r.u32v();
        for (u32 k = 0; k < ns; ++k) {
            i32 sid = r.i32v();
            if (sid >= 0 && usize(sid) < n_blk) b->succs.push_back(f->blocks[sid]);
        }
        u32 np = r.u32v();
        for (u32 k = 0; k < np; ++k) {
            i32 pid = r.i32v();
            if (pid >= 0 && usize(pid) < n_blk) b->preds.push_back(f->blocks[pid]);
        }
        u32 ni = r.u32v();
        b->insts.resize(ni, nullptr);
        for (u32 k = 0; k < ni; ++k) {
            Inst* inst = new (arena().alloc(sizeof(Inst), alignof(Inst))) Inst;
            inst->op = Op(r.u8v());
            inst->ty = Ty(r.u8v());
            inst->mem = Ty(r.u8v());
            inst->tbaa = r.u8v();
            inst->align_log = r.u8v();
            unpack_inst_flags(*inst, r.u16v());
            inst->id = r.i32v();
            inst->block = b;
            if (inst->op == Op::Call) {
                u64 lidx = r.u64v();
                inst->callee = lidx < ctx.fn_map->size() ? (*ctx.fn_map)[usize(lidx)] : nullptr;
                if (inst->callee) {
                    if (ctx.has_ext_call && inst->callee->external_import) *ctx.has_ext_call = 1;
                    if (ctx.edges && !inst->callee->external_import) tl_callees.push_back(inst->callee);
                }
            } else {
                inst->imm = r.i64v();
                if (inst->op == Op::GlobalAddr || (inst->op == Op::VConst && inst->imm >= 0)) {
                    if (inst->imm >= 0 && usize(inst->imm) < ctx.glob_map->size())
                        inst->imm = (*ctx.glob_map)[usize(inst->imm)];
                    if (ctx.edges && inst->op == Op::GlobalAddr && inst->imm >= 0)
                        tl_globs.push_back(i32(inst->imm));
                } else if (inst->op == Op::StrAddr) {
                    if (inst->imm >= 0 && usize(inst->imm) < ctx.str_map->size())
                        inst->imm = (*ctx.str_map)[usize(inst->imm)];
                    if (ctx.edges && inst->imm >= 0) tl_strs.push_back(i32(inst->imm));
                } else if (inst->op == Op::Syscall
                           && (asm_imm_kind(inst->imm) == AsmOp::Blob || asm_imm_kind(inst->imm) == AsmOp::NakedBlob)) {
                    i64 arg = asm_imm_arg(inst->imm);
                    i64 dual = arg & asm_blob_dual;
                    i64 raw = arg & ~asm_blob_dual;
                    if (raw >= 0 && usize(raw) < ctx.str_map->size()) {
                        i32 mapped = (*ctx.str_map)[usize(raw)];
                        inst->imm = asm_imm(asm_imm_kind(inst->imm), i64(mapped) | dual);
                        if (ctx.edges && mapped >= 0) tl_strs.push_back(mapped);
                    }
                } else if (inst->op == Op::Syscall && asm_imm_kind(inst->imm) == AsmOp::ConstantP) {
                    f->constant_p = true;
                }
            }
            u32 nops = r.u32v();
            PendingOps po{inst, {}};
            for (u32 j = 0; j < nops; ++j) po.op_ids.push_back(r.i32v());
            pending.push_back(std::move(po));
            if (inst->id >= 0 && usize(inst->id) < inst_by_id.size()) inst_by_id[usize(inst->id)] = inst;
            b->insts[k] = inst;
        }
    }
    if (ctx.pu && ctx.pu->has_debug) {
        u32 nz = r.u32v();
        if (nz > 0) {
            f->lines.assign(usize(f->next_id), 0);
            for (u32 j = 0; j < nz; ++j) {
                u32 idx = r.u32v();
                u32 dl = r.u32v();
                u32 raw = dl & ~body_line_flag;
                if (idx < f->lines.size() && raw)
                    f->lines[idx] = (raw + ctx.dbg_loc_base) | (dl & body_line_flag);
            }
        }
    }
    if (r.bad) return false;
    if (ctx.edges) {
        if (!tl_callees.empty()) {
            ctx.edges->n_callees = u32(tl_callees.size());
            ctx.edges->callees = static_cast<Function**>(arena().alloc(tl_callees.size() * sizeof(Function*), alignof(Function*)));
            std::memcpy(ctx.edges->callees, tl_callees.data(), tl_callees.size() * sizeof(Function*));
        }
        if (!tl_globs.empty()) {
            ctx.edges->n_globs = u32(tl_globs.size());
            ctx.edges->globs = static_cast<i32*>(arena().alloc(tl_globs.size() * sizeof(i32), alignof(i32)));
            std::memcpy(ctx.edges->globs, tl_globs.data(), tl_globs.size() * sizeof(i32));
        }
        if (!tl_strs.empty()) {
            ctx.edges->n_strs = u32(tl_strs.size());
            ctx.edges->strs = static_cast<i32*>(arena().alloc(tl_strs.size() * sizeof(i32), alignof(i32)));
            std::memcpy(ctx.edges->strs, tl_strs.data(), tl_strs.size() * sizeof(i32));
        }
    }

    for (const PendingOps& po : pending) {
        po.inst->ops.reserve(po.op_ids.size());
        for (i32 oid : po.op_ids) {
            po.inst->ops.push_back((oid >= 0 && usize(oid) < inst_by_id.size()) ? inst_by_id[usize(oid)] : nullptr);
        }
    }

    // Apply instruction-level ID relocations (FuncId, ClassId, ExcTypeId).
    if (auto it = ctx.pu->relocs_by_fn.find(local_fn_idx); it != ctx.pu->relocs_by_fn.end()) {
        for (usize ri : it->second) {
            const InstIdReloc& rel = ctx.pu->inst_relocs[ri];
            if (rel.inst_id < 0 || usize(rel.inst_id) >= inst_by_id.size()) continue;
            Inst* inst = inst_by_id[usize(rel.inst_id)];
            if (!inst || inst->op != Op::Const) continue;
            if (rel.kind == IdRelocKind::FuncId) {
                if (auto jt = ctx.fp_id_map->find(rel.local_id); jt != ctx.fp_id_map->end()) {
                    inst->imm = jt->second;
                    if (ctx.fp_consts && jt->second > 0) ctx.fp_consts->push_back({inst, jt->second});
                }
            } else if (rel.kind == IdRelocKind::ClassId) {
                if (auto jt = ctx.cid_map->find(i32(rel.local_id)); jt != ctx.cid_map->end())
                    inst->imm = jt->second;
            } else if (rel.kind == IdRelocKind::ExcTypeId) {
                if (auto jt = ctx.exc_id_map->find(i32(rel.local_id)); jt != ctx.exc_id_map->end())
                    inst->imm = jt->second;
            } else if (rel.kind == IdRelocKind::CallableId) {
                if (auto jt = ctx.call_id_map->find(rel.local_id); jt != ctx.call_id_map->end())
                    inst->imm = jt->second;
            }
        }
    }
    f->undefined = false;
    return true;
}

// Helper to create a clean empty CFG in a synthesized dispatcher Function.
void reset_func_cfg(Function* f) {
    f->blocks.clear();
    f->switches.clear();
    f->switch_cases.clear();
    f->switch_weights.clear();
    f->fnptr_table.clear();
    f->next_id = 0;
    f->undefined = false;
}

Inst* append_inst(Function* f, Block* b, Op op, Ty ty, InitList<Inst*> ops = {}, i64 imm = 0) {
    Inst* i = f->new_inst(op, ty);
    i->imm = imm;
    for (Inst* o : ops) i->ops.push_back(o);
    b->append(i);
    return i;
}

// Sort switch_cases in ascending unsigned u64 order (required by x64 binary-search lowering) and emit Op::Switch.
void finalize_switch(Function* d, Block* blk, Inst* key, u32 sw_idx = 0) {
    const SwitchTable& st = d->switches[sw_idx];
    std::sort(d->switch_cases.begin() + st.begin, d->switch_cases.begin() + st.end,
              [](const SwitchCase& a, const SwitchCase& b) { return a.lo < b.lo; });
    append_inst(d, blk, Op::Switch, Ty::None, {key}, i64(sw_idx));
}

void link_edge(Block* from, Block* to) {
    from->succs.push_back(to);
    to->preds.push_back(from);
}

// Synthesize a function-pointer or std::function wrapper dispatcher over global (fn_id -> Function*).
void synth_fp_dispatcher(Function* d, const Vec<Pair<i64, Function*>>& arms, bool is_wrapper,
                         Function* fp_wide_fallback = nullptr,
                         Function* fp_raw_fallback = nullptr,
                         Function* fp_raw_wide_fallback = nullptr) {
    reset_func_cfg(d);
    Block* entry = d->new_block();
    Vec<Inst*> args;
    args.reserve(d->params.size());
    for (usize i = 0; i < d->params.size(); ++i) {
        Inst* a = append_inst(d, entry, Op::Arg, d->params[i], {}, i64(i));
        args.push_back(a);
    }
    usize id_idx = (d->dispatch_arg >= 0 && usize(d->dispatch_arg) < args.size()) ? usize(d->dispatch_arg) : 0;
    Inst* id_val = args[id_idx];

    Function* raw_target = nullptr;
    if (!is_wrapper && (fp_raw_fallback || fp_raw_wide_fallback)) {
        auto is_scalar_ty = [](Ty t) {
            return t == Ty::I8 || t == Ty::I16 || t == Ty::I32 || t == Ty::I64 || t == Ty::F32 || t == Ty::F64;
        };
        bool ok = (d->ret_ty == Ty::None || is_scalar_ty(d->ret_ty));
        usize n_ints = 0, n_floats = 0;
        for (usize i = 0; i < args.size() && ok; ++i) {
            if (i == id_idx) continue;
            Ty t = args[i]->ty;
            if (!is_scalar_ty(t)) { ok = false; break; }
            if (t == Ty::F32 || t == Ty::F64) ++n_floats;
            else ++n_ints;
        }
        if (ok && n_floats <= 8) {
            if (n_ints <= 5) raw_target = fp_raw_fallback;
            else if (n_ints <= 15) raw_target = fp_raw_wide_fallback;
        }
    }

    auto emit_raw = [&](Block* blk) {
        Inst* id64 = id_val->ty == Ty::I64 ? id_val : append_inst(d, blk, Op::SExt, Ty::I64, {id_val});
        Inst* call = d->new_inst(Op::Call, d->ret_ty);
        call->callee = raw_target;
        call->ops.push_back(id64);
        for (usize i = 0; i < args.size(); ++i) {
            if (i == id_idx) continue;
            call->ops.push_back(args[i]);
        }
        blk->append(call);
        if (d->ret_ty == Ty::None) append_inst(d, blk, Op::Ret, Ty::None);
        else append_inst(d, blk, Op::Ret, Ty::None, {call});
    };

    auto emit_wide = [&](Block* blk) {
        // Pack up to 6 integer args and 8 float args into __ftl_fp_wide_{i,f}(id, i0..i5, f0..f7).
        constexpr usize kWideInts = 6, kWideSses = 8;
        Vec<Inst*> wargs;
        wargs.reserve(1 + kWideInts + kWideSses);
        Inst* id64 = id_val->ty == Ty::I64 ? id_val : append_inst(d, blk, Op::SExt, Ty::I64, {id_val});
        wargs.push_back(id64);
        Vec<Inst*> ints(kWideInts, nullptr), sses(kWideSses, nullptr);
        usize ni = 0, nf = 0;
        for (usize i = 0; i < args.size(); ++i) {
            if (i == id_idx) continue;
            Inst* v = args[i];
            if (v->ty == Ty::F64 || v->ty == Ty::F32) {
                if (nf < kWideSses)
                    sses[nf++] = v->ty == Ty::F64 ? v : append_inst(d, blk, Op::FExt, Ty::F64, {v});
            } else {
                if (ni < kWideInts)
                    ints[ni++] = v->ty == Ty::I64 ? v : append_inst(d, blk, Op::ZExt, Ty::I64, {v});
            }
        }
        for (usize k = 0; k < kWideInts; ++k)
            wargs.push_back(ints[k] ? ints[k] : append_inst(d, blk, Op::Const, Ty::I64, {}, 0));
        for (usize k = 0; k < kWideSses; ++k) {
            if (sses[k]) wargs.push_back(sses[k]);
            else {
                Inst* zf = append_inst(d, blk, Op::FConst, Ty::F64);
                zf->fimm = 0.0;
                wargs.push_back(zf);
            }
        }
        Inst* call = d->new_inst(Op::Call, fp_wide_fallback->ret_ty);
        call->callee = fp_wide_fallback;
        for (Inst* a : wargs) call->ops.push_back(a);
        blk->append(call);
        if (d->ret_ty == Ty::None) {
            append_inst(d, blk, Op::Ret, Ty::None);
        } else {
            Inst* rv = call;
            if (rv->ty != d->ret_ty) {
                if (rv->ty == Ty::I64 && d->ret_ty == Ty::I32) rv = append_inst(d, blk, Op::Trunc, Ty::I32, {rv});
                else if (rv->ty == Ty::F64 && d->ret_ty == Ty::F32) rv = append_inst(d, blk, Op::FTrunc, Ty::F32, {rv});
            }
            append_inst(d, blk, Op::Ret, Ty::None, {rv});
        }
    };

    Block* def_blk = d->new_block();
    if (fp_wide_fallback && !is_wrapper && raw_target) {
        Inst* id64 = id_val->ty == Ty::I64 ? id_val : append_inst(d, def_blk, Op::SExt, Ty::I64, {id_val});
        Inst* thresh = append_inst(d, def_blk, Op::Const, Ty::I64, {}, 0x10000);
        Inst* is_raw = append_inst(d, def_blk, Op::Uge, Ty::I32, {id64, thresh});
        Block* raw_blk = d->new_block();
        Block* wide_blk = d->new_block();
        append_inst(d, def_blk, Op::CondBr, Ty::None, {is_raw});
        link_edge(def_blk, raw_blk);
        link_edge(def_blk, wide_blk);
        emit_raw(raw_blk);
        emit_wide(wide_blk);
    } else if (raw_target && !is_wrapper) {
        emit_raw(def_blk);
    } else if (fp_wide_fallback && !is_wrapper) {
        emit_wide(def_blk);
    } else if (d->ret_ty == Ty::None) {
        append_inst(d, def_blk, Op::Ret, Ty::None);
    } else if (d->ret_ty == Ty::F64 || d->ret_ty == Ty::F32) {
        Inst* z = append_inst(d, def_blk, Op::FConst, d->ret_ty);
        z->fimm = 0.0;
        append_inst(d, def_blk, Op::Ret, Ty::None, {z});
    } else {
        Inst* z = append_inst(d, def_blk, Op::Const, d->ret_ty, {}, 0);
        append_inst(d, def_blk, Op::Ret, Ty::None, {z});
    }

    if (arms.empty()) {
        append_inst(d, entry, Op::Br, Ty::None);
        link_edge(entry, def_blk);
        d->dispatch_targets = 0;
        return;
    }

    // Do not populate d->fnptr_table here: x64 codegen jumps directly to fnptr_table[id]
    // with the dispatcher's (id, args...) ABI (which requires id-stripping wrapper thunks),
    // and global FuncIds across large multi-TU builds are sparse per signature. The Op::Switch
    // below dispatches with exact ABI and O(log N) / dense-range codegen.

    SwitchTable st{0, u32(arms.size()), false, ~0u};
    d->switches.push_back(st);
    link_edge(entry, def_blk); // succ 0 = default

    for (usize k = 0; k < arms.size(); ++k) {
        auto [gid, target] = arms[k];
        Block* cb = d->new_block();
        u32 succ_idx = u32(entry->succs.size());
        link_edge(entry, cb);
        d->switch_cases.push_back({u64(gid), u64(gid), succ_idx});

        Inst* call = d->new_inst(Op::Call, target->ret_ty);
        call->callee = target;
        // Pass dispatcher args:
        // - Always skip id_idx.
        // - For FpWrap invoking a plain function (gid > 0), also skip the void* storage param at id_idx + 1!
        bool skip_obj = is_wrapper && gid > 0;
        usize pi = 0;
        for (usize i = 0; i < args.size(); ++i) {
            if (i == id_idx || (skip_obj && i == id_idx + 1)) continue;
            if (pi >= target->params.size()) break;
            Inst* v = args[i];
            Ty want = target->params[pi++];
            if (v->ty != want) {
                if (v->ty == Ty::I64 && want == Ty::I32) v = append_inst(d, cb, Op::Trunc, Ty::I32, {v});
                else if (v->ty == Ty::I32 && want == Ty::I64) v = append_inst(d, cb, Op::SExt, Ty::I64, {v});
                else if (v->ty == Ty::F64 && want == Ty::F32) v = append_inst(d, cb, Op::FTrunc, Ty::F32, {v});
                else if (v->ty == Ty::F32 && want == Ty::F64) v = append_inst(d, cb, Op::FExt, Ty::F64, {v});
            }
            call->ops.push_back(v);
        }
        cb->append(call);
        if (d->ret_ty == Ty::None) {
            append_inst(d, cb, Op::Ret, Ty::None);
        } else {
            Inst* rv = call;
            if (rv->ty == Ty::None) {
                rv = append_inst(d, cb, Op::Const, d->ret_ty, {}, 0);
            } else if (rv->ty != d->ret_ty) {
                if (rv->ty == Ty::I64 && d->ret_ty == Ty::I32) rv = append_inst(d, cb, Op::Trunc, Ty::I32, {rv});
                else if (rv->ty == Ty::I32 && d->ret_ty == Ty::I64) rv = append_inst(d, cb, Op::SExt, Ty::I64, {rv});
            }
            append_inst(d, cb, Op::Ret, Ty::None, {rv});
        }
    }
    finalize_switch(d, entry, id_val, 0);
    d->dispatch_targets = u16(std::min<usize>(0xffff, arms.size()));
}

// Synthesize __ftl_fp_wide_{i,f}(i64 id, i64 i0..i5, f64 f0..f7) -> i64/f64
void synth_fp_wide(Function* d, const Vec<Pair<i64, Function*>>& arms, bool sse_ret) {
    constexpr usize kWideInts = 6, kWideSses = 8;
    reset_func_cfg(d);
    Block* entry = d->new_block();
    Vec<Inst*> args;
    args.reserve(d->params.size());
    for (usize i = 0; i < d->params.size(); ++i)
        args.push_back(append_inst(d, entry, Op::Arg, d->params[i], {}, i64(i)));
    Inst* id_val = args[0];

    Block* def_blk = d->new_block();
    if (sse_ret) {
        Inst* z = append_inst(d, def_blk, Op::FConst, d->ret_ty);
        z->fimm = 0.0;
        append_inst(d, def_blk, Op::Ret, Ty::None, {z});
    } else {
        Inst* z = append_inst(d, def_blk, Op::Const, d->ret_ty, {}, 0);
        append_inst(d, def_blk, Op::Ret, Ty::None, {z});
    }

    if (arms.empty()) {
        append_inst(d, entry, Op::Br, Ty::None);
        link_edge(entry, def_blk);
        return;
    }

    d->switches.push_back({0, u32(arms.size()), false, ~0u});
    link_edge(entry, def_blk);
    for (auto [gid, target] : arms) {
        Block* cb = d->new_block();
        u32 sidx = u32(entry->succs.size());
        link_edge(entry, cb);
        d->switch_cases.push_back({u64(gid), u64(gid), sidx});

        Inst* call = d->new_inst(Op::Call, target->ret_ty);
        call->callee = target;
        usize ni = 0, nf = 0;
        for (Ty pt : target->params) {
            bool fl = (pt == Ty::F64 || pt == Ty::F32);
            usize k = fl ? nf++ : ni++;
            usize idx = 1 + (fl ? kWideInts : 0) + k;
            Inst* v = nullptr;
            if (k < (fl ? kWideSses : kWideInts) && idx < args.size()) {
                v = args[idx];
                if (v->ty != pt) {
                    if (v->ty == Ty::I64 && pt == Ty::I32) v = append_inst(d, cb, Op::Trunc, Ty::I32, {v});
                    else if (v->ty == Ty::F64 && pt == Ty::F32) v = append_inst(d, cb, Op::FTrunc, Ty::F32, {v});
                }
            } else if (fl) {
                v = append_inst(d, cb, Op::FConst, pt);
                v->fimm = 0.0;
            } else {
                v = append_inst(d, cb, Op::Const, pt, {}, 0);
            }
            call->ops.push_back(v);
        }
        cb->append(call);
        Inst* rv = nullptr;
        if (target->ret_ty == Ty::None) {
            if (sse_ret) {
                rv = append_inst(d, cb, Op::FConst, d->ret_ty);
                rv->fimm = 0.0;
            } else {
                rv = append_inst(d, cb, Op::Const, d->ret_ty, {}, 0);
            }
        } else if (sse_ret) {
            if (target->ret_ty == Ty::F64) rv = call;
            else if (target->ret_ty == Ty::F32) rv = append_inst(d, cb, Op::FExt, Ty::F64, {call});
            else {
                Inst* i64v = target->ret_ty == Ty::I64 ? call : append_inst(d, cb, Op::ZExt, Ty::I64, {call});
                rv = append_inst(d, cb, Op::Bitcast, Ty::F64, {i64v});
            }
        } else {
            if (target->ret_ty == Ty::I64) rv = call;
            else if (target->ret_ty == Ty::I32) rv = append_inst(d, cb, Op::SExt, Ty::I64, {call});
            else {
                Inst* f64v = target->ret_ty == Ty::F64 ? call : append_inst(d, cb, Op::FExt, Ty::F64, {call});
                rv = append_inst(d, cb, Op::Bitcast, Ty::I64, {f64v});
            }
        }
        append_inst(d, cb, Op::Ret, Ty::None, {rv});
    }
    finalize_switch(d, entry, id_val, 0);
}

// Emit dynamic pointer adjustment across virtual base boundaries (matches Parser::rebase).
Inst* emit_rebase_ptr(Function* d, Block* cb, Inst* p, const RebaseMeta& rm) {
    Inst* obj = nullptr;
    if (rm.from_vbase) {
        Inst* c1 = append_inst(d, cb, Op::Const, Ty::I64, {}, i64(rm.from_cid_off));
        Inst* p_cid = append_inst(d, cb, Op::Add, Ty::I64, {p, c1});
        Inst* c4 = append_inst(d, cb, Op::Const, Ty::I64, {}, 4);
        Inst* off_ptr = append_inst(d, cb, Op::Add, Ty::I64, {p_cid, c4});
        Inst* off32 = append_inst(d, cb, Op::Load, Ty::I32, {off_ptr});
        off32->mem = Ty::I32;
        off32->mem_signed = true;
        Inst* off64 = append_inst(d, cb, Op::SExt, Ty::I64, {off32});
        obj = append_inst(d, cb, Op::Sub, Ty::I64, {p_cid, off64});
    } else if (rm.from_at != 0) {
        Inst* ca = append_inst(d, cb, Op::Const, Ty::I64, {}, i64(rm.from_at));
        obj = append_inst(d, cb, Op::Sub, Ty::I64, {p, ca});
    } else {
        obj = p;
    }
    if (rm.to_vbase) {
        Inst* p_slot = obj;
        if (rm.to_ptr_off != 0) {
            Inst* cp = append_inst(d, cb, Op::Const, Ty::I64, {}, i64(rm.to_ptr_off));
            p_slot = append_inst(d, cb, Op::Add, Ty::I64, {obj, cp});
        }
        Inst* vb = append_inst(d, cb, Op::Load, Ty::I64, {p_slot});
        vb->mem = Ty::I64;
        if (rm.to_off != 0) {
            Inst* co = append_inst(d, cb, Op::Const, Ty::I64, {}, i64(rm.to_off));
            return append_inst(d, cb, Op::Add, Ty::I64, {vb, co});
        }
        return vb;
    }
    if (rm.to_off != 0) {
        Inst* co = append_inst(d, cb, Op::Const, Ty::I64, {}, i64(rm.to_off));
        return append_inst(d, cb, Op::Add, Ty::I64, {obj, co});
    }
    return obj;
}

struct VArm {
    Function* target = nullptr;
    i64 this_delta = 0;
    i64 covar_delta = 0;
    RebaseMeta rebase;
    i32 cid = 0;
    bool covar_is_ptr = false;
};

void synth_virtual_dispatcher(Function* d, u32 cid_offset, u8 self_param,
                              const Vec<VArm>& arms, Function* default_fn, Function* pure_virt_fn) {
    reset_func_cfg(d);
    Block* entry = d->new_block();
    Vec<Inst*> args;
    args.reserve(d->params.size());
    for (usize i = 0; i < d->params.size(); ++i)
        args.push_back(append_inst(d, entry, Op::Arg, d->params[i], {}, i64(i)));

    Inst* self_p = args[self_param];
    Inst* cid_ptr = self_p;
    if (cid_offset != 0) {
        Inst* off = append_inst(d, entry, Op::Const, Ty::I64, {}, i64(cid_offset));
        cid_ptr = append_inst(d, entry, Op::Add, Ty::I64, {self_p, off});
    }
    Inst* cid = append_inst(d, entry, Op::Load, Ty::I32, {cid_ptr});
    cid->mem = Ty::I32;
    cid->mem_signed = true;

    auto emit_call_arm = [&](Block* cb, Function* target, i64 this_delta, const RebaseMeta& rm,
                             i64 covar_delta, bool covar_is_ptr) {
        Inst* call = d->new_inst(Op::Call, target->ret_ty);
        call->callee = target;
        for (usize i = 0; i < args.size() && i < target->params.size(); ++i) {
            Inst* v = args[i];
            if (i == self_param) {
                if (rm.active) {
                    v = emit_rebase_ptr(d, cb, v, rm);
                } else if (this_delta != 0) {
                    Inst* dl = append_inst(d, cb, Op::Const, Ty::I64, {}, this_delta);
                    v = append_inst(d, cb, Op::Add, Ty::I64, {v, dl});
                }
            }
            call->ops.push_back(v);
        }
        cb->append(call);
        if (d->ret_ty == Ty::None) {
            append_inst(d, cb, Op::Ret, Ty::None);
            return;
        }
        Inst* rv = call;
        if (covar_delta != 0 && d->ret_ty == Ty::I64) {
            Inst* dl = append_inst(d, cb, Op::Const, Ty::I64, {}, covar_delta);
            Inst* adj = append_inst(d, cb, Op::Add, Ty::I64, {rv, dl});
            if (covar_is_ptr) {
                Inst* z = append_inst(d, cb, Op::Const, Ty::I64, {}, 0);
                Inst* nz = append_inst(d, cb, Op::Ne, Ty::I32, {rv, z});
                rv = append_inst(d, cb, Op::Select, Ty::I64, {nz, adj, z});
            } else {
                rv = adj;
            }
        }
        append_inst(d, cb, Op::Ret, Ty::None, {rv});
    };

    Block* def_blk = d->new_block();
    if (default_fn) {
        emit_call_arm(def_blk, default_fn, 0, {}, 0, false);
    } else if (pure_virt_fn) {
        Inst* pv = d->new_inst(Op::Call, pure_virt_fn->ret_ty);
        pv->callee = pure_virt_fn;
        def_blk->append(pv);
        append_inst(d, def_blk, Op::Unreachable, Ty::None);
    } else {
        append_inst(d, def_blk, Op::Unreachable, Ty::None);
    }

    if (arms.empty()) {
        append_inst(d, entry, Op::Br, Ty::None);
        link_edge(entry, def_blk);
        return;
    }

    SwitchTable st{0, u32(arms.size()), false, ~0u};
    d->switches.push_back(st);
    link_edge(entry, def_blk);
    for (const VArm& arm : arms) {
        Block* cb = d->new_block();
        u32 succ_idx = u32(entry->succs.size());
        link_edge(entry, cb);
        d->switch_cases.push_back({u64(u32(arm.cid)), u64(u32(arm.cid)), succ_idx});
        emit_call_arm(cb, arm.target, arm.this_delta, arm.rebase, arm.covar_delta, arm.covar_is_ptr);
    }
    finalize_switch(d, entry, cid, 0);
}

void synth_callable_mgr(Function* d, const Vec<Pair<i64, Function*>>& arms) {
    reset_func_cfg(d);
    Block* entry = d->new_block();
    Vec<Inst*> args;
    for (usize i = 0; i < d->params.size(); ++i)
        args.push_back(append_inst(d, entry, Op::Arg, d->params[i], {}, i64(i)));
    Inst* id_val = args[0];

    Block* def_blk = d->new_block();
    Inst* z = append_inst(d, def_blk, Op::Const, d->ret_ty, {}, 0);
    append_inst(d, def_blk, Op::Ret, Ty::None, {z});
    if (arms.empty()) {
        append_inst(d, entry, Op::Br, Ty::None);
        link_edge(entry, def_blk);
        return;
    }
    d->switches.push_back({0, u32(arms.size()), false, ~0u});
    link_edge(entry, def_blk);
    for (auto [gid, mgr] : arms) {
        Block* cb = d->new_block();
        u32 sidx = u32(entry->succs.size());
        link_edge(entry, cb);
        d->switch_cases.push_back({u64(gid), u64(gid), sidx});
        Inst* call = d->new_inst(Op::Call, mgr->ret_ty);
        call->callee = mgr;
        for (usize k = 1; k < args.size() && k - 1 < mgr->params.size(); ++k) call->ops.push_back(args[k]);
        cb->append(call);
        append_inst(d, cb, Op::Ret, Ty::None, {call});
    }
    finalize_switch(d, entry, id_val, 0);
}

struct DynCastArm {
    i64 delta = 0;
    RebaseMeta rebase;
    i32 cid = 0;
};

void synth_dyncast_dispatcher(Function* d, const Vec<DynCastArm>& arms, i64 default_val) {
    reset_func_cfg(d);
    Block* entry = d->new_block();
    Inst* cid = append_inst(d, entry, Op::Arg, Ty::I32, {}, 0);
    Inst* src_p = d->params.size() > 1 ? append_inst(d, entry, Op::Arg, d->params[1], {}, 1) : nullptr;

    Block* def_blk = d->new_block();
    Inst* dv = append_inst(d, def_blk, Op::Const, Ty::I64, {}, default_val);
    append_inst(d, def_blk, Op::Ret, Ty::None, {dv});

    if (arms.empty()) {
        append_inst(d, entry, Op::Br, Ty::None);
        link_edge(entry, def_blk);
        return;
    }
    d->switches.push_back({0, u32(arms.size()), false, ~0u});
    link_edge(entry, def_blk);
    for (const DynCastArm& arm : arms) {
        Block* cb = d->new_block();
        u32 succ_idx = u32(entry->succs.size());
        link_edge(entry, cb);
        d->switch_cases.push_back({u64(u32(arm.cid)), u64(u32(arm.cid)), succ_idx});
        if (arm.rebase.active && src_p) {
            Inst* dst = emit_rebase_ptr(d, cb, src_p, arm.rebase);
            Inst* ov = append_inst(d, cb, Op::Sub, Ty::I64, {dst, src_p});
            append_inst(d, cb, Op::Ret, Ty::None, {ov});
        } else {
            Inst* ov = append_inst(d, cb, Op::Const, Ty::I64, {}, arm.delta);
            append_inst(d, cb, Op::Ret, Ty::None, {ov});
        }
    }
    finalize_switch(d, entry, cid, 0);
}


void synth_dynsize_dispatcher(Function* d, const Vec<Pair<i32, u32>>& arms, u32 default_sz) {
    reset_func_cfg(d);
    Block* entry = d->new_block();
    Inst* cid = append_inst(d, entry, Op::Arg, Ty::I32, {}, 0);
    Block* def_blk = d->new_block();
    Inst* dv = append_inst(d, def_blk, Op::Const, Ty::I64, {}, i64(default_sz));
    append_inst(d, def_blk, Op::Ret, Ty::None, {dv});
    if (arms.empty()) {
        append_inst(d, entry, Op::Br, Ty::None);
        link_edge(entry, def_blk);
        return;
    }
    d->switches.push_back({0, u32(arms.size()), false, ~0u});
    link_edge(entry, def_blk);
    for (auto [id, sz] : arms) {
        Block* cb = d->new_block();
        u32 sidx = u32(entry->succs.size());
        link_edge(entry, cb);
        d->switch_cases.push_back({u64(u32(id)), u64(u32(id)), sidx});
        Inst* sv = append_inst(d, cb, Op::Const, Ty::I64, {}, i64(sz));
        append_inst(d, cb, Op::Ret, Ty::None, {sv});
    }
    finalize_switch(d, entry, cid, 0);
}


void synth_del_dispatcher(Function* d, const Vec<Pair<i32, Function*>>& arms) {
    reset_func_cfg(d);
    Block* entry = d->new_block();
    Vec<Inst*> args;
    args.reserve(d->params.size());
    for (usize i = 0; i < d->params.size(); ++i)
        args.push_back(append_inst(d, entry, Op::Arg, d->params[i], {}, i64(i)));
    Inst* cid = args[0];

    Block* def_blk = d->new_block();
    Inst* zero = append_inst(d, def_blk, Op::Const, d->ret_ty, {}, 0);
    append_inst(d, def_blk, Op::Ret, Ty::None, {zero});
    if (arms.empty()) {
        append_inst(d, entry, Op::Br, Ty::None);
        link_edge(entry, def_blk);
        return;
    }
    d->switches.push_back({0, u32(arms.size()), false, ~0u});
    link_edge(entry, def_blk);
    for (auto [id, helper] : arms) {
        Block* cb = d->new_block();
        u32 sidx = u32(entry->succs.size());
        link_edge(entry, cb);
        d->switch_cases.push_back({u64(u32(id)), u64(u32(id)), sidx});
        Inst* call = d->new_inst(Op::Call, helper->ret_ty);
        call->callee = helper;
        for (usize k = 1; k < args.size() && k - 1 < helper->params.size(); ++k) call->ops.push_back(args[k]);
        cb->append(call);
        Inst* one = append_inst(d, cb, Op::Const, d->ret_ty, {}, 1);
        append_inst(d, cb, Op::Ret, Ty::None, {one});
    }
    finalize_switch(d, entry, cid, 0);
}


void synth_dyn_typeid(Function* d, const Vec<Pair<i32, i32>>& arms) {
    reset_func_cfg(d);
    Block* entry = d->new_block();
    Inst* cid = append_inst(d, entry, Op::Arg, Ty::I32, {}, 0);

    Block* def_blk = d->new_block();
    Inst* z = append_inst(d, def_blk, Op::Const, Ty::I64, {}, 0);
    append_inst(d, def_blk, Op::Ret, Ty::None, {z});

    if (arms.empty()) {
        append_inst(d, entry, Op::Br, Ty::None);
        link_edge(entry, def_blk);
        return;
    }
    d->switches.push_back({0, u32(arms.size()), false, ~0u});
    link_edge(entry, def_blk);
    for (auto [id, gidx] : arms) {
        Block* cb = d->new_block();
        u32 succ_idx = u32(entry->succs.size());
        link_edge(entry, cb);
        d->switch_cases.push_back({u64(u32(id)), u64(u32(id)), succ_idx});
        Inst* ga = append_inst(d, cb, Op::GlobalAddr, Ty::I64, {}, i64(gidx));
        append_inst(d, cb, Op::Ret, Ty::None, {ga});
    }
    finalize_switch(d, entry, cid, 0);
}


// Synthesize __ftl_exc_isa(i32 thrown, i32 caught) -> i64
void synth_exc_isa(Function* d, const UnorderedMap<i32, Vec<Pair<i32, i64>>>& matches) {
    reset_func_cfg(d);
    Block* entry = d->new_block();
    Inst* tv = append_inst(d, entry, Op::Arg, Ty::I32, {}, 0);
    Inst* cv = append_inst(d, entry, Op::Arg, Ty::I32, {}, 1);

    // Fast path: thrown == caught -> return 1.
    Block* eq_blk = d->new_block();
    Inst* one = append_inst(d, eq_blk, Op::Const, Ty::I64, {}, 1);
    append_inst(d, eq_blk, Op::Ret, Ty::None, {one});

    Block* sw_blk = d->new_block();
    Inst* eq = append_inst(d, entry, Op::Eq, Ty::I32, {tv, cv});
    append_inst(d, entry, Op::CondBr, Ty::None, {eq});
    link_edge(entry, eq_blk);
    link_edge(entry, sw_blk);

    Block* zero_blk = d->new_block();
    Inst* zero = append_inst(d, zero_blk, Op::Const, Ty::I64, {}, 0);
    append_inst(d, zero_blk, Op::Ret, Ty::None, {zero});

    Vec<i32> thrown_ids;
    for (const auto& [tid, pairs] : matches)
        if (!pairs.empty()) thrown_ids.push_back(tid);
    std::ranges::sort(thrown_ids);

    if (thrown_ids.empty()) {
        append_inst(d, sw_blk, Op::Br, Ty::None);
        link_edge(sw_blk, zero_blk);
        return;
    }

    u32 outer_sw = u32(d->switches.size());
    u32 outer_begin = u32(d->switch_cases.size());
    d->switches.push_back({outer_begin, outer_begin + u32(thrown_ids.size()), false, ~0u});
    link_edge(sw_blk, zero_blk);

    for (i32 tid : thrown_ids) {
        const auto& pairs = matches.at(tid);
        Block* tb = d->new_block();
        u32 sidx = u32(sw_blk->succs.size());
        link_edge(sw_blk, tb);
        d->switch_cases.push_back({u64(u32(tid)), u64(u32(tid)), sidx});

        // Linear/switch match on cv inside tb.
        Block* cur = tb;
        for (usize k = 0; k < pairs.size(); ++k) {
            auto [cid, code] = pairs[k];
            Block* hit = d->new_block();
            Inst* cv_ret = append_inst(d, hit, Op::Const, Ty::I64, {}, code);
            append_inst(d, hit, Op::Ret, Ty::None, {cv_ret});
            Block* next = (k + 1 < pairs.size()) ? d->new_block() : zero_blk;
            Inst* kcid = append_inst(d, cur, Op::Const, Ty::I32, {}, cid);
            Inst* cmp = append_inst(d, cur, Op::Eq, Ty::I32, {cv, kcid});
            append_inst(d, cur, Op::CondBr, Ty::None, {cmp});
            link_edge(cur, hit);
            link_edge(cur, next);
            cur = next;
        }
    }
    finalize_switch(d, sw_blk, tv, outer_sw);
}

// Synthesize __ftl_exc_free(i64 obj, i64 ty) -> void
void synth_exc_free(Function* d, const Vec<Pair<i32, Pair<Function*, u32>>>& entries, Function* free_fn) {
    reset_func_cfg(d);
    Block* entry = d->new_block();
    Inst* fobj = append_inst(d, entry, Op::Arg, Ty::I64, {}, 0);
    Inst* fty = append_inst(d, entry, Op::Arg, Ty::I64, {}, 1);

    Block* def_blk = d->new_block();
    auto emit_free = [&](Block* cb, u32 hs) {
        Inst* h = append_inst(d, cb, Op::Const, Ty::I64, {}, i64(hs));
        Inst* ptr = append_inst(d, cb, Op::Sub, Ty::I64, {fobj, h});
        if (free_fn) {
            Inst* call = d->new_inst(Op::Call, free_fn->ret_ty);
            call->callee = free_fn;
            call->ops.push_back(ptr);
            cb->append(call);
        }
        append_inst(d, cb, Op::Ret, Ty::None);
    };
    emit_free(def_blk, 16);

    Vec<Pair<i32, Pair<Function*, u32>>> non_trivial;
    for (const auto& e : entries)
        if (e.second.first || e.second.second != 16) non_trivial.push_back(e);

    if (non_trivial.empty()) {
        append_inst(d, entry, Op::Br, Ty::None);
        link_edge(entry, def_blk);
        return;
    }

    d->switches.push_back({0, u32(non_trivial.size()), false, ~0u});
    link_edge(entry, def_blk);
    for (const auto& [gid, info] : non_trivial) {
        Block* cb = d->new_block();
        u32 sidx = u32(entry->succs.size());
        link_edge(entry, cb);
        d->switch_cases.push_back({u64(u32(gid)), u64(u32(gid)), sidx});
        if (info.first) {
            Inst* dtor = d->new_inst(Op::Call, info.first->ret_ty);
            dtor->callee = info.first;
            dtor->ops.push_back(fobj);
            cb->append(dtor);
        }
        emit_free(cb, info.second);
    }
    finalize_switch(d, entry, fty, 0);
}

void synth_call_seq(Function* f, const Vec<Function*>& callees) {
    reset_func_cfg(f);
    Block* b = f->new_block();
    for (Function* c : callees) {
        Inst* call = f->new_inst(Op::Call, c->ret_ty);
        call->callee = c;
        b->append(call);
    }
    append_inst(f, b, Op::Ret, Ty::None);
}

} // namespace

String serialize_ir_unit(const Module& mod, const Vec<Function*>& all_funcs, const UnitMeta& meta,
                         String* defs_out, String* undefs_out) {
    BinWriter w;
    w.bytes(ir_magic, 8);
    w.u32v(ir_version);
    w.str(meta.fallback_reason);
    if (!meta.fallback_reason.empty()) return std::move(w.out);

    // Compute live globals and live strings so unreferenced runtime globals/strings are NOT serialized!
    const usize ng_total = mod.globals.size();
    const usize ns_total = mod.strings.size();
    Vec<u8> glob_live(ng_total, 0);
    Vec<u8> str_live(ns_total, 0);
    Vec<u32> gqueue;
    auto mark_glob = [&](usize gi) {
        if (gi < ng_total && !glob_live[gi]) glob_live[gi] = 1, gqueue.push_back(u32(gi));
    };

    if (meta.exc_flag_global >= 0) mark_glob(usize(meta.exc_flag_global));
    UnorderedSet<StringView> needed_ti;
    for (const PolyClassMeta& pc : meta.poly_classes)
        if (!pc.type_info_sym.empty()) needed_ti.insert(pc.type_info_sym);
    for (usize i = 0; i < ng_total; ++i) {
        const GlobalLinkMeta& gm = meta.globals[i];
        if (gm.kind == LinkKind::Strong || gm.kind == LinkKind::Weak || !gm.section_name.empty())
            mark_glob(i);
        else if (!gm.link_sym.empty() && needed_ti.contains(gm.link_sym))
            mark_glob(i);
    }
    for (const GlobalIdReloc& gr : meta.global_id_relocs) mark_glob(gr.global_idx);
    for (const WeakAddrMeta& wa : meta.weak_addrs) mark_glob(wa.global_idx);
    for (const WeakInitMeta& wi : meta.weak_inits) mark_glob(wi.global_idx);

    for (const Function* f : all_funcs) {
        for (const Block* b : f->blocks) {
            for (const Inst* i : b->insts) {
                if ((i->op == Op::GlobalAddr || (i->op == Op::VConst && i->imm >= 0)) && i->imm >= 0)
                    mark_glob(usize(i->imm));
                else if (i->op == Op::StrAddr && i->imm >= 0 && usize(i->imm) < ns_total)
                    str_live[usize(i->imm)] = 1;
                else if (i->op == Op::Syscall
                         && (asm_imm_kind(i->imm) == AsmOp::Blob || asm_imm_kind(i->imm) == AsmOp::NakedBlob)) {
                    i64 raw = asm_imm_arg(i->imm) & ~asm_blob_dual;
                    if (raw >= 0 && usize(raw) < ns_total) str_live[usize(raw)] = 1;
                }
            }
        }
    }
    while (!gqueue.empty()) {
        u32 gi = take_back(gqueue);
        for (const Global::Reloc& r : mod.globals[gi].relocs) {
            if (r.global_index >= 0) mark_glob(usize(r.global_index));
            if (r.string_index >= 0 && usize(r.string_index) < ns_total) str_live[usize(r.string_index)] = 1;
        }
    }

    Vec<i32> str_remap(ns_total, -1);
    Vec<u32> live_strs;
    for (usize i = 0; i < ns_total; ++i)
        if (str_live[i]) str_remap[i] = i32(live_strs.size()), live_strs.push_back(u32(i));

    Vec<i32> glob_remap(ng_total, -1);
    Vec<u32> live_globs;
    for (usize i = 0; i < ng_total; ++i)
        if (glob_live[i]) glob_remap[i] = i32(live_globs.size()), live_globs.push_back(u32(i));

    bool has_debug = false;
    for (const Function* f : all_funcs) {
        if (f->decl_line || !f->lines.empty()) { has_debug = true; break; }
    }
    Vec<String> dbg_files;
    UnorderedMap<String, u32> dbg_file_idx;
    Vec<Pair<u32, u32>> dbg_locs;
    UnorderedMap<u32, u32> dbg_loc_map;
    if (has_debug) {
        auto add_loc = [&](u32 expanded) {
            u32 raw = expanded & ~body_line_flag;
            if (!raw || dbg_loc_map.contains(raw)) return;
            const char* file = nullptr;
            u32 line = 0;
            if (!diag_line_file(raw, &file, &line, true) || !file || !*file || file[0] == '<') {
                dbg_loc_map.emplace(raw, 0u);
                return;
            }
            auto [fit, ffresh] = dbg_file_idx.try_emplace(String(file), u32(dbg_files.size()));
            if (ffresh) dbg_files.push_back(fit->first);
            u32 lid = u32(dbg_locs.size()) + 1;
            dbg_locs.push_back({fit->second, line});
            dbg_loc_map.emplace(raw, lid);
        };
        for (const Function* f : all_funcs) {
            if (f->decl_line) add_loc(f->decl_line);
            for (u32 ln : f->lines)
                if (ln) add_loc(ln);
        }
        if (dbg_locs.empty()) has_debug = false;
    }

    u8 uflags = (meta.cxx ? 1u : 0u) | (meta.has_coroutines ? 2u : 0u) | (meta.gnu_vectors ? 4u : 0u)
              | (has_debug ? 8u : 0u);
    w.u8v(uflags);
    i32 remapped_exc = (meta.exc_flag_global >= 0 && usize(meta.exc_flag_global) < ng_total)
                           ? glob_remap[usize(meta.exc_flag_global)]
                           : -1;
    w.i32v(remapped_exc);
    w.i32v(meta.first_fn_id);
    w.i32v(meta.tu_tls_fini);

    w.u32v(u32(live_strs.size()));
    for (u32 si : live_strs) w.str(mod.strings[si]);

    w.u32v(u32(live_globs.size()));
    for (u32 gi : live_globs) {
        const Global& g = mod.globals[gi];
        const GlobalLinkMeta& gm = meta.globals[gi];
        w.str(g.name);
        w.str(gm.link_sym);
        w.u8v(u8(gm.kind));
        w.str(gm.section_name);
        w.u32v(g.size);
        w.u32v(g.align);
        u8 gf = (g.zero ? 1u : 0u) | (g.tls ? 2u : 0u) | (g.lazy_guard ? 4u : 0u) | (g.readonly ? 8u : 0u);
        w.u8v(gf);
        if (g.zero || g.data.empty()) {
            w.u32v(0);
        } else {
            w.u32v(u32(g.data.size()));
            w.bytes(g.data.data(), g.data.size());
        }
        w.u32v(u32(g.relocs.size()));
        for (const Global::Reloc& r : g.relocs) {
            w.u32v(r.offset);
            w.i32v((r.string_index >= 0 && usize(r.string_index) < ns_total) ? str_remap[usize(r.string_index)] : -1);
            w.i32v((r.global_index >= 0 && usize(r.global_index) < ng_total) ? glob_remap[usize(r.global_index)] : -1);
            w.i64v(r.addend);
        }
    }

    UnorderedMap<const Function*, u32> fn_index;
    fn_index.reserve(all_funcs.size() * 2 + 16);
    for (usize i = 0; i < all_funcs.size(); ++i) fn_index[all_funcs[i]] = u32(i);

    if (defs_out && undefs_out) {
        defs_out->clear();
        undefs_out->clear();
        auto add_sym = [](String& out, StringView s) {
            if (!s.empty()) out.append(s), out += '\n';
        };
        Vec<u8> fn_used(all_funcs.size(), 0);
        for (usize i = 0; i < all_funcs.size(); ++i) {
            const Function* f = all_funcs[i];
            for (const Block* b : f->blocks)
                for (const Inst* inst : b->insts)
                    if (inst->op == Op::Call && inst->callee)
                        if (auto it = fn_index.find(inst->callee); it != fn_index.end())
                            fn_used[it->second] = 1;
        }
        for (const FpEntryMeta& fp : meta.fp_entries)
            if (!fp.is_weak && fp.func_idx < fn_used.size()) fn_used[fp.func_idx] = 1;
        for (const PolyClassMeta& pc : meta.poly_classes) {
            if (!pc.has_objects) continue;
            for (const PolyVOverrideMeta& v : pc.voverrides)
                if (v.target_func_idx < fn_used.size()) fn_used[v.target_func_idx] = 1;
            if (pc.ddel_func_idx >= 0 && usize(pc.ddel_func_idx) < fn_used.size())
                fn_used[usize(pc.ddel_func_idx)] = 1;
            if (pc.mdel_func_idx >= 0 && usize(pc.mdel_func_idx) < fn_used.size())
                fn_used[usize(pc.mdel_func_idx)] = 1;
        }
        for (const ExcTypeMeta& et : meta.exc_types)
            if (et.dtor_func_idx >= 0 && usize(et.dtor_func_idx) < fn_used.size())
                fn_used[usize(et.dtor_func_idx)] = 1;
        for (const CallableEntryMeta& ce : meta.callables)
            if (ce.mgr_func_idx >= 0 && usize(ce.mgr_func_idx) < fn_used.size())
                fn_used[usize(ce.mgr_func_idx)] = 1;
        for (const CallableInvokeMeta& ci : meta.callable_invokes)
            if (ci.invoke_func_idx < fn_used.size()) fn_used[ci.invoke_func_idx] = 1;
        for (usize i = 0; i < meta.funcs.size(); ++i) {
            const FuncLinkMeta& fm = meta.funcs[i];
            if (fm.disp_kind != DispKind::None && fm.default_fn >= 0
                && usize(fm.default_fn) < fn_used.size() && fn_used[i])
                fn_used[usize(fm.default_fn)] = 1;
        }
        for (usize i = 0; i < meta.funcs.size(); ++i) {
            const FuncLinkMeta& fm = meta.funcs[i];
            if (fm.link_sym.empty() || fm.is_tu_init || fm.is_tu_tls_fini) continue;
            if (fm.kind == LinkKind::Strong || fm.kind == LinkKind::Weak || fm.kind == LinkKind::Comdat)
                add_sym(*defs_out, fm.link_sym);
            else if (fm.kind == LinkKind::ExternDecl && fn_used[i])
                add_sym(*undefs_out, fm.link_sym);
        }
        for (u32 gi : live_globs) {
            const GlobalLinkMeta& gm = meta.globals[gi];
            if (gm.link_sym.empty()) continue;
            if (gm.kind == LinkKind::Strong || gm.kind == LinkKind::Weak || gm.kind == LinkKind::Comdat)
                add_sym(*defs_out, gm.link_sym);
            else if (gm.kind == LinkKind::ExternDecl)
                add_sym(*undefs_out, gm.link_sym);
        }
    }

    w.u32v(u32(all_funcs.size()));
    for (usize i = 0; i < all_funcs.size(); ++i) {
        Function& f = *all_funcs[i];
        const FuncLinkMeta& fm = meta.funcs[i];
        u32 saved_dl = f.decl_line;
        if (has_debug && f.decl_line) {
            u32 raw = f.decl_line & ~body_line_flag;
            auto dit = dbg_loc_map.find(raw);
            f.decl_line = (dit != dbg_loc_map.end() && dit->second) ? (dit->second | (saved_dl & body_line_flag)) : 0;
        }
        write_func_header(w, f, fm);
        f.decl_line = saved_dl;
        if (!f.blocks.empty()) write_func_body(w, f, fn_index, glob_remap, str_remap, has_debug ? &dbg_loc_map : nullptr);
    }

    w.u32v(u32(meta.inst_relocs.size()));
    for (const InstIdReloc& ir : meta.inst_relocs) {
        w.u32v(ir.func_idx), w.i32v(ir.inst_id), w.u8v(u8(ir.kind)), w.i64v(ir.local_id);
    }

    w.u32v(u32(meta.global_id_relocs.size()));
    for (const GlobalIdReloc& gr : meta.global_id_relocs) {
        u32 rgi = (gr.global_idx < ng_total && glob_remap[gr.global_idx] >= 0) ? u32(glob_remap[gr.global_idx]) : UINT32_MAX;
        w.u32v(rgi), w.u32v(gr.offset), w.u8v(gr.width), w.u8v(u8(gr.kind)), w.i64v(gr.local_id);
    }

    w.u32v(u32(meta.fp_entries.size()));
    for (const FpEntryMeta& fp : meta.fp_entries) {
        w.i64v(fp.local_id), w.u32v(fp.func_idx), w.str(fp.sig_key);
        w.u8v((fp.is_weak ? 1u : 0u) | (fp.can_wide ? 2u : 0u));
    }

    w.u32v(u32(meta.poly_classes.size()));
    for (const PolyClassMeta& pc : meta.poly_classes) {
        w.i32v(pc.local_cid), w.str(pc.type_key), w.str(pc.type_info_sym);
        w.u32v(pc.size), w.u32v(pc.align), w.u32v(pc.cid_offset);
        w.i32v(pc.ddel_func_idx), w.i32v(pc.mdel_func_idx), w.u8v(u8(pc.has_objects));
        w.u32v(u32(pc.vbase_regions.size()));
        for (const VBaseRegionMeta& vr : pc.vbase_regions)
            w.u32v(vr.offset), w.u32v(vr.extent), w.u32v(vr.ptr_offset);
        w.u32v(u32(pc.bases.size()));
        for (const PolyBaseMeta& b : pc.bases) {
            w.str(b.base_key), w.u32v(b.offset), w.u32v(b.cid_offset);
            w.u8v((b.is_public ? 1u : 0u) | (b.is_ambiguous ? 2u : 0u));
        }
        w.u32v(u32(pc.voverrides.size()));
        for (const PolyVOverrideMeta& v : pc.voverrides) {
            w.str(v.vdisp_key), w.u32v(v.target_func_idx), w.i64v(v.this_delta), w.i64v(v.covar_delta);
            u8 vf = (v.covar_is_ptr ? 1u : 0u) | (v.rebase.active ? 2u : 0u)
                  | (v.rebase.from_vbase ? 4u : 0u) | (v.rebase.to_vbase ? 8u : 0u);
            w.u8v(vf);
            if (v.rebase.active) {
                w.u32v(v.rebase.from_cid_off), w.u32v(v.rebase.from_at);
                w.u32v(v.rebase.to_ptr_off), w.u32v(v.rebase.to_off);
            }
        }
    }

    w.u32v(u32(meta.exc_types.size()));
    for (const ExcTypeMeta& et : meta.exc_types) {
        w.i32v(et.local_id), w.str(et.type_key), w.u32v(et.header_size);
        w.u8v((et.is_ptr ? 1u : 0u) | (et.is_void_ptr ? 2u : 0u) | (et.ptr_const ? 4u : 0u));
        w.i32v(et.dtor_func_idx);
        w.u32v(u32(et.catchable_bases.size()));
        for (const ExcBaseMeta& b : et.catchable_bases) {
            w.str(b.base_key), w.i64v(b.code);
        }
    }

    w.u32v(u32(meta.weak_addrs.size()));
    for (const WeakAddrMeta& wa : meta.weak_addrs) {
        u32 rgi = (wa.global_idx < ng_total && glob_remap[wa.global_idx] >= 0) ? u32(glob_remap[wa.global_idx]) : UINT32_MAX;
        w.u32v(rgi), w.u32v(wa.func_idx);
    }

    w.u32v(u32(meta.weak_inits.size()));
    for (const WeakInitMeta& wi : meta.weak_inits) {
        u32 rgi = (wi.global_idx < ng_total && glob_remap[wi.global_idx] >= 0) ? u32(glob_remap[wi.global_idx]) : UINT32_MAX;
        w.u32v(rgi), w.u32v(wi.offset), w.u32v(wi.func_idx);
    }

    w.u32v(u32(meta.callables.size()));
    for (const CallableEntryMeta& ce : meta.callables)
        w.i64v(ce.local_neg_id), w.i32v(ce.mgr_func_idx), w.u8v(u8(ce.is_inline));

    w.u32v(u32(meta.callable_invokes.size()));
    for (const CallableInvokeMeta& ci : meta.callable_invokes)
        w.str(ci.wrap_key), w.i64v(ci.local_neg_id), w.u32v(ci.invoke_func_idx);

    w.u32v(u32(meta.tu_inits.size()));
    for (const auto& [prio, fidx] : meta.tu_inits) w.u32v(prio), w.u32v(fidx);

    if (has_debug) {
        w.u32v(u32(dbg_files.size()));
        for (const String& df : dbg_files) w.str(df);
        w.u32v(u32(dbg_locs.size()));
        for (const auto& [fi, li] : dbg_locs) w.u32v(fi), w.u32v(li);
    }

    return std::move(w.out);
}

bool ir_unit_usable(StringView blob, String* why) {
    if (blob.size() < 16) return false;
    BinReader r(blob);
    if (r.view(8) != StringView(ir_magic, 8)) return false;
    if (r.u32v() != ir_version) return false;
    String fb = r.str();
    if (r.bad) return false;
    if (!fb.empty()) {
        if (why) *why = std::move(fb);
        return false;
    }
    return true;
}

bool link_ir_units(const Vec<StringView>& blobs, const LinkIrOptions& opts, Module& out) {
    const usize n_units = blobs.size();
    if (n_units == 0) return false;

    // Phase 1: Parse all FTLC-IR1 headers & metadata tables in parallel across jobs().
    Vec<ParsedUnit> units(n_units);
    u64 total_bytes = 0;
    for (StringView b : blobs) total_bytes += b.size();
    parallel_for(iota_order(n_units), max<u64>(total_bytes * 4, work_ns * n_units), [&](u32 idx) {
        parse_ir_unit_header(blobs[idx], units[idx]);
    });

    for (usize u = 0; u < n_units; ++u) {
        if (!units[u].ok) {
            if (opts.fallback_out) *opts.fallback_out = "corrupt FTLC-IR1 object in unit " + std::to_string(u);
            return false;
        }
        if (!units[u].fallback_reason.empty()) {
            if (opts.fallback_out) *opts.fallback_out = units[u].fallback_reason;
            return false;
        }
    }

    // Phase 2: Global symbol resolution (strings, globals, functions, closed-world IDs).
    out = Module{};
    out.global_uses_ready = false;
    i32 first_fn_id = 16;
    for (const ParsedUnit& pu : units) {
        out.coroutines |= pu.has_coroutines;
        out.gnu_vectors |= pu.gnu_vectors;
        first_fn_id = max(first_fn_id, pu.first_fn_id);
    }

    // 2a. Deduplicate strings across all TUs.
    Vec<Vec<i32>> str_maps(n_units);
    UnorderedMap<StringView, i32> str_intern;
    {
        usize est = 0;
        for (const ParsedUnit& pu : units) est += pu.strings.size();
        str_intern.reserve(est + 64);
        for (usize u = 0; u < n_units; ++u) {
            str_maps[u].resize(units[u].strings.size(), -1);
            for (usize s = 0; s < units[u].strings.size(); ++s) {
                StringView sv = units[u].strings[s];
                auto [it, fresh] = str_intern.try_emplace(sv, i32(out.strings.size()));
                if (fresh) out.strings.emplace_back(sv);
                str_maps[u][s] = it->second;
            }
        }
    }
    out.string_used.assign(out.strings.size(), false);

    // 2b. Resolve Globals across all TUs.
    struct GlobalWinner {
        i32 out_idx = -1;
        LinkKind kind = LinkKind::ExternDecl;
        u32 def_unit = UINT32_MAX;
        u32 def_local = UINT32_MAX;
    };
    FlatSymMap<GlobalWinner> glob_sym;
    {
        usize est_g = 0;
        for (const ParsedUnit& pu : units) est_g += pu.globals.size();
        glob_sym.reserve(min(est_g, usize{262144}) + 64);
        out.globals.reserve(min(est_g, usize{262144}) + 64);
    }
    Vec<Vec<i32>> glob_maps(n_units);
    struct GlobSrc {
        u32 unit;
        u32 local;
    };
    Vec<GlobSrc> glob_srcs;
    UnorderedMap<StringView, Vec<i32>> sections;

    auto glob_rank = [](LinkKind k) -> int {
        switch (k) {
            case LinkKind::Strong: return 4;
            case LinkKind::Comdat:
            case LinkKind::Runtime: return 3;
            case LinkKind::Weak: return 2;
            case LinkKind::ExternDecl: return 1;
            case LinkKind::WeakUndef: return 0;
            default: return 0;
        }
    };

    for (usize u = 0; u < n_units; ++u) {
        const ParsedUnit& pu = units[u];
        glob_maps[u].resize(pu.globals.size(), -1);
        for (usize g = 0; g < pu.globals.size(); ++g) {
            const ParsedGlobal& pg = pu.globals[g];
            if (pg.kind == LinkKind::Internal) {
                i32 idx = i32(out.globals.size());
                Global ng;
                ng.name = "__tu" + std::to_string(u) + "." + std::to_string(g) + "." + String(pg.name);
                ng.size = pg.size;
                ng.align = pg.align;
                ng.zero = pg.zero;
                ng.tls = pg.tls;
                ng.lazy_guard = pg.lazy_guard;
                ng.readonly = pg.readonly;
                if (!pg.zero && !pg.data_slice.empty())
                    ng.data.assign(reinterpret_cast<const u8*>(pg.data_slice.data()),
                                   reinterpret_cast<const u8*>(pg.data_slice.data()) + pg.data_slice.size());
                out.lazy_guards |= ng.lazy_guard;
                out.globals.push_back(std::move(ng));
                glob_srcs.push_back({u32(u), u32(g)});
                glob_maps[u][g] = idx;
                if (!pg.section_name.empty()) sections[pg.section_name].push_back(idx);
                continue;
            }
            StringView key = pg.link_sym.empty() ? pg.name : pg.link_sym;
            auto [e, fresh] = glob_sym.try_emplace(key, pg.key_hash);
            if (fresh) {
                i32 idx = i32(out.globals.size());
                Global ng;
                ng.name = String(pg.name);
                ng.size = pg.size;
                ng.align = pg.align;
                ng.zero = pg.zero;
                ng.tls = pg.tls;
                ng.lazy_guard = pg.lazy_guard;
                ng.readonly = pg.readonly;
                if (!pg.zero && !pg.data_slice.empty())
                    ng.data.assign(reinterpret_cast<const u8*>(pg.data_slice.data()),
                                   reinterpret_cast<const u8*>(pg.data_slice.data()) + pg.data_slice.size());
                out.lazy_guards |= ng.lazy_guard;
                out.globals.push_back(std::move(ng));
                glob_srcs.push_back({u32(u), u32(g)});
                e->val = {idx, pg.kind, u32(u), u32(g)};
                if (!pg.section_name.empty()) sections[pg.section_name].push_back(idx);
            } else {
                GlobalWinner& gw = e->val;
                if (gw.kind == LinkKind::Strong && pg.kind == LinkKind::Strong) {
                    if (opts.allow_multiple_definition) {
                        glob_maps[u][g] = gw.out_idx;
                        continue;
                    }
                    fatal("multiple definition of global '{}'", key);
                }
                int r_new = glob_rank(pg.kind), r_old = glob_rank(gw.kind);
                bool better_init = r_new == r_old && r_new != 4
                    && out.globals[usize(gw.out_idx)].zero
                    && units[gw.def_unit].globals[gw.def_local].relocs.empty()
                    && (!pg.zero || !pg.relocs.empty());
                if (r_new > r_old || better_init) {
                    Global& ng = out.globals[usize(gw.out_idx)];
                    ng.size = max(ng.size, pg.size);
                    ng.align = max(ng.align, pg.align);
                    ng.zero = pg.zero;
                    ng.tls = pg.tls;
                    ng.lazy_guard = pg.lazy_guard;
                    ng.readonly = pg.readonly;
                    ng.data.clear();
                    if (!pg.zero && !pg.data_slice.empty())
                        ng.data.assign(reinterpret_cast<const u8*>(pg.data_slice.data()),
                                       reinterpret_cast<const u8*>(pg.data_slice.data()) + pg.data_slice.size());
                    out.lazy_guards |= ng.lazy_guard;
                    gw.kind = pg.kind;
                    gw.def_unit = u32(u);
                    gw.def_local = u32(g);
                    glob_srcs[usize(gw.out_idx)] = {u32(u), u32(g)};
                }
            }
            glob_maps[u][g] = e->val.out_idx;
        }
    }

    // Track exc_flag global and resolve external native globals.
    if (opts.native_syms || opts.export_extern_c || opts.allow_unresolved_extern_c) {
        for (const auto& ent : glob_sym.tab) {
            if (!ent.hash) continue;
            StringView key = ent.key;
            const GlobalWinner& gw = ent.val;
            Global& ng = out.globals[usize(gw.out_idx)];
            if (gw.kind == LinkKind::ExternDecl && (opts.native_syms || opts.allow_unresolved_extern_c)) {
                u64 sz = 0;
                bool matched = false;
                if (opts.native_syms) {
                    if (auto it = opts.native_syms->find(String(key)); it != opts.native_syms->end())
                        matched = true, sz = it->second.second;
                }
                if (!matched && opts.allow_unresolved_extern_c && !key.empty() && !key.starts_with("__ftl")
                    && key.find_first_of(":<>() ") == StringView::npos) {
                    matched = true;
                }
                if (matched) {
                    ng.name = String(key);
                    ng.external_import = true;
                    ng.size = max(ng.size, u32(sz));
                    ng.zero = true;
                    ng.data.clear();
                }
            } else if (opts.export_extern_c && (gw.kind == LinkKind::Strong || gw.kind == LinkKind::Weak)
                       && !ng.tls && !ng.lazy_guard && !key.empty() && !key.starts_with("__")
                       && !key.starts_with(".") && key.find_first_of(":<>() ") == StringView::npos
                       && key != "environ" && key != "stdin" && key != "stdout" && key != "stderr"
                       && key != "errno" && key != "optarg" && key != "optind" && key != "opterr"
                       && key != "optopt" && key != "tzname" && key != "timezone" && key != "daylight") {
                ng.name = String(key);
                ng.external_export = true;
            }
        }
    }
    Vec<String> undef_global_sym(out.globals.size());
    for (const auto& ent : glob_sym.tab) {
        if (!ent.hash) continue;
        StringView key = ent.key;
        const GlobalWinner& gw = ent.val;
        if (gw.kind == LinkKind::ExternDecl && !out.globals[usize(gw.out_idx)].external_import
            && !key.empty() && !key.starts_with("__start_") && !key.starts_with("__stop_")
            && !key.starts_with("__ftl_") && key != "environ" && key != "stdin" && key != "stdout"
            && key != "stderr" && key != "errno") {
            undef_global_sym[usize(gw.out_idx)] = String(key);
        }
    }
    for (usize u = 0; u < n_units; ++u) {
        if (units[u].exc_flag_global >= 0 && usize(units[u].exc_flag_global) < glob_maps[u].size()) {
            out.exc_flag = glob_maps[u][usize(units[u].exc_flag_global)];
            break;
        }
    }

    // 2c. Resolve Functions across all TUs (headers ONLY — winning bodies materialized in Phase 3!).
    struct FuncWinner {
        Function* fn = nullptr;
        LinkKind kind = LinkKind::ExternDecl;
        u32 def_unit = UINT32_MAX;
        u32 def_local = UINT32_MAX;
        bool has_body = false;
        bool is_extern_c = false;
        Vec<Pair<u16, StringView>> fp_params;
    };
    auto fn_rank = [&](LinkKind k, bool has_body, usize unit_idx) -> int {
        if (!has_body && k != LinkKind::Dispatcher) return k == LinkKind::WeakUndef ? 0 : 1;
        switch (k) {
            case LinkKind::Dispatcher: return 6;
            case LinkKind::Strong: return 5;
            case LinkKind::Runtime: return (opts.bridge_override && unit_idx == 0) ? 4 : 3;
            case LinkKind::Comdat: return 3;
            case LinkKind::Weak: return 2;
            default: return 1;
        }
    };

    FlatSymMap<FuncWinner> fn_sym;
    Vec<Vec<Function*>> fn_maps(n_units);
    struct BodyJob {
        Function* fn;
        u32 unit;
        u32 local;
    };
    Vec<BodyJob> body_jobs;
    Vec<Function*> all_out_funcs;
    {
        usize est_f = 0;
        for (const ParsedUnit& pu : units) est_f += pu.funcs.size();
        fn_sym.reserve(min(est_f, usize{1048576}) + 64);
        all_out_funcs.reserve(min(est_f, usize{1048576}) + 64);
        body_jobs.reserve(min(est_f, usize{1048576}) + 64);
    }

    struct DispRecord {
        Function* fn = nullptr;
        StringView disp_key;
        StringView aux_key;
        u32 cid_offset = 0;
        u32 default_unit = UINT32_MAX;
        i32 default_local = -1;
        DispKind kind = DispKind::None;
        u8 self_param = 0;
        bool is_pure = false;
        bool fp_noproto = false;
        bool fp_can_wide = false;
    };
    UnorderedMap<StringView, DispRecord> disp_map;
    disp_map.reserve(4096);
    Function* main_fn = nullptr;
    Function* pure_virt_fn = nullptr;
    Function* free_fn = nullptr;
    Function* fp_wide_fn[2] = {nullptr, nullptr};

    Vec<Pair<u32, Function*>> all_tu_inits;
    Vec<Function*> all_tu_tls_finis;

    auto arena_copy_sv = [](StringView s) -> StringView {
        if (s.empty()) return {};
        char* p = static_cast<char*>(arena().alloc(s.size(), 1));
        std::memcpy(p, s.data(), s.size());
        return StringView(p, s.size());
    };
    auto is_local_key = [](StringView k) -> bool {
        if (k.find("(anonymous") != StringView::npos || k.find("__lambda") != StringView::npos
            || k.find("::(") != StringView::npos)
            return true;
        for (usize p = k.find('@'); p != StringView::npos; p = k.find('@', p + 1))
            if (p + 1 < k.size() && k[p + 1] >= '0' && k[p + 1] <= '9'
                && !(p >= 13 && k.substr(p - 13, 13) == "__anon_struct"))
                return true;
        return false;
    };
    String tu_key_tmp, dkey_buf, uname_buf;
    auto tu_key_view = [&](usize u, StringView k, String& scratch) -> StringView {
        if (!is_local_key(k)) return k;
        scratch.clear();
        scratch += "@tu";
        scratch += std::to_string(u);
        scratch += "::";
        scratch.append(k.data(), k.size());
        return StringView(scratch);
    };
    auto tu_key_intern = [&](usize u, StringView k) -> StringView {
        if (!is_local_key(k)) return k;
        return arena_copy_sv(tu_key_view(u, k, tu_key_tmp));
    };

    for (usize u = 0; u < n_units; ++u) {
        ParsedUnit& pu = units[u];
        fn_maps[u].resize(pu.funcs.size(), nullptr);
        for (usize f = 0; f < pu.funcs.size(); ++f) {
            ParsedFuncHeader& fh = pu.funcs[f];
            if (fh.kind == LinkKind::Dispatcher) {
                bool qual_disp = fh.disp_kind != DispKind::FpPtr && fh.disp_kind != DispKind::FpWrap
                    && fh.disp_kind != DispKind::CallableMgr && fh.disp_kind != DispKind::FpWide;
                StringView dk = qual_disp ? tu_key_view(u, fh.disp_key, tu_key_tmp) : fh.disp_key;
                String aux_tmp;
                StringView ak = qual_disp ? tu_key_view(u, fh.aux_key, aux_tmp) : fh.aux_key;
                dkey_buf.clear();
                dkey_buf += std::to_string(u8(fh.disp_kind));
                dkey_buf.push_back(':');
                dkey_buf.append(dk.data(), dk.size());
                dkey_buf.push_back('\x1f');
                dkey_buf.append(ak.data(), ak.size());
                auto it = disp_map.find(StringView(dkey_buf));
                if (it == disp_map.end()) {
                    StringView stable_dkey = arena_copy_sv(dkey_buf);
                    StringView stable_dk = (dk.data() == fh.disp_key.data()) ? fh.disp_key : arena_copy_sv(dk);
                    StringView stable_ak = (ak.data() == fh.aux_key.data()) ? fh.aux_key : arena_copy_sv(ak);
                    Function* df = alloc_func_shell(fh, fh.name);
                    all_out_funcs.push_back(df);
                    DispRecord& dr = disp_map[stable_dkey];
                    dr.fn = df;
                    dr.kind = fh.disp_kind;
                    dr.disp_key = stable_dk;
                    dr.aux_key = stable_ak;
                    dr.cid_offset = fh.cid_offset;
                    dr.self_param = fh.self_param;
                    dr.is_pure = fh.is_pure;
                    dr.fp_noproto = fh.fp_noproto;
                    dr.fp_can_wide = fh.fp_can_wide;
                    if (fh.disp_kind == DispKind::FpWide)
                        fp_wide_fn[fh.disp_key == "f" ? 1 : 0] = df;
                    if (fh.default_fn >= 0) {
                        dr.default_unit = u32(u);
                        dr.default_local = fh.default_fn;
                    }
                    fn_maps[u][f] = df;
                } else {
                    if (it->second.default_local < 0 && fh.default_fn >= 0) {
                        it->second.default_unit = u32(u);
                        it->second.default_local = fh.default_fn;
                    }
                    fn_maps[u][f] = it->second.fn;
                }
                continue;
            }
            if (fh.kind == LinkKind::Internal) {
                uname_buf.clear();
                uname_buf += "__tu";
                uname_buf += std::to_string(u);
                uname_buf.push_back('.');
                uname_buf += std::to_string(f);
                uname_buf.push_back('.');
                uname_buf.append(fh.name.data(), fh.name.size());
                Function* nf = alloc_func_shell(fh, uname_buf);
                all_out_funcs.push_back(nf);
                fn_maps[u][f] = nf;
                if (fh.has_body) body_jobs.push_back({nf, u32(u), u32(f)});
                continue;
            }
            StringView key = fh.link_sym.empty() ? fh.name : fh.link_sym;
            auto [e, fresh] = fn_sym.try_emplace(key, fh.key_hash);
            if (fresh) {
                Function* nf = alloc_func_shell(fh, fh.name);
                all_out_funcs.push_back(nf);
                e->val = {nf, fh.kind, u32(u), u32(f), fh.has_body, fh.is_extern_c, std::move(fh.fp_params)};
                if (fh.is_main && fh.has_body) main_fn = nf;
            } else {
                FuncWinner& fw = e->val;
                fw.is_extern_c |= fh.is_extern_c;
                if (fw.fp_params.empty() && !fh.fp_params.empty()) fw.fp_params = std::move(fh.fp_params);
                if (fw.kind == LinkKind::Strong && fw.has_body && fh.kind == LinkKind::Strong && fh.has_body) {
                    if (opts.allow_multiple_definition) {
                        fn_maps[u][f] = fw.fn;
                        continue;
                    }
                    fatal("multiple definition of '{}'", key);
                }
                int r_new = fn_rank(fh.kind, fh.has_body, u);
                int r_old = fn_rank(fw.kind, fw.has_body, fw.def_unit);
                if (r_new > r_old) {
                    // Adopt winning definition's attributes & ABI metadata.
                    Function* nf = fw.fn;
                    nf->ret_ty = fh.ret_ty;
                    nf->params = std::move(fh.params);
                    unpack_func_flags(*nf, fh.flags);
                    nf->attrs = fh.attrs;
                    nf->align = fh.align;
                    nf->target_isa = fh.target_isa;
                    nf->low_isa = fh.low_isa;
                    nf->sret_size = fh.sret_size;
                    nf->late_size = fh.late_size;
                    nf->ret_align = fh.ret_align;
                    nf->ret_pieces = std::move(fh.ret_pieces);
                    nf->arg_pieces = std::move(fh.arg_pieces);
                    nf->restrict_params = std::move(fh.restrict_params);
                    nf->deref_params = std::move(fh.deref_params);
                    fw.kind = fh.kind;
                    fw.def_unit = u32(u);
                    fw.def_local = u32(f);
                    fw.has_body = fh.has_body;
                    if (fh.is_main && fh.has_body) main_fn = nf;
                }
            }
            fn_maps[u][f] = e->val.fn;
        }
    }

    UnorderedMap<const Function*, Vec<Pair<u16, StringView>>> ext_fp_params;
    bool any_external_import = false;
    // Add winning non-internal function bodies to body_jobs.
    for (auto& ent : fn_sym.tab) {
        if (!ent.hash) continue;
        StringView key = ent.key;
        FuncWinner& fw = ent.val;
        if (fw.has_body) {
            body_jobs.push_back({fw.fn, fw.def_unit, fw.def_local});
            fw.fn->undefined = false;
            fw.fn->c_linkage = fw.is_extern_c;
            if (opts.export_extern_c && fw.is_extern_c && fw.kind != LinkKind::Runtime && !fw.fn->is_runtime
                && fw.fn != main_fn && !key.starts_with("__ftl") && !key.starts_with("__tu")) {
                fw.fn->name = String(key);
                fw.fn->external_export = true;
            }
        } else if ((opts.native_syms || opts.allow_unresolved_extern_c)
                   && (fw.is_extern_c || key.find_first_of(":<>() ") == StringView::npos)
                   && ((opts.native_syms && opts.native_syms->contains(String(key)))
                       || (opts.allow_unresolved_extern_c && !fw.fn->is_runtime && !key.empty()
                           && !key.starts_with("__ftl") && key.find_first_of(":<>() ") == StringView::npos))) {
            fw.fn->name = String(key);
            fw.fn->external_import = true;
            fw.fn->undefined = false;
            fw.fn->keeps_exc_flag = true;
            fw.fn->exc_entry_clear = false;
            any_external_import = true;
            if (!fw.fp_params.empty()) ext_fp_params[fw.fn] = std::move(fw.fp_params);
            if (fw.fn->reg_ret) out.has_external_reg_ret = true;
        } else if (fw.kind == LinkKind::WeakUndef) {
            fw.fn->undefined = true;
            Block* b = fw.fn->new_block();
            append_inst(fw.fn, b, Op::Unreachable, Ty::None);
        } else {
            fw.fn->undefined = true;
        }
        if (fw.fn->name == "__ftl_pure_virtual") pure_virt_fn = fw.fn;
        if (fw.fn->name == "free" && fw.fn->is_runtime) free_fn = fw.fn;
    }

    // Collect TU init / TLS fini functions in reverse link order (dependencies appear after
    // dependents on POSIX link lines, matching ld.so topological shared-library init order),
    // while preserving declaration order within each TU and explicit init_priority ordering.
    for (usize u = n_units; u-- > 0;) {
        for (auto [prio, lidx] : units[u].tu_inits)
            if (lidx < fn_maps[u].size() && fn_maps[u][lidx]) all_tu_inits.push_back({prio, fn_maps[u][lidx]});
        if (units[u].tu_tls_fini >= 0 && usize(units[u].tu_tls_fini) < fn_maps[u].size())
            all_tu_tls_finis.push_back(fn_maps[u][usize(units[u].tu_tls_fini)]);
    }

    // 2d. Assign global Function-Pointer IDs (`fn_id`) across all TUs.
    Vec<UnorderedMap<i64, i64>> fp_id_maps(n_units);
    UnorderedMap<const Function*, i64> fn_to_gid;
    UnorderedMap<i64, Function*> gid_to_fn;
    UnorderedMap<StringView, Vec<Pair<i64, Function*>>> fp_by_sig;
    UnorderedMap<StringView, UnorderedSet<i64>> fp_sig_seen;
    Vec<Pair<i64, Function*>> fp_wide_arms;
    UnorderedSet<i64> fp_wide_seen;
    i64 next_fp_id = first_fn_id;

    for (usize u = 0; u < n_units; ++u) {
        for (const ParsedFpEntry& fe : units[u].fp_entries) {
            if (fe.func_idx >= fn_maps[u].size()) continue;
            Function* target = fn_maps[u][fe.func_idx];
            if (!target) continue;
            if (fe.is_weak && target->undefined) {
                fp_id_maps[u][fe.local_id] = 0;
                continue;
            }
            auto [it, fresh] = fn_to_gid.try_emplace(target, next_fp_id);
            if (fresh) {
                gid_to_fn[next_fp_id] = target;
                ++next_fp_id;
            }
            i64 gid = it->second;
            fp_id_maps[u][fe.local_id] = gid;
            if (fp_sig_seen[fe.sig_key].insert(gid).second)
                fp_by_sig[fe.sig_key].push_back({gid, target});
            if (fe.can_wide && fp_wide_seen.insert(gid).second)
                fp_wide_arms.push_back({gid, target});
        }
    }
    out.fn_ids = next_fp_id - 1;

    // 2d2. Assign global Callable IDs (negative, preserving bit 0 parity: even=inline, odd=heap).
    Vec<UnorderedMap<i64, i64>> call_id_maps(n_units);
    Vec<Pair<i64, Function*>> callable_mgr_arms;
    UnorderedMap<StringView, Vec<Pair<i64, Function*>>> callable_inv_by_wk;
    i64 next_call_seq = 0;
    for (usize u = 0; u < n_units; ++u) {
        for (const CallableEntryMeta& ce : units[u].callables) {
            ++next_call_seq;
            i64 gcid = -(2 * next_call_seq + (ce.is_inline ? 0 : 1));
            call_id_maps[u][ce.local_neg_id] = gcid;
            if (ce.mgr_func_idx >= 0 && usize(ce.mgr_func_idx) < fn_maps[u].size() && fn_maps[u][usize(ce.mgr_func_idx)])
                callable_mgr_arms.push_back({gcid, fn_maps[u][usize(ce.mgr_func_idx)]});
        }
        for (const ParsedCallableInvoke& ci : units[u].callable_invokes) {
            if (ci.invoke_func_idx >= fn_maps[u].size()) continue;
            Function* inv = fn_maps[u][ci.invoke_func_idx];
            if (!inv) continue;
            auto it = call_id_maps[u].find(ci.local_neg_id);
            if (it == call_id_maps[u].end()) continue;
            callable_inv_by_wk[ci.wrap_key].push_back({it->second, inv});
        }
    }

    // 2e. Assign global Polymorphic Class IDs (`class_id`) across all TUs.
    Vec<UnorderedMap<i32, i32>> cid_maps(n_units);
    UnorderedMap<StringView, i32> class_to_cid;
    struct MergedPolyBase {
        u32 offset = 0;
        u32 cid_offset = 0;
        bool is_public = true;
        bool is_ambiguous = false;
    };
    struct MergedPolyClass {
        StringView type_key;
        StringView type_info_sym;
        UnorderedMap<StringView, MergedPolyBase> bases;
        UnorderedMap<StringView, VArm> voverrides;
        Vec<VBaseRegionMeta> vbase_regions;
        Function* ddel_fn = nullptr;
        Function* mdel_fn = nullptr;
        i32 cid = 0;
        u32 size = 0;
        u32 align = 0;
        u32 cid_offset = 0;
        bool has_objects = false;
    };
    Vec<MergedPolyClass> merged_poly;
    class_to_cid.reserve(16384);
    merged_poly.reserve(16384);

    for (usize u = 0; u < n_units; ++u) {
        if (!units[u].poly_classes.empty()) cid_maps[u].reserve(units[u].poly_classes.size() * 2);
        for (const ParsedPolyClass& pc : units[u].poly_classes) {
            StringView ptk_v = tu_key_view(u, pc.type_key, tu_key_tmp);
            auto it = class_to_cid.find(ptk_v);
            i32 gcid;
            if (it == class_to_cid.end()) {
                StringView stable_ptk = (ptk_v.data() == pc.type_key.data()) ? pc.type_key : arena_copy_sv(ptk_v);
                gcid = i32(merged_poly.size()) + 1;
                class_to_cid.emplace(stable_ptk, gcid);
                MergedPolyClass mpc;
                mpc.cid = gcid;
                mpc.type_key = stable_ptk;
                mpc.size = pc.size;
                mpc.align = pc.align;
                mpc.cid_offset = pc.cid_offset;
                mpc.vbase_regions = pc.vbase_regions;
                merged_poly.push_back(std::move(mpc));
            } else {
                gcid = it->second;
            }
            cid_maps[u][pc.local_cid] = gcid;
            MergedPolyClass& mpc = merged_poly[usize(gcid - 1)];
            mpc.has_objects |= pc.has_objects;
            if (!mpc.size && pc.size) mpc.size = pc.size;
            if (!mpc.align && pc.align) mpc.align = pc.align;
            if (mpc.vbase_regions.empty() && !pc.vbase_regions.empty()) mpc.vbase_regions = pc.vbase_regions;
            if (mpc.type_info_sym.empty() && !pc.type_info_sym.empty()) mpc.type_info_sym = pc.type_info_sym;
            if (!mpc.ddel_fn && pc.ddel_func_idx >= 0 && usize(pc.ddel_func_idx) < fn_maps[u].size())
                mpc.ddel_fn = fn_maps[u][usize(pc.ddel_func_idx)];
            if (!mpc.mdel_fn && pc.mdel_func_idx >= 0 && usize(pc.mdel_func_idx) < fn_maps[u].size())
                mpc.mdel_fn = fn_maps[u][usize(pc.mdel_func_idx)];
            for (const ParsedPolyBase& b : pc.bases) {
                StringView bk = tu_key_view(u, b.base_key, tu_key_tmp);
                if (!mpc.bases.contains(bk)) {
                    StringView stable_bk = (bk.data() == b.base_key.data()) ? b.base_key : arena_copy_sv(bk);
                    mpc.bases.emplace(stable_bk, MergedPolyBase{b.offset, b.cid_offset, b.is_public, b.is_ambiguous});
                }
            }
            for (const ParsedPolyVOverride& vo : pc.voverrides) {
                if (vo.target_func_idx >= fn_maps[u].size()) continue;
                Function* tf = fn_maps[u][vo.target_func_idx];
                if (!tf) continue;
                StringView vk = tu_key_view(u, vo.vdisp_key, tu_key_tmp);
                if (!mpc.voverrides.contains(vk)) {
                    StringView stable_vk = (vk.data() == vo.vdisp_key.data()) ? vo.vdisp_key : arena_copy_sv(vk);
                    mpc.voverrides.emplace(stable_vk,
                                           VArm{tf, vo.this_delta, vo.covar_delta, vo.rebase, gcid, vo.covar_is_ptr});
                }
            }
        }
    }

    // 2f. Assign global Exception Type IDs (`exc_type_id`) across all TUs.
    Vec<UnorderedMap<i32, i32>> exc_id_maps(n_units);
    UnorderedMap<StringView, i32> exc_to_id;
    struct MergedExcType {
        i32 gid = 0;
        StringView type_key;
        u32 header_size = 16;
        bool is_ptr = false, is_void_ptr = false, ptr_const = false;
        Function* dtor = nullptr;
        UnorderedMap<StringView, i64> catchable_bases;
    };
    Vec<MergedExcType> merged_exc;

    for (usize u = 0; u < n_units; ++u) {
        for (const ParsedExcType& et : units[u].exc_types) {
            StringView etk_v = tu_key_view(u, et.type_key, tu_key_tmp);
            auto it = exc_to_id.find(etk_v);
            i32 gid;
            if (it == exc_to_id.end()) {
                StringView stable_etk = (etk_v.data() == et.type_key.data()) ? et.type_key : arena_copy_sv(etk_v);
                gid = i32(merged_exc.size()) + 1;
                exc_to_id.emplace(stable_etk, gid);
                MergedExcType met;
                met.gid = gid;
                met.type_key = stable_etk;
                met.header_size = et.header_size;
                met.is_ptr = et.is_ptr;
                met.is_void_ptr = et.is_void_ptr;
                met.ptr_const = et.ptr_const;
                merged_exc.push_back(std::move(met));
            } else {
                gid = it->second;
            }
            exc_id_maps[u][et.local_id] = gid;
            MergedExcType& met = merged_exc[usize(gid - 1)];
            met.header_size = max(met.header_size, et.header_size);
            if (!met.dtor && et.dtor_func_idx >= 0 && usize(et.dtor_func_idx) < fn_maps[u].size())
                met.dtor = fn_maps[u][usize(et.dtor_func_idx)];
            for (const ParsedExcBase& eb : et.catchable_bases)
                met.catchable_bases.try_emplace(tu_key_intern(u, eb.base_key), eb.code);
        }
    }

    // 2g. Patch Global relocations & Global ID relocations (for winning globals).
    for (usize gi = 0; gi < out.globals.size(); ++gi) {
        auto [u, lg] = glob_srcs[gi];
        const ParsedGlobal& pg = units[u].globals[lg];
        Global& ng = out.globals[gi];
        ng.relocs.reserve(pg.relocs.size());
        for (const Global::Reloc& r : pg.relocs) {
            Global::Reloc nr = r;
            if (r.string_index >= 0 && usize(r.string_index) < str_maps[u].size()) {
                nr.string_index = str_maps[u][usize(r.string_index)];
                out.string_used[usize(nr.string_index)] = true;
            }
            if (r.global_index >= 0 && usize(r.global_index) < glob_maps[u].size()) {
                nr.global_index = glob_maps[u][usize(r.global_index)];
            }
            ng.relocs.push_back(nr);
        }
    }
    Vec<Vec<Pair<IdRelocKind, i64>>> glob_live_ids(out.globals.size());
    for (usize u = 0; u < n_units; ++u) {
        for (const GlobalIdReloc& gr : units[u].global_id_relocs) {
            if (gr.global_idx >= glob_maps[u].size()) continue;
            i32 gi = glob_maps[u][gr.global_idx];
            if (glob_srcs[usize(gi)].unit != u || glob_srcs[usize(gi)].local != gr.global_idx) continue;
            Global& ng = out.globals[usize(gi)];
            if (ng.data.size() < gr.offset + gr.width) ng.data.resize(gr.offset + gr.width, 0);
            ng.zero = false;
            if (gr.kind == IdRelocKind::FuncId) {
                i64 val = 0;
                if (auto it = fp_id_maps[u].find(gr.local_id); it != fp_id_maps[u].end()) val = it->second;
                std::memcpy(ng.data.data() + gr.offset, &val, min<usize>(gr.width, 8));
                if (val) glob_live_ids[usize(gi)].push_back({IdRelocKind::FuncId, val});
            } else if (gr.kind == IdRelocKind::ClassId) {
                i32 val = 0;
                if (auto it = cid_maps[u].find(i32(gr.local_id)); it != cid_maps[u].end()) val = it->second;
                std::memcpy(ng.data.data() + gr.offset, &val, min<usize>(gr.width, 4));
                if (val) glob_live_ids[usize(gi)].push_back({IdRelocKind::ClassId, i64(val)});
            } else if (gr.kind == IdRelocKind::ExcTypeId) {
                i32 val = 0;
                if (auto it = exc_id_maps[u].find(i32(gr.local_id)); it != exc_id_maps[u].end()) val = it->second;
                std::memcpy(ng.data.data() + gr.offset, &val, min<usize>(gr.width, 4));
            } else if (gr.kind == IdRelocKind::CallableId) {
                i64 val = 0;
                if (auto it = call_id_maps[u].find(gr.local_id); it != call_id_maps[u].end()) val = it->second;
                std::memcpy(ng.data.data() + gr.offset, &val, min<usize>(gr.width, 8));
                if (val) glob_live_ids[usize(gi)].push_back({IdRelocKind::CallableId, val});
            }
        }
        // Apply weak_addrs & weak_inits zeroing if the target function remained undefined.
        for (const WeakAddrMeta& wa : units[u].weak_addrs) {
            if (wa.global_idx >= glob_maps[u].size() || wa.func_idx >= fn_maps[u].size()) continue;
            Function* f = fn_maps[u][wa.func_idx];
            i32 gi = glob_maps[u][wa.global_idx];
            if (f && f->undefined && glob_srcs[usize(gi)].unit == u && glob_srcs[usize(gi)].local == wa.global_idx)
                std::fill(out.globals[usize(gi)].data.begin(), out.globals[usize(gi)].data.end(), 0);
        }
        for (const WeakInitMeta& wi : units[u].weak_inits) {
            if (wi.global_idx >= glob_maps[u].size() || wi.func_idx >= fn_maps[u].size()) continue;
            Function* f = fn_maps[u][wi.func_idx];
            i32 gi = glob_maps[u][wi.global_idx];
            if (f && f->undefined && glob_srcs[usize(gi)].unit == u && glob_srcs[usize(gi)].local == wi.global_idx
                && out.globals[usize(gi)].data.size() >= wi.offset + target_ptr_size)
                std::fill_n(out.globals[usize(gi)].data.begin() + wi.offset, target_ptr_size, 0);
        }
    }

    // Merge custom __attribute__((section(...))) globals into contiguous __start_/__stop_ blobs.
    if (!sections.empty()) {
        Vec<Pair<i32, i64>> moved(out.globals.size(), {-1, 0});
        for (auto& [sname, gids] : sections) {
            if (gids.empty()) continue;
            i32 first = gids[0];
            Global& obj = out.globals[usize(first)];
            String sname_str(sname);
            obj.name = "__start_" + sname_str;
            if (obj.data.size() < obj.size) obj.data.resize(obj.size, 0);
            for (usize k = 1; k < gids.size(); ++k) {
                Global& g = out.globals[usize(gids[k])];
                u32 al = max<u32>(g.align, 1);
                u32 at = (obj.size + al - 1) / al * al;
                obj.data.resize(at, 0);
                if (!g.data.empty()) obj.data.insert(obj.data.end(), g.data.begin(), g.data.end());
                obj.size = at + g.size;
                obj.data.resize(obj.size, 0);
                obj.align = max(obj.align, al);
                obj.zero &= g.zero;
                obj.readonly &= g.readonly;
                for (const Global::Reloc& r : g.relocs)
                    obj.relocs.push_back({r.offset + at, r.string_index, r.global_index, r.addend});
                g.relocs.clear();
                if (!glob_live_ids[usize(gids[k])].empty()) {
                    auto& dst = glob_live_ids[usize(first)];
                    auto& src = glob_live_ids[usize(gids[k])];
                    dst.insert(dst.end(), src.begin(), src.end());
                    src.clear();
                }
                moved[usize(gids[k])] = {first, at};
            }
            String start_s = "__start_" + sname_str, stop_s = "__stop_" + sname_str;
            if (auto* e = glob_sym.find(StringView(start_s)); e && e->val.out_idx != first)
                moved[usize(e->val.out_idx)] = {first, 0};
            if (auto* e = glob_sym.find(StringView(stop_s)); e)
                moved[usize(e->val.out_idx)] = {first, i64(obj.size)};
        }
        for (Global& g : out.globals)
            for (Global::Reloc& r : g.relocs)
                if (r.global_index >= 0 && moved[usize(r.global_index)].first >= 0) {
                    r.addend += moved[usize(r.global_index)].second;
                    r.global_index = moved[usize(r.global_index)].first;
                }
    }

    // Merge per-unit debug file/line tables when any unit carries -g metadata.
    Vec<u32> dbg_loc_bases(n_units, 0);
    {
        UnorderedMap<StringView, u32> g_dbg_files;
        for (usize u = 0; u < n_units; ++u) {
            if (!units[u].has_debug || units[u].dbg_locs.empty()) continue;
            dbg_loc_bases[u] = u32(out.debug_locs.size());
            Vec<u32> fmap(units[u].dbg_files.size(), 0);
            for (usize i = 0; i < units[u].dbg_files.size(); ++i) {
                StringView fsv = units[u].dbg_files[i];
                auto it = g_dbg_files.find(fsv);
                if (it == g_dbg_files.end()) {
                    u32 id = u32(out.debug_files.size());
                    out.debug_files.emplace_back(fsv);
                    g_dbg_files.emplace(StringView(out.debug_files.back()), id);
                    fmap[i] = id;
                } else {
                    fmap[i] = it->second;
                }
            }
            out.debug_locs.reserve(out.debug_locs.size() + units[u].dbg_locs.size());
            for (const auto& [fi, li] : units[u].dbg_locs)
                out.debug_locs.push_back({fi < fmap.size() ? fmap[fi] : 0u, li});
        }
        if (!out.debug_locs.empty()) {
            for (const BodyJob& jb : body_jobs) {
                if (!units[jb.unit].has_debug) continue;
                u32 dl = jb.fn->decl_line;
                u32 raw = dl & ~body_line_flag;
                if (raw) jb.fn->decl_line = (raw + dbg_loc_bases[jb.unit]) | (dl & body_line_flag);
            }
        }
    }

    // Phase 3: Materialize ONLY the winning function bodies & remap indices IN PARALLEL!
    Atomic<bool> mat_fail{false};
    Vec<Vec<Pair<Inst*, i64>>> job_fp_consts(any_external_import ? body_jobs.size() : 0);
    Vec<u8> job_has_ext(any_external_import ? body_jobs.size() : 0, 0);
    Vec<MatEdges> job_edges(body_jobs.size());
    UnorderedMap<const Function*, u32> fn_to_job;
    fn_to_job.reserve(body_jobs.size() * 2 + 16);
    u64 mat_work = 0;
    for (usize idx = 0; idx < body_jobs.size(); ++idx) {
        body_jobs[idx].fn->inline_id = u32(idx);
        fn_to_job.emplace(body_jobs[idx].fn, u32(idx));
        mat_work += units[body_jobs[idx].unit].funcs[body_jobs[idx].local].body_slice.size() * 8;
    }
    parallel_for(iota_order(body_jobs.size()), max<u64>(mat_work, work_ns * body_jobs.size()), [&](u32 idx) {
        const BodyJob& jb = body_jobs[idx];
        RemapCtx ctx{
            &fn_maps[jb.unit], &glob_maps[jb.unit], &str_maps[jb.unit],
            &fp_id_maps[jb.unit], &cid_maps[jb.unit], &exc_id_maps[jb.unit], &call_id_maps[jb.unit], &units[jb.unit],
            any_external_import ? &job_fp_consts[idx] : nullptr,
            any_external_import ? &job_has_ext[idx] : nullptr,
            &job_edges[idx],
            dbg_loc_bases[jb.unit]
        };
        if (!materialize_func_body(jb.fn, units[jb.unit].funcs[jb.local], jb.local, ctx))
            mat_fail.store(true, std::memory_order_relaxed);
    });
    if (mat_fail.load()) {
        for (Function* f : all_out_funcs) f->inline_id = ~0u;
        if (opts.fallback_out) *opts.fallback_out = "failed to materialize FTLC-IR1 function body";
        return false;
    }

    // Phase 3b: Automatic native callback thunks when FTLC function pointers cross into native external_import C libs.
    UnorderedMap<Function*, Function*> cb_getter_to_entry;
    if (any_external_import) {
        Function* bridge_enter_fn = nullptr;
        if (auto* e = fn_sym.find("__ftl_glibc_bridge_enter"); e && e->val.has_body)
            bridge_enter_fn = e->val.fn;
        UnorderedMap<Function*, Function*> cb_target_to_getter;
        UnorderedMap<StringView, Function*> cb_sig_to_conv;
        u32 cb_seq = 0;

        auto get_cb_getter = [&](Function* target) -> Function* {
            if (!target) return nullptr;
            if (auto it = cb_target_to_getter.find(target); it != cb_target_to_getter.end()) return it->second;
            if (target->undefined || (!target->external_import && target->blocks.empty())
                || target->sret_size != 0 || !target->arg_pieces.empty() || !target->ret_pieces.empty())
                return cb_target_to_getter[target] = nullptr;
            u32 id = cb_seq++;
            Function* entry = arena().make<Function>();
            entry->name = "__ftl_ext_cb." + std::to_string(id);
            entry->ret_ty = target->ret_ty;
            entry->params = target->params;
            entry->attrs = FnAttr::NoInline;
            entry->c_linkage = true;
            Block* eb = entry->new_block();
            Vec<Inst*> args;
            args.reserve(target->params.size());
            for (usize pi = 0; pi < target->params.size(); ++pi)
                args.push_back(append_inst(entry, eb, Op::Arg, target->params[pi], {}, i64(pi)));
            if (bridge_enter_fn && !target->external_import) {
                Inst* ent = entry->new_inst(Op::Call, Ty::None);
                ent->callee = bridge_enter_fn;
                eb->append(ent);
            }
            Inst* call = entry->new_inst(Op::Call, target->ret_ty);
            call->callee = target;
            for (Inst* a : args) call->ops.push_back(a);
            eb->append(call);
            if (target->ret_ty == Ty::None) append_inst(entry, eb, Op::Ret, Ty::None);
            else append_inst(entry, eb, Op::Ret, Ty::None, {call});

            Function* getter = arena().make<Function>();
            getter->name = "__ftl_ext_cb_addr." + std::to_string(id);
            getter->ret_ty = Ty::I64;
            getter->undefined = false;
            all_out_funcs.push_back(entry);
            cb_getter_to_entry[getter] = entry;
            return cb_target_to_getter[target] = getter;
        };

        auto get_cb_conv = [&](StringView sk) -> Function* {
            if (auto it = cb_sig_to_conv.find(sk); it != cb_sig_to_conv.end()) return it->second;
            Function* conv = arena().make<Function>();
            conv->name = "__ftl_ext_cb_conv$" + String(sk);
            conv->ret_ty = Ty::I64;
            conv->params.push_back(Ty::I64);
            conv->attrs = FnAttr::NoInline;
            Block* eb = conv->new_block();
            Inst* id_arg = append_inst(conv, eb, Op::Arg, Ty::I64, {}, 0);
            Block* def_blk = conv->new_block();
            append_inst(conv, def_blk, Op::Ret, Ty::None, {id_arg});

            Vec<Pair<i64, Function*>> arms;
            if (auto it = fp_by_sig.find(sk); it != fp_by_sig.end()) {
                for (auto [gid, tf] : it->second)
                    if (Function* g = get_cb_getter(tf)) arms.push_back({gid, g});
            }
            if (arms.empty()) {
                append_inst(conv, eb, Op::Br, Ty::None);
                link_edge(eb, def_blk);
            } else {
                std::ranges::sort(arms, {}, &Pair<i64, Function*>::first);
                SwitchTable st{0, u32(arms.size()), false, ~0u};
                conv->switches.push_back(st);
                link_edge(eb, def_blk);
                for (usize ai = 0; ai < arms.size(); ++ai) {
                    Block* cb = conv->new_block();
                    Inst* gc = conv->new_inst(Op::Call, Ty::I64);
                    gc->callee = arms[ai].second;
                    cb->append(gc);
                    append_inst(conv, cb, Op::Ret, Ty::None, {gc});
                    link_edge(eb, cb);
                    conv->switch_cases.push_back({u64(arms[ai].first), u64(arms[ai].first), u32(ai + 1)});
                }
                finalize_switch(conv, eb, id_arg, 0);
            }
            all_out_funcs.push_back(conv);
            return cb_sig_to_conv[sk] = conv;
        };

        for (usize idx = 0; idx < body_jobs.size(); ++idx) {
            if (!job_has_ext[idx]) continue;
            Function* f = body_jobs[idx].fn;
            f->inline_id = ~0u;

            UnorderedMap<const Inst*, i64> local_fp;
            for (auto [inst, gid] : job_fp_consts[idx]) local_fp[inst] = gid;

            for (Block* b : f->blocks) {
                for (usize k = 0; k < b->insts.size(); ++k) {
                    Inst* i = b->insts[k];
                    if (i->op != Op::Call || !i->callee || !i->callee->external_import) continue;
                    SmallVec<u16, 4> handled;
                    if (auto epit = ext_fp_params.find(i->callee); epit != ext_fp_params.end()) {
                        for (const auto& [pidx, sk] : epit->second) {
                            if (pidx >= i->ops.size()) continue;
                            handled.push_back(pidx);
                            Inst* arg = i->ops[pidx];
                            if (auto fit = local_fp.find(arg); fit != local_fp.end()) {
                                if (auto git = gid_to_fn.find(fit->second); git != gid_to_fn.end()) {
                                    if (Function* getter = get_cb_getter(git->second)) {
                                        Inst* w = f->new_inst(Op::Call, Ty::I64);
                                        w->callee = getter;
                                        b->insert_at(k++, w);
                                        i->ops[pidx] = w;
                                    }
                                }
                            } else if (arg && !(arg->op == Op::Const && arg->imm == 0)) {
                                Function* conv = get_cb_conv(sk);
                                Inst* w = f->new_inst(Op::Call, Ty::I64);
                                w->callee = conv;
                                w->ops.push_back(arg);
                                b->insert_at(k++, w);
                                i->ops[pidx] = w;
                            }
                        }
                    }
                    // Also wrap constant FuncId arguments passed to variadic external_import C APIs (e.g. curl_easy_setopt).
                    for (usize ai = 0; ai < i->ops.size(); ++ai) {
                        if (contains(handled, u16(ai))) continue;
                        auto fit = local_fp.find(i->ops[ai]);
                        if (fit == local_fp.end()) continue;
                        auto git = gid_to_fn.find(fit->second);
                        if (git == gid_to_fn.end()) continue;
                        if (Function* getter = get_cb_getter(git->second)) {
                            Inst* w = f->new_inst(Op::Call, Ty::I64);
                            w->callee = getter;
                            b->insert_at(k++, w);
                            i->ops[ai] = w;
                        }
                    }
                }
            }
        }
    }

    // Phase 4: Iterative live-ID reachability + synthesize cross-TU merged dispatchers & master init/tls_fini!
    std::ranges::sort(fp_wide_arms, {}, &Pair<i64, Function*>::first);
    UnorderedMap<StringView, Vec<VArm>> voverrides_by_key;
    UnorderedMap<StringView, Vec<u32>> poly_by_base;
    for (u32 mi = 0; mi < u32(merged_poly.size()); ++mi) {
        const MergedPolyClass& mpc = merged_poly[mi];
        if (!mpc.has_objects) continue;
        for (const auto& [vk, va] : mpc.voverrides) voverrides_by_key[vk].push_back(va);
        poly_by_base[mpc.type_key].push_back(mi);
        for (const auto& [bk, _] : mpc.bases) poly_by_base[bk].push_back(mi);
    }

    // Master __ftl_global_init (stably sorted by priority, preserving TU link order within same prio).
    Function* master_init = nullptr;
    if (!all_tu_inits.empty()) {
        std::ranges::stable_sort(all_tu_inits, {}, &Pair<u32, Function*>::first);
        Vec<Function*> init_fns;
        init_fns.reserve(all_tu_inits.size());
        for (auto [p, f] : all_tu_inits) init_fns.push_back(f);
        master_init = arena().make<Function>();
        master_init->name = "__ftl_global_init";
        master_init->ret_ty = Ty::None;
        synth_call_seq(master_init, init_fns);
        all_out_funcs.push_back(master_init);
    }

    // Master __ftl_tls_fini (wired into runtime __ftl_tls_fini if present).
    if (!all_tu_tls_finis.empty()) {
        if (auto* e = fn_sym.find("__ftl_tls_fini"); e) {
            synth_call_seq(e->val.fn, all_tu_tls_finis);
            e->val.fn->inline_id = ~0u;
        }
    }

    // Wire master_init call at entry of main().
    if (!main_fn && !opts.main_optional) {
        fatal("undefined reference to 'main'");
    }
    if (main_fn && master_init && !main_fn->blocks.empty()) {
        Block* eb = main_fn->blocks[0];
        usize at = 0;
        while (at < eb->insts.size() && (eb->insts[at]->op == Op::Arg || eb->insts[at]->op == Op::Alloca)) ++at;
        Inst* call = main_fn->new_inst(Op::Call, Ty::None);
        call->callee = master_init;
        eb->insert_at(at, call);
        main_fn->inline_id = ~0u;
    }

    // Synthesize non-ID-filtered dispatchers (DynTypeid, ExcIsa, ExcFree) upfront.
    UnorderedMap<const Function*, const DispRecord*> disp_by_fn;
    disp_by_fn.reserve(disp_map.size() * 2 + 16);
    for (const auto& [dkey, dr] : disp_map) {
        disp_by_fn.emplace(dr.fn, &dr);
        if (dr.kind == DispKind::DynTypeid) {
            Vec<Pair<i32, i32>> arms;
            for (const MergedPolyClass& mpc : merged_poly) {
                if (mpc.type_info_sym.empty()) continue;
                if (auto* e = glob_sym.find(mpc.type_info_sym); e)
                    arms.push_back({mpc.cid, e->val.out_idx});
            }
            synth_dyn_typeid(dr.fn, arms);
        } else if (dr.kind == DispKind::ExcIsa) {
            UnorderedMap<i32, Vec<Pair<i32, i64>>> matches;
            for (const MergedExcType& a : merged_exc) {
                for (const MergedExcType& b : merged_exc) {
                    if (a.gid == b.gid) continue;
                    if (auto it = a.catchable_bases.find(b.type_key); it != a.catchable_bases.end()) {
                        matches[a.gid].push_back({b.gid, it->second});
                    } else if (a.is_ptr && b.is_void_ptr && (!a.ptr_const || b.ptr_const)) {
                        matches[a.gid].push_back({b.gid, 1});
                    }
                }
            }
            synth_exc_isa(dr.fn, matches);
        } else if (dr.kind == DispKind::ExcFree) {
            Vec<Pair<i32, Pair<Function*, u32>>> entries;
            for (const MergedExcType& a : merged_exc)
                entries.push_back({a.gid, {a.dtor, a.header_size}});
            synth_exc_free(dr.fn, entries, free_fn);
        }
    }

    auto resolve_live_vdef = [&](const DispRecord& dr) -> Function* {
        if (dr.is_pure || dr.default_unit >= n_units || dr.default_local < 0
            || usize(dr.default_local) >= fn_maps[dr.default_unit].size())
            return nullptr;
        Function* df = fn_maps[dr.default_unit][usize(dr.default_local)];
        if (!df || df->undefined || (!df->external_import && df->blocks.empty())) return nullptr;
        return df;
    };

    // Phase 4b: Fixpoint reachability to discover live FuncIds, CallableIds, and ClassIds.
    // Only dispatch arms whose ID is actually materialized in a reachable function or global are emitted.
    Function* fp_raw_fn = nullptr;
    Function* fp_raw_wide_fn = nullptr;
    if (auto* e = fn_sym.find("__ftl_fnptr_raw"); e && e->val.has_body) fp_raw_fn = e->val.fn;
    if (auto* e = fn_sym.find("__ftl_fnptr_raw_wide"); e && e->val.has_body) fp_raw_wide_fn = e->val.fn;
    UnorderedSet<i64> live_fp_ids;
    UnorderedSet<i64> live_call_ids;
    UnorderedSet<i32> live_cids;
    {
        const bool has_cb_getters_p4 = !cb_getter_to_entry.empty();
        Vec<Function*> q4;
        q4.reserve(all_out_funcs.size() / 4 + 64);
        Vec<u8> vg4(out.globals.size(), 0);
        Vec<i32> gq4;
        Vec<const DispRecord*> live_disps;
        UnorderedSet<const DispRecord*> seen_disp;
        for (Function* f : all_out_funcs) f->reachable = false;

        auto enq4 = [&](Function* f) {
            if (!f || f->external_import) return;
            if (has_cb_getters_p4) {
                if (auto cbit = cb_getter_to_entry.find(f); cbit != cb_getter_to_entry.end()) f = cbit->second;
            }
            if (f && !f->reachable) {
                f->reachable = true;
                q4.push_back(f);
            }
        };
        auto enqg4 = [&](i32 gi) {
            if (gi >= 0 && usize(gi) < out.globals.size() && !vg4[usize(gi)]) {
                vg4[usize(gi)] = 1;
                gq4.push_back(gi);
            }
        };

        enq4(main_fn);
        if (!main_fn && master_init) enq4(master_init);
        for (const char* rname : {"__ftl_exit", "__ftl_ssp_init", "__ftl_glibc_bridge_start",
                                  "__ftl_glibc_bridge_init", "__ftl_glibc_bridge_fini",
                                  "__ftl_glibc_bridge_thread_main", "__ftl_thread_main",
                                  "__ftl_sig_dispatch", "__ftl_host_sigmask", "__stack_chk_fail",
                                  "__ftl_tls_fini", "_start"}) {
            if (auto* e = fn_sym.find(rname); e) enq4(e->val.fn);
        }
        if (opts.export_extern_c) {
            for (Function* f : all_out_funcs)
                if (f->external_export && !f->undefined && !f->blocks.empty()) enq4(f);
        }
        if (!main_fn && opts.main_optional) {
            for (Function* f : all_out_funcs)
                if (!f->undefined && !f->blocks.empty() && !f->is_runtime) enq4(f);
        }

        auto expand_disp = [&](const DispRecord& dr) {
            switch (dr.kind) {
                case DispKind::FpPtr: {
                    if (auto it = fp_by_sig.find(dr.disp_key); it != fp_by_sig.end())
                        for (auto [gid, tf] : it->second)
                            if (live_fp_ids.contains(gid)) enq4(tf);
                    if (dr.fp_can_wide) {
                        bool sse_r = dr.fn->ret_ty == Ty::F64 || dr.fn->ret_ty == Ty::F32;
                        enq4(fp_wide_fn[sse_r ? 1 : 0]);
                    }
                    if (fp_raw_fn) enq4(fp_raw_fn);
                    if (fp_raw_wide_fn) enq4(fp_raw_wide_fn);
                    break;
                }
                case DispKind::FpWrap: {
                    if (auto it = callable_inv_by_wk.find(dr.disp_key); it != callable_inv_by_wk.end())
                        for (auto [gcid, tf] : it->second)
                            if (live_call_ids.contains(gcid)) enq4(tf);
                    StringView psk = dr.aux_key.empty() ? dr.disp_key : dr.aux_key;
                    if (auto it = fp_by_sig.find(psk); it != fp_by_sig.end())
                        for (auto [gid, tf] : it->second)
                            if (live_fp_ids.contains(gid)) enq4(tf);
                    break;
                }
                case DispKind::CallableMgr: {
                    for (auto [gcid, mgr] : callable_mgr_arms)
                        if (live_call_ids.contains(gcid)) enq4(mgr);
                    break;
                }
                case DispKind::FpWide: {
                    for (auto [gid, tf] : fp_wide_arms)
                        if (live_fp_ids.contains(gid)) enq4(tf);
                    break;
                }
                case DispKind::Virtual: {
                    if (auto it = voverrides_by_key.find(dr.disp_key); it != voverrides_by_key.end())
                        for (const VArm& arm : it->second)
                            if (live_cids.contains(arm.cid)) enq4(arm.target);
                    if (Function* df = resolve_live_vdef(dr)) enq4(df);
                    else enq4(pure_virt_fn);
                    break;
                }
                case DispKind::DynDel: {
                    if (auto bit = poly_by_base.find(dr.disp_key); bit != poly_by_base.end())
                        for (u32 mi : bit->second) {
                            const MergedPolyClass& mpc = merged_poly[mi];
                            if (mpc.ddel_fn && live_cids.contains(mpc.cid)) enq4(mpc.ddel_fn);
                        }
                    break;
                }
                case DispKind::MemDel: {
                    if (auto bit = poly_by_base.find(dr.disp_key); bit != poly_by_base.end())
                        for (u32 mi : bit->second) {
                            const MergedPolyClass& mpc = merged_poly[mi];
                            if (mpc.mdel_fn && mpc.type_key != dr.disp_key && !mpc.ddel_fn
                                && live_cids.contains(mpc.cid))
                                enq4(mpc.mdel_fn);
                        }
                    break;
                }
                default: break;
            }
        };

        usize prev_fp = 0, prev_call = 0, prev_cid = 0;
        for (;;) {
            while (!q4.empty() || !gq4.empty()) {
                while (!q4.empty()) {
                    Function* f = take_back(q4);
                    if (auto dit = disp_by_fn.find(f); dit != disp_by_fn.end()) {
                        const DispRecord* dr = dit->second;
                        if (dr->kind != DispKind::DynTypeid && dr->kind != DispKind::ExcIsa && dr->kind != DispKind::ExcFree) {
                            if (seen_disp.insert(dr).second) live_disps.push_back(dr);
                            expand_disp(*dr);
                            continue;
                        }
                    }
                    if (f->blocks.empty()) continue;
                    for (Function* t : f->fnptr_table) enq4(t);
                    if (auto jit = fn_to_job.find(f); jit != fn_to_job.end()) {
                        const BodyJob& jb = body_jobs[jit->second];
                        if (auto rit = units[jb.unit].relocs_by_fn.find(jb.local);
                            rit != units[jb.unit].relocs_by_fn.end()) {
                            for (usize ri : rit->second) {
                                const InstIdReloc& ir = units[jb.unit].inst_relocs[ri];
                                if (ir.kind == IdRelocKind::FuncId) {
                                    if (auto it = fp_id_maps[jb.unit].find(ir.local_id);
                                        it != fp_id_maps[jb.unit].end() && it->second)
                                        live_fp_ids.insert(it->second);
                                } else if (ir.kind == IdRelocKind::ClassId) {
                                    if (auto it = cid_maps[jb.unit].find(i32(ir.local_id));
                                        it != cid_maps[jb.unit].end() && it->second)
                                        live_cids.insert(it->second);
                                } else if (ir.kind == IdRelocKind::CallableId) {
                                    if (auto it = call_id_maps[jb.unit].find(ir.local_id);
                                        it != call_id_maps[jb.unit].end() && it->second)
                                        live_call_ids.insert(it->second);
                                }
                            }
                        }
                    }
                    if (f->inline_id < job_edges.size()) {
                        const MatEdges& me = job_edges[f->inline_id];
                        for (u32 k = 0; k < me.n_globs; ++k) enqg4(me.globs[k]);
                        for (u32 k = 0; k < me.n_callees; ++k) enq4(me.callees[k]);
                        continue;
                    }
                    for (const Block* b : f->blocks) {
                        for (const Inst* i : b->insts) {
                            if (i->op == Op::GlobalAddr && i->imm >= 0) enqg4(i32(i->imm));
                            else if (i->op == Op::Call && i->callee) enq4(i->callee);
                        }
                    }
                }
                while (!gq4.empty()) {
                    i32 gi = take_back(gq4);
                    for (const Global::Reloc& r : out.globals[usize(gi)].relocs)
                        if (r.global_index >= 0) enqg4(r.global_index);
                    for (const auto& [kind, val] : glob_live_ids[usize(gi)]) {
                        if (kind == IdRelocKind::FuncId) live_fp_ids.insert(val);
                        else if (kind == IdRelocKind::ClassId) live_cids.insert(i32(val));
                        else if (kind == IdRelocKind::CallableId) live_call_ids.insert(val);
                    }
                }
            }
            if (live_fp_ids.size() == prev_fp && live_call_ids.size() == prev_call && live_cids.size() == prev_cid)
                break;
            prev_fp = live_fp_ids.size();
            prev_call = live_call_ids.size();
            prev_cid = live_cids.size();
            for (const DispRecord* dr : live_disps) expand_disp(*dr);
        }
    }

    // Phase 4c: Synthesize ID-dependent dispatchers using ONLY the live IDs!
    for (const auto& [dkey, dr] : disp_map) {
        switch (dr.kind) {
            case DispKind::FpPtr: {
                Vec<Pair<i64, Function*>> arms;
                if (auto it = fp_by_sig.find(dr.disp_key); it != fp_by_sig.end())
                    for (auto [gid, tf] : it->second)
                        if (live_fp_ids.contains(gid)) arms.push_back({gid, tf});
                std::ranges::sort(arms, {}, &Pair<i64, Function*>::first);
                bool sse_r = dr.fn->ret_ty == Ty::F64 || dr.fn->ret_ty == Ty::F32;
                Function* wide_fb = dr.fp_can_wide ? fp_wide_fn[sse_r ? 1 : 0] : nullptr;
                synth_fp_dispatcher(dr.fn, arms, false, wide_fb, fp_raw_fn, fp_raw_wide_fn);
                break;
            }
            case DispKind::FpWrap: {
                Vec<Pair<i64, Function*>> arms;
                if (auto it = callable_inv_by_wk.find(dr.disp_key); it != callable_inv_by_wk.end())
                    for (auto [gcid, tf] : it->second)
                        if (live_call_ids.contains(gcid)) arms.push_back({gcid, tf});
                StringView psk = dr.aux_key.empty() ? dr.disp_key : dr.aux_key;
                if (auto it = fp_by_sig.find(psk); it != fp_by_sig.end())
                    for (auto [gid, tf] : it->second)
                        if (live_fp_ids.contains(gid)) arms.push_back({gid, tf});
                std::ranges::sort(arms, {}, &Pair<i64, Function*>::first);
                synth_fp_dispatcher(dr.fn, arms, true, nullptr);
                break;
            }
            case DispKind::CallableMgr: {
                Vec<Pair<i64, Function*>> arms;
                for (auto [gcid, mgr] : callable_mgr_arms)
                    if (live_call_ids.contains(gcid)) arms.push_back({gcid, mgr});
                std::ranges::sort(arms, {}, &Pair<i64, Function*>::first);
                synth_callable_mgr(dr.fn, arms);
                break;
            }
            case DispKind::FpWide: {
                Vec<Pair<i64, Function*>> arms;
                for (auto [gid, tf] : fp_wide_arms)
                    if (live_fp_ids.contains(gid)) arms.push_back({gid, tf});
                synth_fp_wide(dr.fn, arms, dr.disp_key == "f");
                break;
            }
            case DispKind::Virtual: {
                Vec<VArm> arms;
                if (auto it = voverrides_by_key.find(dr.disp_key); it != voverrides_by_key.end())
                    for (const VArm& arm : it->second)
                        if (live_cids.contains(arm.cid)) arms.push_back(arm);
                Function* def_fn = resolve_live_vdef(dr);
                synth_virtual_dispatcher(dr.fn, dr.cid_offset, dr.self_param, arms, def_fn, pure_virt_fn);
                break;
            }
            case DispKind::DynCast: {
                StringView from_key = dr.disp_key;
                StringView tgt_key = dr.aux_key;
                Vec<DynCastArm> arms;
                auto bit = poly_by_base.find(from_key);
                if (bit != poly_by_base.end())
                for (u32 mi : bit->second) {
                    const MergedPolyClass& mpc = merged_poly[mi];
                    if (!live_cids.contains(mpc.cid)) continue;
                    u32 of = 0, ot = 0;
                    u32 from_cid_off = mpc.cid_offset;
                    bool has_from = (mpc.type_key == from_key);
                    if (!has_from) {
                        auto it = mpc.bases.find(from_key);
                        if (it == mpc.bases.end() || !it->second.is_public || it->second.is_ambiguous) continue;
                        of = it->second.offset;
                        from_cid_off = it->second.cid_offset;
                    }
                    auto make_rebase = [&](u32 at, u32 io) -> RebaseMeta {
                        RebaseMeta rm;
                        if (mpc.vbase_regions.empty()) return rm;
                        auto region = [&](u32 o) -> const VBaseRegionMeta* {
                            for (const VBaseRegionMeta& vr : mpc.vbase_regions)
                                if (o >= vr.offset && o < vr.offset + vr.extent) return &vr;
                            return nullptr;
                        };
                        const VBaseRegionMeta* ra = region(at);
                        const VBaseRegionMeta* ri = region(io);
                        if (ra == ri) return rm;
                        rm.active = true;
                        rm.from_vbase = ra != nullptr;
                        rm.to_vbase = ri != nullptr;
                        rm.from_cid_off = from_cid_off;
                        rm.from_at = at;
                        rm.to_ptr_off = ri ? ri->ptr_offset : 0;
                        rm.to_off = ri ? (io - ri->offset) : io;
                        return rm;
                    };
                    if (tgt_key.empty()) {
                        RebaseMeta rm = make_rebase(of, 0);
                        if (rm.active || of != 0) arms.push_back({-i64(of), rm, mpc.cid});
                        continue;
                    }
                    bool has_t = (mpc.type_key == tgt_key);
                    if (!has_t) {
                        auto it = mpc.bases.find(tgt_key);
                        if (it == mpc.bases.end() || !it->second.is_public || it->second.is_ambiguous) continue;
                        ot = it->second.offset;
                    }
                    RebaseMeta rm = make_rebase(of, ot);
                    arms.push_back({i64(ot) - i64(of), rm, mpc.cid});
                }
                synth_dyncast_dispatcher(dr.fn, arms, tgt_key.empty() ? 0 : LONG_MIN);
                break;
            }
            case DispKind::DynSize: {
                StringView base_key = dr.disp_key;
                u32 def_sz = dr.cid_offset;
                Vec<Pair<i32, u32>> arms;
                if (auto bit = poly_by_base.find(base_key); bit != poly_by_base.end())
                    for (u32 mi : bit->second) {
                        const MergedPolyClass& mpc = merged_poly[mi];
                        if (live_cids.contains(mpc.cid) && mpc.type_key != base_key && mpc.size != def_sz)
                            arms.push_back({mpc.cid, mpc.size});
                    }
                synth_dynsize_dispatcher(dr.fn, arms, def_sz);
                break;
            }
            case DispKind::DynDel: {
                StringView base_key = dr.disp_key;
                Vec<Pair<i32, Function*>> arms;
                if (auto bit = poly_by_base.find(base_key); bit != poly_by_base.end())
                    for (u32 mi : bit->second) {
                        const MergedPolyClass& mpc = merged_poly[mi];
                        if (mpc.ddel_fn && live_cids.contains(mpc.cid)) arms.push_back({mpc.cid, mpc.ddel_fn});
                    }
                synth_del_dispatcher(dr.fn, arms);
                break;
            }
            case DispKind::MemDel: {
                StringView base_key = dr.disp_key;
                Vec<Pair<i32, Function*>> arms;
                if (auto bit = poly_by_base.find(base_key); bit != poly_by_base.end())
                    for (u32 mi : bit->second) {
                        const MergedPolyClass& mpc = merged_poly[mi];
                        if (mpc.mdel_fn && live_cids.contains(mpc.cid) && mpc.type_key != base_key && !mpc.ddel_fn)
                            arms.push_back({mpc.cid, mpc.mdel_fn});
                    }
                synth_del_dispatcher(dr.fn, arms);
                break;
            }
            default: break;
        }
    }

    // Phase 5: Reachability BFS from main + roots -> populate out.funcs & check undefineds.
    out.main = main_fn;
    out.init_fn = master_init;
    Vec<Function*> queue;
    queue.reserve(all_out_funcs.size() / 2 + 64);
    out.funcs.reserve(all_out_funcs.size() / 2 + 64);
    for (Function* f : all_out_funcs) f->reachable = false;
    auto enqueue = [&](Function* f) {
        if (f && !f->reachable) {
            f->reachable = true;
            queue.push_back(f);
        }
    };
    enqueue(main_fn);
    if (!main_fn && master_init) enqueue(master_init);
    for (const char* rname : {"__ftl_exit", "__ftl_ssp_init", "__ftl_glibc_bridge_start",
                              "__ftl_glibc_bridge_init", "__ftl_glibc_bridge_fini",
                              "__ftl_glibc_bridge_thread_main", "__ftl_thread_main",
                              "__ftl_sig_dispatch", "__ftl_host_sigmask", "__stack_chk_fail",
                              "__ftl_tls_fini", "_start"}) {
        if (auto* e = fn_sym.find(rname); e) enqueue(e->val.fn);
    }
    if (opts.export_extern_c) {
        for (Function* f : all_out_funcs)
            if (f->external_export && !f->undefined && !f->blocks.empty()) enqueue(f);
    }
    if (!main_fn && opts.main_optional) {
        for (Function* f : all_out_funcs)
            if (!f->undefined && !f->blocks.empty() && !f->is_runtime) enqueue(f);
    }

    const bool has_cb_getters = !cb_getter_to_entry.empty();
    Vec<Pair<Function*, Function*>> undef_calls;
    Vec<Pair<i32, Function*>> undef_globals;
    Vec<u8> visited_glob(out.globals.size(), 0);
    Vec<Pair<i32, Function*>> glob_queue;
    auto mark_glob_ref = [&](i32 gi, Function* user) {
        if (gi < 0 || usize(gi) >= out.globals.size()) return;
        if (!undef_global_sym[usize(gi)].empty()) undef_globals.push_back({gi, user});
        if (!visited_glob[usize(gi)]) {
            visited_glob[usize(gi)] = 1;
            glob_queue.push_back({gi, user});
        }
    };
    auto visit_callee = [&](Function* f, Function* cal) {
        if (!cal || cal->external_import) return;
        if (has_cb_getters) {
            if (auto cbit = cb_getter_to_entry.find(cal); cbit != cb_getter_to_entry.end()) {
                if (!cal->reachable) {
                    cal->reachable = true;
                    out.callbacks.push_back({cal, cbit->second});
                }
                enqueue(cbit->second);
                return;
            }
        }
        if (cal->undefined && !cal->blocks.empty()) {
            enqueue(cal);
            return;
        }
        if (cal->undefined || cal->blocks.empty()) {
            cal->undefined = true;
            undef_calls.push_back({cal, f});
        } else {
            enqueue(cal);
        }
    };
    while (!queue.empty()) {
        Function* f = take_back(queue);
        if (f->blocks.empty()) continue;
        out.funcs.push_back(f);
        for (Function* t : f->fnptr_table) enqueue(t);
        if (f->inline_id < job_edges.size()) {
            const MatEdges& me = job_edges[f->inline_id];
            for (u32 k = 0; k < me.n_globs; ++k) mark_glob_ref(me.globs[k], f);
            for (u32 k = 0; k < me.n_strs; ++k)
                if (usize(me.strs[k]) < out.string_used.size()) out.string_used[usize(me.strs[k])] = true;
            for (u32 k = 0; k < me.n_callees; ++k) visit_callee(f, me.callees[k]);
            continue;
        }
        for (const Block* b : f->blocks) {
            for (const Inst* i : b->insts) {
                if (i->op == Op::GlobalAddr && i->imm >= 0 && usize(i->imm) < out.globals.size()) {
                    mark_glob_ref(i32(i->imm), f);
                } else if (i->op == Op::StrAddr && i->imm >= 0 && usize(i->imm) < out.string_used.size())
                    out.string_used[usize(i->imm)] = true;
                else if (i->op == Op::Syscall
                         && (asm_imm_kind(i->imm) == AsmOp::Blob || asm_imm_kind(i->imm) == AsmOp::NakedBlob)) {
                    i64 raw = asm_imm_arg(i->imm) & ~asm_blob_dual;
                    if (raw >= 0 && usize(raw) < out.string_used.size()) out.string_used[usize(raw)] = true;
                }
                if (i->op == Op::Call && i->callee) visit_callee(f, i->callee);
            }
        }
    }
    for (Function* f : all_out_funcs) f->reachable = false, f->inline_id = ~0u;
    while (!glob_queue.empty()) {
        auto [gi, user] = take_back(glob_queue);
        for (const Global::Reloc& r : out.globals[usize(gi)].relocs)
            if (r.global_index >= 0) mark_glob_ref(r.global_index, user);
    }

    if (opts.undef_calls_out) {
        *opts.undef_calls_out = std::move(undef_calls);
    } else if (!undef_calls.empty() && !opts.assembly) {
        UnorderedSet<const Function*> reported;
        for (auto [g, user] : undef_calls) {
            if (!reported.insert(g).second) continue;
            error(SrcLoc{}, "undefined reference to '{}' (called from '{}')", g->name, user ? user->name : String("<root>"));
        }
    }
    if (!undef_globals.empty() && !opts.assembly) {
        UnorderedSet<i32> reported_g;
        for (auto [gi, user] : undef_globals) {
            if (!reported_g.insert(gi).second) continue;
            error(SrcLoc{}, "undefined reference to global '{}' (referenced from '{}')",
                  undef_global_sym[usize(gi)], user ? user->name : String("<root>"));
        }
    }
    if (diag_errors()) diag_finish();
    // Parallel teardown of per-unit parsed tables.
    parallel_for(iota_order(n_units), max<u64>(n_units * 4096, work_ns * n_units), [&](u32 u) {
        units[u] = ParsedUnit{};
        str_maps[u] = {};
        glob_maps[u] = {};
        fn_maps[u] = {};
        fp_id_maps[u] = {};
        call_id_maps[u] = {};
        cid_maps[u] = {};
        exc_id_maps[u] = {};
    });

    return true;
}

} // namespace Ftl::IR
