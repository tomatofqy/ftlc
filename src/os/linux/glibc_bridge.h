// MIT License, see LICENSE
// Copyright (c) 2026 Rysana, Inc.

struct GlibcBridge {
    static constexpr bool a64 = arch_info.arch == Arch::A64;
    static constexpr StringView default_loader = a64 ? "/lib/ld-linux-aarch64.so.1" : "/lib64/ld-linux-x86-64.so.2";
    static constexpr u64 abs64_reloc = a64 ? 257 : 1;
    static constexpr u64 glob_dat_reloc = a64 ? 1025 : 6;
    static constexpr u64 copy_reloc = a64 ? 1024 : 5;

    String loader_str;
    String dynstr;
    Vec<u32> needed_offs;
    u32 rpath_off = 0;
    bool disable_new_dtags = false;
    u32 dlsym_name_off = 0;
    Vec<u32> imp_func_name_offs;
    Vec<Pair<usize, u32>> imp_glob_info; // (global_index, dynstr_off)
    u32 n_syms = 0;
    u32 hash_nbuckets = 1;

    u64 addr = 0;
    usize strtab = 0, symtab = 0, hashtab = 0, rela = 0, dynamic = 0, got = 0;
    usize n_rela = 0, n_dyn = 0;

    static u32 elf_hash(StringView s) {
        u32 h = 0;
        for (char c : s) {
            h = (h << 4) + u8(c);
            u32 g = h & 0xf0000000u;
            if (g) h ^= g >> 24;
            h &= ~g;
        }
        return h;
    }

    u32 add_str(StringView s) {
        u32 off = u32(dynstr.size());
        dynstr.append(s.data(), s.size());
        dynstr.push_back('\0');
        return off;
    }

    void reserve(Vec<u8>& data, u64 data_addr, const IR::Module& m,
                 const Vec<IR::Function*>& imp_funcs, const Vec<usize>& imp_globs) {
        loader_str = m.native_dyn.dynamic_linker.empty() ? String(default_loader) : m.native_dyn.dynamic_linker;
        disable_new_dtags = m.native_dyn.disable_new_dtags;
        dynstr.clear();
        dynstr.push_back('\0');
        needed_offs.clear();
        UnorderedSet<String> seen_libs;
        auto add_lib = [&](StringView lib) {
            if (!lib.empty() && seen_libs.insert(String(lib)).second)
                needed_offs.push_back(add_str(lib));
        };
        add_lib("libc.so.6");
        add_lib("libdl.so.2");
        add_lib("libpthread.so.0");
        for (const String& lib : m.native_dyn.needed_libs) add_lib(lib);

        rpath_off = 0;
        if (!m.native_dyn.rpaths.empty()) {
            String joined;
            for (usize i = 0; i < m.native_dyn.rpaths.size(); ++i) {
                if (i) joined += ':';
                joined += m.native_dyn.rpaths[i];
            }
            if (!joined.empty()) rpath_off = add_str(joined);
        }

        dlsym_name_off = add_str("dlsym");
        imp_func_name_offs.clear();
        imp_func_name_offs.reserve(imp_funcs.size());
        for (const IR::Function* f : imp_funcs) imp_func_name_offs.push_back(add_str(f->name));

        imp_glob_info.clear();
        imp_glob_info.reserve(imp_globs.size());
        for (usize gi : imp_globs) imp_glob_info.push_back({gi, add_str(m.globals[gi].name)});

        // Sym 0 = STN_UNDEF, Sym 1 = dlsym, Sym 2.. = imp_funcs, then imp_globs
        n_syms = u32(2 + imp_funcs.size() + imp_globs.size());
        hash_nbuckets = max<u32>(1, u32(imp_globs.size()));
        n_rela = 1 + imp_funcs.size() + imp_globs.size();
        // DT_NEEDEDs + optional DT_RUNPATH/DT_RPATH + DT_HASH + DT_STRTAB + DT_SYMTAB + DT_RELA + DT_RELASZ + DT_RELAENT + DT_STRSZ + DT_SYMENT + DT_BIND_NOW + DT_DEBUG + DT_NULL
        n_dyn = needed_offs.size() + (rpath_off ? 1 : 0) + 11;

        while ((data_addr + data.size()) % 16) data.push_back(0);
        addr = data_addr + data.size();
        strtab = loader_str.size() + 1;
        symtab = (strtab + dynstr.size() + 7) & ~usize{7};
        hashtab = symtab + usize(n_syms) * 24;
        usize hash_bytes = (2 + usize(hash_nbuckets) + usize(n_syms)) * 4;
        rela = (hashtab + hash_bytes + 7) & ~usize{7};
        dynamic = rela + n_rela * 24;
        got = (dynamic + n_dyn * 16 + 7) & ~usize{7};
        usize total = got + imp_funcs.size() * 8;
        data.resize(data.size() + total, 0);
    }

    [[nodiscard]] u64 got_slot_addr(usize k) const { return addr + got + k * 8; }

    void fill(
        Vec<u8>& data, u64 data_addr, const IR::Module& m, const Vec<u64>& glob_addr, const Vec<u8>& glob_live,
        const Vec<IR::Function*>& imp_funcs
    ) const {
        enum : u64 {
            Needed = 1, Hash = 4, Strtab = 5, Symtab = 6, Rela = 7, RelaSz = 8, RelaEnt = 9, StrSz = 10, SymEnt = 11,
            Rpath = 15, Debug = 21, BindNow = 24, Runpath = 29
        };
        u8* base = data.data() + (addr - data_addr);
        auto put = [&](usize at, auto... v) { ((std::memcpy(base + at, &v, sizeof v), at += sizeof v), ...); };

        std::memcpy(base, loader_str.data(), loader_str.size());
        base[loader_str.size()] = 0;
        std::memcpy(base + strtab, dynstr.data(), dynstr.size());

        // Sym 1: dlsym
        put(symtab + 24, dlsym_name_off, u8{0x12}, u8{0}, u16{0}, u64{0}, u64{0});

        // Sym 2..2+F-1: imported functions
        for (usize k = 0; k < imp_funcs.size(); ++k) {
            u32 sidx = u32(2 + k);
            put(symtab + usize(sidx) * 24, imp_func_name_offs[k], u8{0x12}, u8{0}, u16{0}, u64{0}, u64{0});
        }

        // Hash table + Sym 2+F..: imported globals (R_X86_64_COPY definitions in .bss)
        Vec<u32> buckets(hash_nbuckets, 0), chains(n_syms, 0);
        for (usize j = 0; j < imp_glob_info.size(); ++j) {
            usize gi = imp_glob_info[j].first;
            u32 noff = imp_glob_info[j].second;
            u32 sidx = u32(2 + imp_funcs.size() + j);
            u64 gaddr = glob_addr[gi];
            u64 gsize = m.globals[gi].size;
            put(symtab + usize(sidx) * 24, noff, u8{0x11}, u8{0}, u16{1}, gaddr, gsize);
            u32 b = elf_hash(m.globals[gi].name) % hash_nbuckets;
            chains[sidx] = buckets[b];
            buckets[b] = sidx;
        }
        usize hpos = hashtab;
        put(hpos, hash_nbuckets, n_syms);
        hpos += 8;
        for (u32 b : buckets) put(hpos, b), hpos += 4;
        for (u32 c : chains) put(hpos, c), hpos += 4;

        // Relocations (.rela.dyn)
        usize rpos = rela, rcount = 0;
        u64 dlsym_slot = 0;
        for (usize i = 0; i < m.globals.size(); ++i)
            if (glob_live[i] && m.globals[i].name == "__ftl_glibc_bridge_dlsym") { dlsym_slot = glob_addr[i]; break; }
        if (dlsym_slot) {
            put(rpos, dlsym_slot, u64{1} << 32 | abs64_reloc, u64{0});
            rpos += 24, ++rcount;
        }
        for (usize k = 0; k < imp_funcs.size(); ++k) {
            u64 sidx = 2 + k;
            put(rpos, got_slot_addr(k), (sidx << 32) | glob_dat_reloc, u64{0});
            rpos += 24, ++rcount;
        }
        for (usize j = 0; j < imp_glob_info.size(); ++j) {
            usize gi = imp_glob_info[j].first;
            u64 sidx = 2 + imp_funcs.size() + j;
            put(rpos, glob_addr[gi], (sidx << 32) | copy_reloc, u64{0});
            rpos += 24, ++rcount;
        }

        // Dynamic table (.dynamic)
        usize dpos = dynamic;
        auto put_dyn = [&](u64 tag, u64 val) { put(dpos, tag, val), dpos += 16; };
        for (u32 loff : needed_offs) put_dyn(Needed, u64{loff});
        if (rpath_off) put_dyn(disable_new_dtags ? Rpath : Runpath, u64{rpath_off});
        put_dyn(Hash, addr + hashtab);
        put_dyn(Strtab, addr + strtab);
        put_dyn(Symtab, addr + symtab);
        put_dyn(Rela, addr + rela);
        put_dyn(RelaSz, u64{rcount * 24});
        put_dyn(RelaEnt, u64{24});
        put_dyn(StrSz, u64{dynstr.size()});
        put_dyn(SymEnt, u64{24});
        put_dyn(BindNow, u64{0});
        put_dyn(Debug, u64{0});
        put_dyn(0, u64{0});
    }

    static u64 thread_pointer(u64 tls_start, u64 tls_align, u64 tcb_addr) {
        return a64 ? tls_start - ((16 + tls_align - 1) & ~(tls_align - 1)) : tcb_addr;
    }

    template <class Segment>
    void segments(Segment&& segment, u64 file_delta, u64 tls_start, u64 tls_size, u64 tls_align) const {
        constexpr u32 pt_dynamic = 2, pt_interp = 3, pt_tls = 7, pf_w = 2, pf_r = 4;
        segment(pt_interp, pf_r, addr + file_delta, addr, loader_str.size() + 1, loader_str.size() + 1, 1);
        segment(pt_dynamic, pf_r | pf_w, addr + dynamic + file_delta, addr + dynamic, n_dyn * 16, n_dyn * 16, 8);
        segment(pt_tls, pf_r, tls_start + file_delta, tls_start, tls_size, tls_size, tls_align);
    }
};
