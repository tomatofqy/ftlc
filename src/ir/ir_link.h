// MIT License, see LICENSE
// Copyright (c) 2026 Rysana, Inc.

#pragma once
#include "ir/ir.h"

namespace Ftl::IR {

enum class LinkKind : u8 {
    Strong = 0,
    Weak = 1,
    Comdat = 2,
    Runtime = 3,
    Internal = 4,
    ExternDecl = 5,
    WeakUndef = 6,
    Dispatcher = 7,
};

enum class DispKind : u8 {
    None = 0,
    FpPtr = 1,
    FpWrap = 2,
    Virtual = 3,
    DynCast = 4,
    DynTypeid = 5,
    ExcIsa = 6,
    ExcFree = 7,
    FpWide = 8,
    DynSize = 9,
    DynDel = 10,
    MemDel = 11,
    CallableMgr = 12,
};

enum class IdRelocKind : u8 {
    FuncId = 0,
    ClassId = 1,
    ExcTypeId = 2,
    CallableId = 3,
};

struct FuncLinkMeta {
    String link_sym;
    String disp_key;
    String aux_key;
    Vec<Pair<u16, String>> fp_params;
    u32 cid_offset = 0;
    i32 default_fn = -1;
    u32 init_prio = 65536;
    LinkKind kind = LinkKind::Internal;
    DispKind disp_kind = DispKind::None;
    u8 self_param = 0;
    bool is_main = false;
    bool is_tu_init = false;
    bool is_tu_tls_fini = false;
    bool is_pure = false;
    bool is_sret = false;
    bool fp_noproto = false;
    bool fp_can_wide = false;
    bool is_weak_undef = false;
    bool is_extern_c = false;
};

struct GlobalLinkMeta {
    String link_sym;
    String section_name;
    LinkKind kind = LinkKind::Internal;
};

struct InstIdReloc {
    i64 local_id = 0;
    u32 func_idx = 0;
    i32 inst_id = -1;
    IdRelocKind kind = IdRelocKind::FuncId;
};

struct GlobalIdReloc {
    i64 local_id = 0;
    u32 global_idx = 0;
    u32 offset = 0;
    u8 width = 8;
    IdRelocKind kind = IdRelocKind::FuncId;
};

struct FpEntryMeta {
    String sig_key;
    i64 local_id = 0;
    u32 func_idx = 0;
    bool is_weak = false;
    bool can_wide = false;
};

struct RebaseMeta {
    u32 from_cid_off = 0;
    u32 from_at = 0;
    u32 to_ptr_off = 0;
    u32 to_off = 0;
    bool active = false;
    bool from_vbase = false;
    bool to_vbase = false;
};

struct VBaseRegionMeta {
    u32 offset = 0;
    u32 extent = 0;
    u32 ptr_offset = 0;
};

struct PolyBaseMeta {
    String base_key;
    u32 offset = 0;
    u32 cid_offset = 0;
    bool is_public = true;
    bool is_ambiguous = false;
};

struct PolyVOverrideMeta {
    String vdisp_key;
    i64 this_delta = 0;
    i64 covar_delta = 0;
    RebaseMeta rebase;
    u32 target_func_idx = 0;
    bool covar_is_ptr = false;
};

struct PolyClassMeta {
    String type_key;
    String type_info_sym;
    Vec<PolyBaseMeta> bases;
    Vec<PolyVOverrideMeta> voverrides;
    Vec<VBaseRegionMeta> vbase_regions;
    i32 local_cid = 0;
    u32 size = 0;
    u32 align = 0;
    u32 cid_offset = 0;
    i32 ddel_func_idx = -1;
    i32 mdel_func_idx = -1;
    bool has_objects = false;
};

struct ExcBaseMeta {
    String base_key;
    i64 code = 1; // 1 = offset 0, off + 1 = non-zero offset, <0 = vbase code
};

struct ExcTypeMeta {
    String type_key;
    Vec<ExcBaseMeta> catchable_bases;
    i32 local_id = 0;
    u32 header_size = 16;
    i32 dtor_func_idx = -1;
    bool is_ptr = false;
    bool is_void_ptr = false;
    bool ptr_const = false;
};

struct WeakAddrMeta {
    u32 global_idx = 0;
    u32 func_idx = 0;
};

struct WeakInitMeta {
    u32 global_idx = 0;
    u32 offset = 0;
    u32 func_idx = 0;
};

struct CallableEntryMeta {
    i64 local_neg_id = 0;
    i32 mgr_func_idx = -1;
    bool is_inline = false;
};

struct CallableInvokeMeta {
    String wrap_key;
    i64 local_neg_id = 0;
    u32 invoke_func_idx = 0;
};

struct UnitMeta {
    Vec<FuncLinkMeta> funcs;     // 1-to-1 with serialized Function list (defined + extern decls)
    Vec<GlobalLinkMeta> globals; // 1-to-1 with Module::globals
    Vec<InstIdReloc> inst_relocs;
    Vec<GlobalIdReloc> global_id_relocs;
    Vec<FpEntryMeta> fp_entries;
    Vec<PolyClassMeta> poly_classes;
    Vec<ExcTypeMeta> exc_types;
    Vec<CallableEntryMeta> callables;
    Vec<CallableInvokeMeta> callable_invokes;
    Vec<WeakAddrMeta> weak_addrs;
    Vec<WeakInitMeta> weak_inits;
    Vec<Pair<u32, u32>> tu_inits; // (prio, local func_idx)
    i32 tu_tls_fini = -1;
    i32 exc_flag_global = -1;
    i32 first_fn_id = 16;
    bool cxx = false;
    bool has_coroutines = false;
    bool gnu_vectors = false;
    String fallback_reason;
};

struct LinkIrOptions {
    bool main_optional = false;
    bool reactor = false;
    bool assembly = false;
    bool export_extern_c = false;
    bool allow_unresolved_extern_c = false;
    bool bridge_override = false;
    bool allow_multiple_definition = false;
    const Vec<String>* unit_names = nullptr;
    const UnorderedMap<String, Pair<bool, u64>>* native_syms = nullptr; // name -> (is_func, size)
    String* fallback_out = nullptr;
    Vec<Pair<Function*, Function*>>* undef_calls_out = nullptr;
};

// Serialize a single lowered TU (mod + meta) into an FTLC-IR1 binary payload.
// All functions referenced by instructions or metadata must be in `all_funcs`
// (indexed 0..all_funcs.size()-1, aligned with meta.funcs).
// When defs_out and undefs_out are non-null (and meta.fallback_reason is empty),
// populates exact linker defs/undefs matching link_ir_units() symbol keys.
String serialize_ir_unit(const Module& mod, const Vec<Function*>& all_funcs, const UnitMeta& meta,
                         String* defs_out = nullptr, String* undefs_out = nullptr);

// Quickly inspect whether an FTLC-IR1 payload is valid and has no fallback_reason.
bool ir_unit_usable(StringView blob, String* why = nullptr);

// Link multiple FTLC-IR1 payloads in parallel across jobs() threads into one
// unified whole-program IR::Module ready for IR::optimize() and codegen.
// Returns true on success; on fallback (if fallback_out != nullptr) returns false
// and populates *fallback_out.
bool link_ir_units(const Vec<StringView>& blobs, const LinkIrOptions& opts, Module& out);

} // namespace Ftl::IR
