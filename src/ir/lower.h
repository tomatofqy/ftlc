// MIT License, see LICENSE
// Copyright (c) 2026 Rysana, Inc.

#pragma once
#include "front/ast.h"
#include "ir/ir.h"
#include "ir/ir_link.h"

namespace Ftl::IR {

inline void (*undefined_vars_hook)() = nullptr;
struct UndefinedUse {
    Func* fn;
    Func* user;
    Function* irf;
};

struct LowerOptions {
    bool lifetime_marks = false;
    bool strict_aliasing = false;
    bool debug = false;
    bool debug_vars = false;
    bool call_scan = false;
    bool nonnull = false;
    bool link = false;
    bool unit_mode = false;
    bool export_extern_c = false;
    bool allow_unresolved_extern_c = false;
    const Vec<String>* units = nullptr;
    const UnorderedMap<String, Pair<bool, u64>>* native_syms = nullptr; // name -> (is_func, size)
    UnorderedSet<const Func*>* reached = nullptr;
    Vec<UndefinedUse>* undefined = nullptr;
    UnitMeta* unit_meta = nullptr;
    Vec<Function*>* unit_all_funcs = nullptr;
};

[[noreturn]] void report_undefined(Program& prog, const Vec<UndefinedUse>& undefined, const Vec<String>* units);

[[nodiscard]] int sysv_words(Type* t, char* w);

[[nodiscard]] Module lower(Program& prog, const LowerOptions& opts);

}
