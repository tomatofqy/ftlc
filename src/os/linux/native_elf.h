// MIT License, see LICENSE
// Copyright (c) 2026 Rysana, Inc.

#pragma once
#include "support/common.h"

namespace Ftl::NativeElf {

struct NativeSym {
    String name;
    u64 size = 0;
    bool is_func = false;
    bool is_weak = false;
    String soname;
};

struct NativeSharedLib {
    String path;
    String soname;
    UnorderedMap<String, NativeSym> syms;
};

enum class NativeInputKind : u8 {
    SharedLib,
    Object,
    Archive,
    WholeArchiveStart,
    WholeArchiveEnd,
    AsNeededStart,
    AsNeededEnd,
    LibFlag,
    LibDirFlag,
    WlFlag,
};

struct NativeInput {
    NativeInputKind kind;
    String value;
    String soname;
};

struct NativeLinkPlan {
    Vec<NativeInput> inputs;
    Vec<NativeSharedLib> shared_libs;
    UnorderedMap<String, NativeSym> sym_map;
    Vec<String> rpaths;
    Vec<String> extra_libs;
    String dynamic_linker;
    String soname;
    String fuse_ld;
    bool disable_new_dtags = false;
    bool emit_elf_object = false;
    bool build_shared = false;
    bool has_native_objs = false;
    bool has_native_shared = false;
    bool export_dynamic = false;

    [[nodiscard]] bool use_et_rel() const { return emit_elf_object || build_shared || has_native_objs; }
    [[nodiscard]] bool needs_glibc_bridge() const { return has_native_shared || use_et_rel(); }
    [[nodiscard]] bool active() const { return has_native_shared || use_et_rel(); }
};

inline bool is_elf64_x64(StringView d) {
    return d.size() >= 64
        && d[0] == '\x7f' && d[1] == 'E' && d[2] == 'L' && d[3] == 'F'
        && u8(d[4]) == 2 && u8(d[5]) == 1
        && get_le<u16>(d, 18) == 62;
}

inline u16 elf64_type(StringView d) {
    return d.size() >= 20 ? get_le<u16>(d, 16) : 0;
}

inline StringView base_name(StringView p) {
    usize sl = p.rfind('/');
    return sl == StringView::npos ? p : p.substr(sl + 1);
}

inline String dir_name(StringView p) {
    usize sl = p.rfind('/');
    return sl == StringView::npos ? String(".") : sl == 0 ? String("/") : String(p.substr(0, sl));
}

inline void merge_sym(UnorderedMap<String, NativeSym>& dst, const NativeSym& s) {
    auto [it, fresh] = dst.try_emplace(s.name, s);
    if (!fresh && it->second.is_weak && !s.is_weak) it->second = s;
    else if (!fresh && it->second.size == 0 && s.size > 0) it->second.size = s.size;
}

inline StringView cstr_at(StringView tab, usize off) {
    if (off >= tab.size()) return {};
    usize end = tab.find('\0', off);
    return end == StringView::npos ? tab.substr(off) : tab.substr(off, end - off);
}

inline bool parse_elf_shared(StringView d, const String& path, NativeSharedLib& out, bool default_basename = false) {
    if (!is_elf64_x64(d) || elf64_type(d) != 3 /* ET_DYN */) return false;
    u64 shoff = get_le<u64>(d, 40);
    u16 shentsize = get_le<u16>(d, 58), shnum = get_le<u16>(d, 60);
    if (shentsize < 64 || shoff > d.size() || u64{shnum} * shentsize > d.size() - shoff) return false;
    auto sh_off = [&](u32 k) -> usize { return usize(shoff + u64{k} * shentsize); };
    auto sh_slice = [&](u32 k) -> StringView {
        if (k >= shnum) return {};
        usize at = sh_off(k);
        u64 off = get_le<u64>(d, at + 24), sz = get_le<u64>(d, at + 32);
        if (off > d.size() || sz > d.size() - off) return {};
        return d.substr(usize(off), usize(sz));
    };

    out.path = path;
    out.soname = default_basename ? String(base_name(path)) : path;

    for (u32 k = 1; k < shnum; ++k) {
        u32 type = get_le<u32>(d, sh_off(k) + 4);
        if (type == 6 /* SHT_DYNAMIC */) {
            u32 link = get_le<u32>(d, sh_off(k) + 40);
            StringView dyn = sh_slice(k), str = sh_slice(link);
            for (usize p = 0; p + 16 <= dyn.size(); p += 16) {
                i64 tag = i64(get_le<u64>(dyn, p));
                u64 val = get_le<u64>(dyn, p + 8);
                if (tag == 0) break;
                if (tag == 14 /* DT_SONAME */) {
                    StringView sn = cstr_at(str, usize(val));
                    if (!sn.empty()) out.soname = String(sn);
                }
            }
        }
    }

    for (u32 k = 1; k < shnum; ++k) {
        u32 type = get_le<u32>(d, sh_off(k) + 4);
        if (type != 11 /* SHT_DYNSYM */) continue;
        u32 link = get_le<u32>(d, sh_off(k) + 40);
        u64 entsize = get_le<u64>(d, sh_off(k) + 56);
        if (entsize < 24) entsize = 24;
        StringView symtab = sh_slice(k), strtab = sh_slice(link);
        for (usize p = 0; p + entsize <= symtab.size(); p += usize(entsize)) {
            u32 st_name = get_le<u32>(symtab, p);
            u8 st_info = u8(symtab[p + 4]);
            u8 st_other = u8(symtab[p + 5]);
            u16 st_shndx = get_le<u16>(symtab, p + 6);
            u64 st_size = get_le<u64>(symtab, p + 16);
            u8 bind = st_info >> 4, stype = st_info & 0xf, vis = st_other & 3;
            if (st_shndx == 0 || (bind != 1 && bind != 2) || vis == 1 || vis == 2) continue;
            StringView nm = cstr_at(strtab, st_name);
            if (nm.empty()) continue;
            if (usize at = nm.find("@@"); at != StringView::npos) nm = nm.substr(0, at);
            if (nm.empty()) continue;
            bool is_func = stype == 2 /* STT_FUNC */ || stype == 10 /* STT_GNU_IFUNC */;
            NativeSym s{String(nm), st_size, is_func, bind == 2, out.soname};
            merge_sym(out.syms, s);
        }
    }
    return true;
}

inline bool parse_elf_relocatable_syms(StringView d, UnorderedMap<String, NativeSym>& out) {
    if (!is_elf64_x64(d) || elf64_type(d) != 1 /* ET_REL */) return false;
    u64 shoff = get_le<u64>(d, 40);
    u16 shentsize = get_le<u16>(d, 58), shnum = get_le<u16>(d, 60);
    if (shentsize < 64 || shoff > d.size() || u64{shnum} * shentsize > d.size() - shoff) return false;
    auto sh_off = [&](u32 k) -> usize { return usize(shoff + u64{k} * shentsize); };
    auto sh_slice = [&](u32 k) -> StringView {
        if (k >= shnum) return {};
        usize at = sh_off(k);
        u64 off = get_le<u64>(d, at + 24), sz = get_le<u64>(d, at + 32);
        if (off > d.size() || sz > d.size() - off) return {};
        return d.substr(usize(off), usize(sz));
    };

    for (u32 k = 1; k < shnum; ++k) {
        u32 type = get_le<u32>(d, sh_off(k) + 4);
        if (type != 2 /* SHT_SYMTAB */) continue;
        u32 link = get_le<u32>(d, sh_off(k) + 40);
        u64 entsize = get_le<u64>(d, sh_off(k) + 56);
        if (entsize < 24) entsize = 24;
        StringView symtab = sh_slice(k), strtab = sh_slice(link);
        for (usize p = 0; p + entsize <= symtab.size(); p += usize(entsize)) {
            u32 st_name = get_le<u32>(symtab, p);
            u8 st_info = u8(symtab[p + 4]);
            u8 st_other = u8(symtab[p + 5]);
            u16 st_shndx = get_le<u16>(symtab, p + 6);
            u64 st_size = get_le<u64>(symtab, p + 16);
            u8 bind = st_info >> 4, stype = st_info & 0xf, vis = st_other & 3;
            if (st_shndx == 0 || (bind != 1 && bind != 2) || vis == 1 || vis == 2) continue;
            StringView nm = cstr_at(strtab, st_name);
            if (nm.empty()) continue;
            if (usize at = nm.find("@@"); at != StringView::npos) nm = nm.substr(0, at);
            if (nm.empty()) continue;
            bool is_func = stype == 2 /* STT_FUNC */ || stype == 10 /* STT_GNU_IFUNC */;
            NativeSym s{String(nm), st_size, is_func, bind == 2, {}};
            merge_sym(out, s);
        }
    }
    return true;
}

inline bool parse_native_archive_syms(StringView d, const String& path, UnorderedMap<String, NativeSym>& out,
                                      const std::function<String(const char*)>& reader) {
    bool thin = d.starts_with("!<thin>\n");
    if (!thin && !d.starts_with("!<arch>\n")) return false;
    bool any = false;
    StringView long_names;
    String base_dir = dir_name(path) + "/";
    for (usize at = 8; at + 60 <= d.size();) {
        StringView name = d.substr(at, 16);
        usize size = std::strtoull(String(d.substr(at + 48, 10)).c_str(), nullptr, 10);
        StringView body = d.substr(at + 60, min(size, d.size() - at - 60));
        bool table = name.starts_with("/ ") || name.starts_with("// ") || name.starts_with("/SYM64/");
        if (name.starts_with("// ")) long_names = body;
        usize off = name[0] == '/' && !table ? std::strtoull(String(name.substr(1)).c_str(), nullptr, 10) : ~usize{0};
        StringView m = off < long_names.size() ? long_names.substr(off) : name;
        String member(m.substr(0, m.find(off < long_names.size() ? "/\n" : "/")));
        if (member.starts_with("__.SYMDEF")) table = true;
        if (thin && !table) {
            String file = member.starts_with('/') ? member : base_dir + member;
            String mem = reader(file.c_str());
            any |= parse_elf_relocatable_syms(mem, out);
            at += 60;
            continue;
        }
        if (!table) any |= parse_elf_relocatable_syms(body, out);
        if (size >= d.size() - at - 60) break;
        at += 60 + size + (size & 1);
    }
    return any;
}

// Parse a GNU ld linker script (e.g. "GROUP ( /lib/.../libfoo.so.1 ... )") into referenced file paths.
inline bool parse_ld_script(StringView d, const String& path, Vec<String>& out_paths) {
    if (d.size() > 65536 || d.starts_with("\x7f""ELF") || d.starts_with("!<")) return false;
    if (d.find("GROUP") == StringView::npos && d.find("INPUT") == StringView::npos) return false;
    String base_dir = dir_name(path);
    // Strip C-style comments /* ... */ and tokenize.
    String clean;
    clean.reserve(d.size());
    for (usize i = 0; i < d.size();) {
        if (i + 1 < d.size() && d[i] == '/' && d[i + 1] == '*') {
            usize end = d.find("*/", i + 2);
            i = end == StringView::npos ? d.size() : end + 2;
            clean += ' ';
        } else {
            clean += d[i++];
        }
    }
    auto is_sep = [](char c) {
        return std::isspace(u8(c)) || c == '(' || c == ')' || c == ',' || c == ';';
    };
    Vec<String> toks;
    for (usize i = 0; i < clean.size();) {
        if (std::isspace(u8(clean[i])) || clean[i] == ',' || clean[i] == ';') { ++i; continue; }
        if (clean[i] == '(' || clean[i] == ')') { toks.push_back(String(1, clean[i++])); continue; }
        if (clean[i] == '"') {
            usize j = clean.find('"', i + 1);
            if (j == String::npos) j = clean.size();
            toks.push_back(clean.substr(i + 1, j - i - 1));
            i = min(j + 1, clean.size());
            continue;
        }
        usize j = i;
        while (j < clean.size() && !is_sep(clean[j])) ++j;
        toks.push_back(clean.substr(i, j - i));
        i = j;
    }
    for (usize i = 0; i < toks.size(); ++i) {
        if ((toks[i] == "GROUP" || toks[i] == "INPUT") && i + 1 < toks.size() && toks[i + 1] == "(") {
            int depth = 1;
            for (i += 2; i < toks.size() && depth > 0; ++i) {
                if (toks[i] == "(") { ++depth; continue; }
                if (toks[i] == ")") { --depth; continue; }
                if (toks[i] == "AS_NEEDED") continue;
                String p = toks[i];
                if (!p.empty() && p[0] != '/' && !p.starts_with("-l"))
                    p = base_dir + "/" + p;
                out_paths.push_back(std::move(p));
            }
            --i;
        }
    }
    return !out_paths.empty();
}

} // namespace Ftl::NativeElf
