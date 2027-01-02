// MIT License, see LICENSE
// Copyright (c) 2026 Rysana, Inc.

#pragma once
#include <atomic>

#include "ir/passes.h"
#include "support/hash.h"

namespace Ftl::Backend {

struct CodegenOptions {
    const char* input = nullptr;
    u64 isa = 0;
    IR::Function* stack_chk_fail = nullptr;
    int stack_protector = 0;
    bool optimize = false;
    bool pie = false;
    bool debug = false;
    bool frame_pointer = false;
    bool cxx = true;
    bool symbols = false;
    bool elf_object = false;
    bool shared_lib = false;
};

struct ExecutableState;

struct FuncCodeCache {
    struct PackMap {
        struct Slot {
            u64 lo = 0, hi = 0;
            const char* data = nullptr;
            u32 size = 0;
            u32 used = 0;
        };
        Vec<Slot> tab;
        usize count = 0;
        [[nodiscard]] bool empty() const { return count == 0; }
        void clear() { tab.clear(), count = 0; }
        void reserve(usize n) {
            usize cap = 64;
            while (cap < n * 2) cap <<= 1;
            if (cap > tab.size()) rehash(cap);
        }
        void rehash(usize cap) {
            Vec<Slot> next(cap);
            usize mask = cap - 1;
            for (const Slot& s : tab) {
                if (!s.used) continue;
                usize i = usize(s.lo) & mask;
                while (next[i].used) i = (i + 1) & mask;
                next[i] = s;
            }
            tab.swap(next);
        }
        void insert(Hash128 k, StringView val) {
            if ((count + 1) * 10 >= tab.size() * 7) rehash(tab.empty() ? 64 : tab.size() * 2);
            usize mask = tab.size() - 1;
            usize i = usize(k.lo) & mask;
            while (tab[i].used) {
                if (tab[i].lo == k.lo && tab[i].hi == k.hi) return;
                i = (i + 1) & mask;
            }
            tab[i] = {k.lo, k.hi, val.data(), u32(val.size()), 1};
            ++count;
        }
        bool find(Hash128 k, StringView& out) const {
            if (tab.empty()) return false;
            usize mask = tab.size() - 1;
            usize i = usize(k.lo) & mask;
            while (tab[i].used) {
                if (tab[i].lo == k.lo && tab[i].hi == k.hi) {
                    out = StringView(tab[i].data, tab[i].size);
                    return true;
                }
                i = (i + 1) & mask;
            }
            return false;
        }
    };
    String salt;
    PackMap old;
    struct Code {
        Hash128 key{};
        String code;
        StringView reused;
    };
    Vec<Code> fresh;
    bool verify = false;
    Atomic<usize> hits{0}, misses{0};
};
extern FuncCodeCache* func_code_cache;

struct FuncMemo {
    String record, disk;
    bool image = false, verify = false;
    Atomic<usize> hits{0};
    void init();
};
extern FuncMemo* func_memo;

class Executable final : public IR::FunctionSink {
   public:
    explicit Executable(const CodegenOptions& opts);
    ~Executable() override;
    Executable(const Executable&) = delete;
    Executable& operator=(const Executable&) = delete;
    void begin(IR::Module& m) override;
    void take(IR::Function& f) override;
    bool memo(IR::Function& f, int level) override;
#if defined(FTL_ARCH_X64)
    bool take_copy(IR::Function& dup, const IR::Function& rep) override;
    bool same_code(const IR::Function& a, const IR::Function& b) override;
#endif
    void write(const char* path);
    struct CodeFacts {
        u32 bytes, frame, spills;
    };
    [[nodiscard]] static CodeFacts code_facts(const IR::Function& f);

   private:
    CodegenOptions opts_;
    IR::Module* m_ = nullptr;
    std::atomic<bool> ran_ = false;
    ExecutableState* s_;
};

using RegMask = u64;

struct RegisterFile {
    enum Class : u8 { Int, Float, Wide, NumClasses };
    Array<Vec<i8>, NumClasses> order;
    Vec<i8> all;
    RegMask all_mask = 0;
    RegMask caller_saved = 0;
    RegMask vector = 0;

    Array<RegMask, NumClasses> masks{};

    [[nodiscard]] RegMask mask(Class c) const { return masks[c]; }
    [[nodiscard]] bool preserved(i32 r) const { return !(caller_saved >> r & 1); }
};

struct CallConv {
    Array<i8, 8> int_args;
    Array<i8, 8> float_args;
    u8 n_int_args, n_float_args;
    u16 red_zone;
};

enum class RelocKind : u8 {
    CallRel32,   CallRel32Off,  Abs32,       Rel32,        Abs32Code,      FuncAbs32,
    TableAbs32,  TpOff32,       GotTpOff32,  GotPcRel32,   A64Call26,      A64MovAbs32,
    A64MovTpOff32, A64AdrPage21, A64Lo12,    FuncTable64,  TableRel32,     ImageMark,
    ImageOff32,  A64TpSub12,
};
enum class ImageMark : u8 { Base, Relr, RelrEnd, Rela, RelaEnd, Relro, RelroEnd };
struct Reloc {
    u32 at;
    RelocKind kind;
    bool is_string = false;
    i32 index = -1;
    i64 addend = 0;
    IR::Function* func = nullptr;
};

struct CfiRow {
    u32 at;
    i32 cfa_off;
    u8 cfa_reg;
    u8 saved;
};
struct FuncDebug {
    IR::Function* func = nullptr;
    u32 start = 0, entry = 0, end = 0;
    bool has_cfi = false;
    bool outermost = false;
    Vec<Pair<u32, u32>> lines;
    Vec<CfiRow> cfi;
    Vec<Pair<u8, i16>> saves;
    Vec<i32> var_off;
};
constexpr i32 no_var_off = INT32_MIN;

#if defined(FTL_OS_WINDOWS)
struct ImportLibrary {
    String dll;
    i32 table;
    Vec<String> names;
};
#endif
inline bool windows_gui = false;
inline u64 windows_stack_reserve = 8 << 20;

struct LinkImage {
    u8* code = nullptr;
    usize code_size = 0;
    u32 code_align = 16, entry = 0;
    Vec<Reloc> relocs;
    i32 tcb = -1;
    bool debug = false;
    bool symbols = false;
    bool cxx = true;
    bool pie = false;
    bool elf_object = false;
    bool shared_lib = false;
    i64 elf_init_pos = -1;
    i64 elf_fini_pos = -1;
    i64 elf_main_pos = -1;
    const char* input = nullptr;
    Vec<FuncDebug> funcs;
#if defined(FTL_OS_WINDOWS)
    Vec<ImportLibrary> imports;
    Vec<Pair<String, u32>> exports;
#endif
};

struct DwarfReloc {
    u64 offset = 0;
    i64 addend = 0;
    u8 sec = 0;    // 0: .debug_info, 1: .debug_line, 2: .debug_frame
    u8 target = 0; // 0: .text (R_64), 1: .debug_line (R_32), 2: .debug_frame (R_32), 3: .debug_abbrev (R_32)
};

Vec<Pair<const char*, String>> dwarf_sections(
    const LinkImage& img, u64 text, const IR::Module& m, const Vec<u64>& glob_addr,
    Vec<DwarfReloc>* relocs = nullptr
);

inline i32 add_tcb_global(IR::Module& m) {
    if (target_os_unix && !glibc_bridge && none_of(m.funcs, [](const auto* f) { return f->name == "__ftl_clone"; }))
        for (auto& g : m.globals) g.tls = false;
    IR::Global tcb;
    tcb.name = "__ftl_tcb";
    tcb.size = 64, tcb.align = 64, tcb.zero = false;
    tcb.data.assign(64, 0);
    m.globals.push_back(std::move(tcb));
    return i32(m.globals.size() - 1);
}

constexpr StringView pie_align_message = "this -pie program's data alignment needs Linux 6.10 or newer\n";

inline u32 a64_lo12_scale(u32 w) {
    return (w & 0x3B000000) != 0x39000000 ? 0 : (w & 0x04800000) == 0x04800000 && !(w >> 30) ? 4 : w >> 30;
}

inline u64 fp_bits(f64 x, bool single) {
    u64 bits = 0;
    if (single) {
        f32 y = f32_value(x);
        std::memcpy(&bits, &y, 4);
    } else {
        std::memcpy(&bits, &x, 8);
    }
    return bits;
}

struct StartFixups {
    bool words = false, odd = false, relro = false;
    u32 align = 0;
    [[nodiscard]] bool relocates() const { return words || odd; }
    [[nodiscard]] u32 image_align(u32 page = os_info.max_page) const { return max(page, align); }
};
StartFixups start_fixups(const LinkImage& img, const IR::Module& m);
usize text_start(const LinkImage& img);
void write_executable(const char* path, LinkImage& img, IR::Module& m);
#if defined(FTL_OS_LINUX)
void write_elf_object(const char* path, LinkImage& img, IR::Module& m);
#endif

String object_file(const String& payload);
StringView object_unit_section(StringView o);

}
