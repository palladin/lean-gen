set_option autoImplicit false

namespace LeanGen.C11

/-- Identifier suitable for a C11 binder in the generated translation unit. -/
def usableIdentifier (name : String) : Bool :=
  let keywords := ["auto", "break", "case", "char", "const", "continue", "default", "do", "double",
    "else", "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long", "register",
    "restrict", "return", "short", "signed", "sizeof", "static", "struct", "switch", "typedef",
    "union", "unsigned", "void", "volatile", "while"]
  let reserved := ["size_t", "ptrdiff_t", "max_align_t", "wchar_t", "intptr_t", "uintptr_t",
    "intmax_t", "uintmax_t", "memcpy", "abort", "offsetof", "NULL", "SIZE_MAX", "CHAR_BIT", "DECIMAL_DIG",
    "div_t", "ldiv_t", "lldiv_t", "MB_LEN_MAX", "MB_CUR_MAX", "RAND_MAX", "EXIT_SUCCESS", "EXIT_FAILURE"]
  let prefixes := ["lean_gen_", "LEAN_GEN_", "FLT_", "DBL_", "LDBL_"]
  let intMacro := (name.startsWith "INT" || name.startsWith "UINT") &&
    ["_C", "_MIN", "_MAX", "_WIDTH"].any (name.endsWith ·)
  let limitMacro := ["PTRDIFF", "SIG_ATOMIC", "WCHAR", "WINT", "CHAR", "SCHAR", "UCHAR",
    "SHRT", "USHRT", "LONG", "ULONG", "LLONG", "ULLONG"].any fun stem =>
      name == stem ++ "_MIN" || name == stem ++ "_MAX"
  !name.isEmpty && name.front.isAlpha && name.toList.all (fun c => c.isAlphanum || c == '_') &&
    !keywords.contains name && !reserved.contains name && !prefixes.any (name.startsWith ·) &&
    !intMacro && !limitMacro && !((name.startsWith "int" || name.startsWith "uint") && name.endsWith "_t")

-- C11 library identifiers with external linkage (7.1.3 and the library headers).
-- The str*, mem*, wcs*, character-classification and thread families are covered below.
private def libraryNames : List String := [
  "abort", "abs", "aligned_alloc", "at_quick_exit", "atexit", "atof", "atoi", "atol", "atoll",
  "bsearch", "calloc", "div", "exit",
  "free", "getenv", "labs", "ldiv", "llabs", "lldiv", "malloc", "mblen", "mbstowcs", "mbtowc",
  "qsort", "quick_exit", "rand", "realloc",
  "srand", "system", "wcstombs", "wctomb", "imaxabs", "imaxdiv",
  "setlocale", "localeconv", "setjmp", "longjmp", "signal", "raise",
  "feclearexcept", "fegetexceptflag", "feraiseexcept", "fesetexceptflag", "fetestexcept",
  "fegetround", "fesetround",
  "fegetenv", "feholdexcept", "fesetenv", "feupdateenv",
  "remove", "rename", "tmpfile", "tmpnam", "fclose", "fflush", "fopen", "freopen", "setbuf",
  "setvbuf", "fprintf", "fscanf", "printf",
  "scanf", "snprintf", "sprintf", "sscanf", "vfprintf", "vfscanf", "vprintf", "vscanf",
  "vsnprintf", "vsprintf", "vsscanf",
  "fgetc", "fgets", "fputc", "fputs", "getc", "getchar", "putc", "putchar", "puts", "ungetc",
  "fread", "fwrite", "fgetpos", "fseek",
  "fsetpos", "ftell", "rewind", "clearerr", "feof", "ferror", "perror", "stdin", "stdout", "stderr",
  "clock", "difftime", "mktime", "time", "timespec_get", "asctime", "ctime", "gmtime", "localtime",
  "strftime",
  "c16rtomb", "c32rtomb", "mbrtoc16", "mbrtoc32", "mbrlen", "mbrtowc", "mbsinit", "mbsrtowcs",
  "btowc", "wctob", "wcrtomb",
  "fwprintf", "fwscanf", "swprintf", "swscanf", "vfwprintf", "vfwscanf", "vswprintf", "vswscanf",
  "vwprintf", "vwscanf",
  "wprintf", "wscanf", "fgetwc", "fgetws", "fputwc", "fputws", "fwide", "getwc", "getwchar",
  "putwc", "putwchar", "ungetwc",
  "wmemchr", "wmemcmp", "wmemcpy", "wmemmove", "wmemset", "wctrans", "wctype", "call_once",
  "math_errhandling", "errno"]

-- Real and complex functions have float, double and long double spellings.
private def mathNames : List String := [
  "acos", "asin", "atan", "atan2", "cos", "sin", "tan", "acosh", "asinh", "atanh", "cosh", "sinh",
  "tanh", "exp", "exp2", "expm1", "frexp", "ilogb",
  "ldexp", "log", "log10", "log1p", "log2", "logb", "modf", "scalbn", "scalbln", "cbrt", "fabs",
  "hypot", "pow", "sqrt", "erf", "erfc", "lgamma",
  "tgamma", "ceil", "floor", "nearbyint", "rint", "lrint", "llrint", "round", "lround", "llround",
  "trunc", "fmod", "remainder", "remquo",
  "copysign", "nan", "nextafter", "nexttoward", "fdim", "fmax", "fmin", "fma",
  "cacos", "casin", "catan", "ccos", "csin", "ctan", "cacosh", "casinh", "catanh", "ccosh",
  "csinh", "ctanh", "cexp", "clog", "cabs",
  "cpow", "csqrt", "carg", "cimag", "conj", "cproj", "creal",
  "cerf", "cerfc", "cexp2", "cexpm1", "clog10", "clog1p", "clog2", "clgamma", "ctgamma"]

private def reservedExternal (name : String) : Bool :=
  let families := ["str", "mem", "wcs", "is", "to", "atomic_", "cnd_", "mtx_", "thrd_", "tss_"]
  let family := families.any fun stem =>
    name.startsWith stem && (name.drop stem.length).front.isLower
  family || libraryNames.contains name || mathNames.contains name ||
    ((name.endsWith "f" || name.endsWith "l") && mathNames.contains (name.dropEnd 1).toString)

/-- Check an external function name before emitting its definition or compiling an entry point. -/
def validateProcedureName (name : String) : Except String Unit := do
  unless usableIdentifier name && !reservedExternal name do
    throw s!"Invalid or reserved C procedure name '{name}'"

/-- Of the hosted entry signatures, the object language can express int main(void). -/
def validateProcedure (name : String) (isNullaryInt32 : Bool) : Except String Unit := do
  validateProcedureName name
  if name == "main" && !isNullaryInt32 then
    throw "The hosted C entry point 'main' requires a nullary procedure returning Int32"

end LeanGen.C11
