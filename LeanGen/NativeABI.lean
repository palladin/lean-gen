set_option autoImplicit false

namespace LeanGen.NativeABI

/-- Unquoted symbol names supported by the native backend and the system linker. -/
private def usableIdentifier (name : String) : Bool :=
  !name.isEmpty && name.front.isAlpha && name.toList.all (fun c => c.isAlphanum || c == '_') &&
    !name.startsWith "lean_gen_"

-- Hosted runtime symbols may be recognized by LLVM or resolved by the system linker.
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
  "errno",
  "memchr", "memcmp", "memcpy", "memmove", "memset", "memccpy", "memcpy_s", "memmove_s", "memset_s",
  "memset_explicit", "memmem", "mempcpy", "memrchr", "memset_pattern4", "memset_pattern8", "memset_pattern16",
  "strcat", "strchr", "strcmp", "strcoll", "strcpy", "strcspn", "strdup", "strerror", "strlen",
  "strncat", "strncmp", "strncpy", "strndup", "strnlen", "strpbrk", "strrchr", "strspn", "strstr",
  "strtod", "strtof", "strtoimax", "strtok", "strtol", "strtold", "strtoll", "strtoul", "strtoull",
  "strtoumax", "strxfrm", "strcasecmp", "strncasecmp", "strcasestr", "strchrnul", "strlcat",
  "strlcpy", "strsep", "strtok_r", "strerror_r", "strcat_s", "strcpy_s", "strerror_s",
  "strerrorlen_s", "strncat_s", "strncpy_s", "strnlen_s", "strtok_s",
  "wcscat", "wcschr", "wcscmp", "wcscoll", "wcscpy", "wcscspn", "wcsftime", "wcslen", "wcsncat",
  "wcsncmp", "wcsncpy", "wcspbrk", "wcsrchr", "wcsspn", "wcsstr", "wcstod", "wcstof", "wcstoimax",
  "wcstok", "wcstol", "wcstold", "wcstoll", "wcstoul", "wcstoull", "wcstoumax", "wcsxfrm",
  "isalnum", "isalpha", "isblank", "iscntrl", "isdigit", "isgraph", "islower", "isprint", "ispunct",
  "isspace", "isupper", "isxdigit", "tolower", "toupper", "iswalnum", "iswalpha", "iswblank",
  "iswcntrl", "iswctype", "iswdigit", "iswgraph", "iswlower", "iswprint", "iswpunct", "iswspace",
  "iswupper", "iswxdigit", "towlower", "towupper", "towctrans", "isascii", "toascii", "isatty",
  "isinf", "isinff", "isinfl", "isnan", "isnanf", "isnanl",
  "atomic_thread_fence", "atomic_signal_fence", "atomic_flag_test_and_set", "atomic_flag_clear",
  "atomic_flag_test_and_set_explicit", "atomic_flag_clear_explicit",
  "cnd_broadcast", "cnd_destroy", "cnd_init", "cnd_signal", "cnd_timedwait", "cnd_wait",
  "mtx_destroy", "mtx_init", "mtx_lock", "mtx_timedlock", "mtx_trylock", "mtx_unlock",
  "thrd_create", "thrd_current", "thrd_detach", "thrd_equal", "thrd_exit", "thrd_join",
  "thrd_sleep", "thrd_yield", "tss_create", "tss_delete", "tss_get", "tss_set"]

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
  libraryNames.contains name || mathNames.contains name ||
    ((name.endsWith "f" || name.endsWith "l") && mathNames.contains (name.dropEnd 1).toString)

/-- Check an external function name before emitting its definition or compiling an entry point. -/
def validateProcedureName (name : String) : Except String Unit := do
  unless usableIdentifier name && !reservedExternal name do
    throw s!"Invalid or reserved native procedure name '{name}'"

/-- A hosted executable may export a nullary, signed 32-bit entry point. -/
def validateProcedure (name : String) (isNullaryInt32 : Bool) : Except String Unit := do
  validateProcedureName name
  if name == "main" && !isNullaryInt32 then
    throw "The hosted entry point 'main' requires a nullary procedure returning Int32"

end LeanGen.NativeABI
