#!/bin/sh
# Build the emission toolchain from the same release as the host project.
set -eu
project=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
release=$(sed -n 's,^leanprover/lean4:\(v[0-9.]*\)$,\1,p' "$project/lean-toolchain")
test -n "$release"
name="lean-${release#v}-llvm19"
has_expected_llvm() {
  "$@" --features 2>/dev/null | grep -q LLVM &&
    "$@" --version 2>/dev/null | grep -Fq "version ${release#v},"
}
if has_expected_llvm elan run "$name" lean; then
  exit 0
fi
prefix=${1:?provide an installation directory}
mkdir -p "$prefix"
prefix=$(cd "$prefix" && pwd)
if ! has_expected_llvm "$prefix/bin/lean"; then
  cfg=${LLVM_CONFIG:-llvm-config-19}
  test "$("$cfg" --version | cut -d. -f1)" = 19
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
  git clone --quiet --depth 1 --branch "$release" https://github.com/leanprover/lean4.git "$work/lean4"
  previous=$(cd "$project" && lean --print-prefix)
  bindir=$("$cfg" --bindir)
  PATH=$bindir:$PATH
  export PATH
  cmake -S "$work/lean4" -B "$work/build" -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_C_COMPILER="$bindir/clang" -DCMAKE_CXX_COMPILER="$bindir/clang++" \
    -DSTAGE1_PREV_STAGE="$previous" -DSTAGE1_LLVM=ON -DSTAGE1_LLVM_CONFIG="$cfg" \
    -DSTAGE1_CMAKE_INSTALL_PREFIX="$prefix"
  cmake --build "$work/build" --target stage1 --parallel "${CMAKE_BUILD_PARALLEL_LEVEL:-4}"
  cmake --install "$work/build/stage1"
fi
has_expected_llvm "$prefix/bin/lean"
elan toolchain link "$name" "$prefix"
