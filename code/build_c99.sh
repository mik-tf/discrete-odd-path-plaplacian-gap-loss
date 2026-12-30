#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd)"
SRC="$DIR/certify_p3.c"
BUILD="$DIR/.build_c99"
mkdir -p "$BUILD"
trap 'rm -rf "$BUILD"' EXIT

CFLAGS_BASE="-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin -frounding-math -ftrapping-math"

gcc $CFLAGS_BASE -O0 "$SRC" -lm -o "$BUILD/certify_o0"
gcc $CFLAGS_BASE -O2 "$SRC" -lm -o "$BUILD/certify_o2"
gcc $CFLAGS_BASE -O1 -g -fsanitize=undefined,address "$SRC" -lm -o "$BUILD/certify_ubsan"

FMA_O0="$(objdump -d "$BUILD/certify_o0" | grep -Eic '\bv?fn?m(add|sub)' || true)"
FMA_O2="$(objdump -d "$BUILD/certify_o2" | grep -Eic '\bv?fn?m(add|sub)' || true)"
if [ "$FMA_O0" != "0" ] || [ "$FMA_O2" != "0" ]; then
    echo "FAIL: FMA instruction count nonzero (O0=$FMA_O0, O2=$FMA_O2)" >&2
    exit 1
fi

"$BUILD/certify_o0" > "$BUILD/out_o0.txt"
"$BUILD/certify_o2" > "$BUILD/out_o2.txt"
"$BUILD/certify_ubsan" > "$BUILD/out_ubsan.txt"

"$BUILD/certify_o0" --selftest > "$BUILD/selftest_o0.txt"
"$BUILD/certify_o2" --selftest > "$BUILD/selftest_o2.txt"
"$BUILD/certify_ubsan" --selftest > "$BUILD/selftest_ubsan.txt"

H_O0="$(sha256sum "$BUILD/out_o0.txt" | awk '{print $1}')"
H_O2="$(sha256sum "$BUILD/out_o2.txt" | awk '{print $1}')"
H_UBSAN="$(sha256sum "$BUILD/out_ubsan.txt" | awk '{print $1}')"

if [ "$H_O0" != "$H_O2" ] || [ "$H_O0" != "$H_UBSAN" ]; then
    echo "FAIL: optimization or sanitizer output mismatch ($H_O0 vs $H_O2 vs $H_UBSAN)" >&2
    exit 1
fi
grep -q "unsabotaged control: PASS" "$BUILD/selftest_o0.txt"
grep -q "all 4 sabotaged mutants rejected" "$BUILD/selftest_o0.txt"

echo "FMA=0 (O0=0, O2=0)"
echo "-O0 == -O2 (sha256=$H_O0)"
echo "-O0 == -O2 == UBSan+ASan (sha256=$H_O0)"
cat "$BUILD/out_o0.txt"
echo "--- selftest ---"
cat "$BUILD/selftest_o0.txt"
