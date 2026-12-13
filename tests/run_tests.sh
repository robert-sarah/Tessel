#!/bin/sh
# run_tests.sh — end-to-end tests for the Tessel compiler
cd "$(dirname "$0")"
TESSELC="../compiler/tesselc"

if [ ! -x "$TESSELC" ]; then
  echo "error: build the compiler first (compiler/build.sh)"; exit 1
fi

pass=0; fail=0

expect_ok() {
  name="$1"; shift
  if out=$("$@" 2>&1); then
    echo "PASS $name"; pass=$((pass+1))
  else
    echo "FAIL $name"; echo "$out" | sed 's/^/    /'; fail=$((fail+1))
  fi
}

expect_error() {
  name="$1"; code="$2"; shift 2
  out=$("$@" 2>&1)
  if echo "$out" | grep -q "$code"; then
    echo "PASS $name"; pass=$((pass+1))
  else
    echo "FAIL $name (expected $code)"; echo "$out" | sed 's/^/    /'; fail=$((fail+1))
  fi
}

# 1. language tests (run #[test] suites)
expect_ok "basics tests"    $TESSELC test test_basics.tes
expect_ok "kernel tests"    $TESSELC test test_kernel.tes
expect_ok "effects tests"   $TESSELC test test_effects.tes
expect_ok "collections"     $TESSELC test test_collections.tes
expect_ok "meta tests"      $TESSELC test test_meta.tes

# 2. programs execute
expect_ok "run basics"      sh -c "$TESSELC run test_basics.tes | grep -q 'all good'"
expect_ok "run kernels"     sh -c "$TESSELC run test_kernel.tes | grep -q 'kernel blur ok'"
expect_ok "run effects"     sh -c "$TESSELC run test_effects.tes | grep -q 'effects done'"

# 3. static checks must reject broken programs
expect_error "shape error"     "E-SHAPE-001"   $TESSELC check errors/bad_shape.tes
expect_error "type error"     "E-TYPE-001"    $TESSELC check errors/bad_type.tes
expect_error "effect error"   "E-EFFECT-001"  $TESSELC check errors/bad_effect.tes
expect_error "ownership error" "E-OWN-001"    $TESSELC check errors/bad_own.tes
expect_error "schedule error"  "E-SCHED-001"  $TESSELC check errors/bad_sched.tes

# 4. tooling
expect_ok "check ok"        $TESSELC check test_basics.tes
expect_ok "ir emits"        sh -c "$TESSELC ir test_basics.tes | grep -q 'fn add'"
expect_ok "fmt idempotent"  sh -c "$TESSELC fmt test_basics.tes > /tmp/t.fmt && $TESSELC fmt /tmp/t.fmt | diff -q /tmp/t.fmt - >/dev/null"

echo
echo "total: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
