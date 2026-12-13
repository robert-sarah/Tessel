#!/bin/sh
# build.sh — build tesselc with only the OCaml compiler (no external build tools)
set -e
cd "$(dirname "$0")"

OCAMLC="${OCAMLC:-}"
[ -n "$OCAMLC" ] || OCAMLC="$HOME/.local/bin/ocamlc.byte"
[ -x "$OCAMLC" ] || OCAMLC=ocamlc

INC="-I +unix -I +str -I +threads"
FLAGS="-w +a-4-9-26-27-32-33-35-37-39-41-44-45-70"

cd src
for m in span ast lexer parser value builtins typecheck check items fmt interp expand tir driver; do
  echo "  ocamlc $m.ml"
  "$OCAMLC" $INC $FLAGS -c $m.ml
done

echo "  ocamlc main.ml -> tesselc"
"$OCAMLC" $INC $FLAGS unix.cma str.cma threads.cma \
  span.cmo ast.cmo lexer.cmo parser.cmo value.cmo builtins.cmo typecheck.cmo check.cmo \
  items.cmo fmt.cmo interp.cmo expand.cmo tir.cmo driver.cmo ../bin/main.ml -o ../tesselc

cd ..
echo "built: $(pwd)/tesselc"
