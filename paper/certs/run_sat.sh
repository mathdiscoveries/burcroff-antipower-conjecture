#!/bin/bash
# Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
# Written by AI systems built and directed by Tyler B. Hughes for
# Draft 1 of the Burcroff antipower paper.
#
# Replay the SAT certificate of burcroffCNF N K R and fail closed.
#
#   bash certs/run_sat.sh N K R        (from any directory)
#
# Every path is anchored to this script, never to the caller's directory,
# and every file this run writes lies in one folder reserved for it alone:
# mktemp -d creates replay_work/replay/sat_N_K_R-<UTC time>-<random suffix>
# atomically, so two runs started together, even in the same second, never
# share a folder, a proof or a receipt. The folder is named on standard
# error.
#  1. The tools in replay_work/tools/bin (built by certs/build_tools.sh) must match
#     the SHA-256 sums pinned in certs/records/tools.txt.
#  2. The Lean dump replay_work/cnf/lean_N_K_R.sym (written by certs/DumpCNF.lean)
#     must match, as raw bytes, the lean_symbolic_sha256 pinned in
#     certs/records/cnf_N_K_R.json. It is copied into the run folder, where
#     certs/burcroff_cnf.py regenerates the clause list, requires it to equal
#     the dump byte for byte and writes the DIMACS input input.cnf, whose
#     SHA-256 must be the pinned dimacs_sha256. When a shipped copy
#     certs/cnf/any_N_K_R.cnf exists it must equal input.cnf byte for byte.
#     No other DIMACS file is read.
#  3. CaDiCaL solves input.cnf and writes its DRAT proof in the run folder,
#     so no earlier proof is ever read; it must exit 20 and print
#     "s UNSATISFIABLE".
#  4. drat-trim must exit 0 and print "s VERIFIED", writing an LRAT proof;
#     lrat-check must exit 0 and print "c VERIFIED" for it.
# Only then is receipt.json written in the run folder, with the digests,
# sizes and line counts measured from that folder's own proof files, and
# the last line "ACCEPT burcroffCNF N K R ..." printed, with exit status 0.
# Any failed check prints "REJECT ..." and exits 1. Standard output carries
# no timing and no folder name, so a rerun prints the same text; the tool
# outputs with their timings stay in the run folder. Nothing is written
# outside it (the historical logs certs/records/sat_*.log are never
# written).
set -u
if [ $# -ne 3 ] || [ "${1:-}" = -h ]; then
  echo "usage: bash certs/run_sat.sh N K R" >&2
  exit 2
fi
n=$1 k=$2 r=$3
inst="${n}_${k}_${r}"
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
draft=$(dirname "$here")
bin=$draft/replay_work/tools/bin
pins=$here/records/tools.txt
pin=$here/records/cnf_${inst}.json

reject() {
  echo "REJECT burcroffCNF $n $k $r: $*"
  exit 1
}
sha() { shasum -a 256 "$1" | cut -d' ' -f1; }

echo "instance burcroffCNF $n $k $r"
for tool in cadical drat-trim lrat-check; do
  [ -x "$bin/$tool" ] || reject "missing tool $tool; run bash certs/build_tools.sh"
  want=$(awk -v t="$tool" 'NF == 2 && $2 == t {print $1}' "$pins")
  got=$(sha "$bin/$tool")
  [ -n "$want" ] && [ "$got" = "$want" ] || reject "$tool sha256 $got is not the pinned one"
  echo "tool $tool sha256 $got (pinned)"
done

[ -f "$pin" ] || reject "missing pin cnf_${inst}.json"
sym=$draft/replay_work/cnf/lean_${inst}.sym
[ -f "$sym" ] || reject "missing Lean dump lean_${inst}.sym; run (cd lean && lake env lean ../certs/DumpCNF.lean)"
want_sym=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["lean_symbolic_sha256"])' "$pin") \
  || reject "cannot read the pin cnf_${inst}.json"
want_cnf=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["dimacs_sha256"])' "$pin") \
  || reject "cannot read the pin cnf_${inst}.json"
got_sym=$(sha "$sym")
[ -n "$want_sym" ] && [ "$got_sym" = "$want_sym" ] || reject "Lean dump sha256 $got_sym is not the pinned one"
echo "Lean dump lean_${inst}.sym sha256 $got_sym (pinned, raw bytes)"

mkdir -p "$draft/replay_work/replay" || reject "cannot make replay_work/replay"
run=$(mktemp -d "$draft/replay_work/replay/sat_${inst}-$(date -u +%Y%m%dT%H%M%SZ)-XXXXXX") \
  || reject "cannot reserve a fresh folder"
echo "run folder $run" >&2
cp "$sym" "$run/lean_${inst}.sym" || reject "cannot copy the Lean dump"
[ "$(sha "$run/lean_${inst}.sym")" = "$want_sym" ] || reject "the copied Lean dump differs"
cnf=$run/input.cnf
python3 "$here/burcroff_cnf.py" -n "$n" -k "$k" -r "$r" -s "$run" \
  -o "$cnf" > "$run/burcroff_cnf.out" 2>&1 \
  || reject "certs/burcroff_cnf.py does not reproduce the Lean dump"
got=$(sha "$cnf")
[ -n "$want_cnf" ] && [ "$got" = "$want_cnf" ] || reject "input sha256 $got is not the pinned DIMACS"
echo "input rebuilt from the Lean dump by certs/burcroff_cnf.py: sha256 $got (pinned)"
shipped=$here/cnf/any_${inst}.cnf
if [ -f "$shipped" ]; then
  cmp -s "$shipped" "$cnf" || reject "the shipped DIMACS certs/cnf/any_${inst}.cnf differs from the rebuilt input"
  echo "shipped certs/cnf/any_${inst}.cnf equals the rebuilt input byte for byte"
fi

drat=$run/proof.drat
lrat=$run/proof.lrat
date -u +%FT%TZ > "$run/timing.txt"
"$bin/cadical" -q --no-binary "$cnf" "$drat" > "$run/cadical.out" 2>&1
ec=$?
date -u +%FT%TZ >> "$run/timing.txt"
[ "$ec" -eq 20 ] || reject "cadical exited $ec, not 20"
grep -qx 's UNSATISFIABLE' "$run/cadical.out" || reject "cadical did not print s UNSATISFIABLE"
echo "cadical: s UNSATISFIABLE (exit 20)"

"$bin/drat-trim" "$cnf" "$drat" -L "$lrat" > "$run/drat-trim.out" 2>&1
ec=$?
date -u +%FT%TZ >> "$run/timing.txt"
[ "$ec" -eq 0 ] || reject "drat-trim exited $ec, not 0"
# drat-trim starts its lines with a carriage return.
tr -d '\r' < "$run/drat-trim.out" > "$run/drat-trim.txt"
grep -qx 's VERIFIED' "$run/drat-trim.txt" || reject "drat-trim did not print s VERIFIED"
echo "drat-trim: s VERIFIED (exit 0)"
sed -n 's/^c \([0-9]* of [0-9]* lemmas in core\).*/drat-trim diagnostic: \1/p; s/^c \([0-9]* RAT lemmas in core\).*/drat-trim diagnostic: \1/p' "$run/drat-trim.txt"

"$bin/lrat-check" "$cnf" "$lrat" > "$run/lrat-check.out" 2>&1
ec=$?
date -u +%FT%TZ >> "$run/timing.txt"
[ "$ec" -eq 0 ] || reject "lrat-check exited $ec, not 0"
tr -d '\r' < "$run/lrat-check.out" > "$run/lrat-check.txt"
grep -qx 'c VERIFIED' "$run/lrat-check.txt" || reject "lrat-check did not print c VERIFIED"
echo "lrat-check: c VERIFIED (exit 0)"

# Proof sizes read from this folder's own files, after every checker has
# finished. A DRAT line starting "d " is a deletion and every other line an
# addition (the last one the empty clause); an LRAT line whose second field
# is "d" is a deletion.
dadd=$(awk '/^d /{next} {a++} END{print a+0}' "$drat")
ddel=$(awk '/^d /{d++} END{print d+0}' "$drat")
ladd=$(awk '$2 == "d"{next} {a++} END{print a+0}' "$lrat")
ldel=$(awk '$2 == "d"{d++} END{print d+0}' "$lrat")
[ "$(tail -n 1 "$drat")" = "0" ] || reject "the DRAT proof does not end with the empty clause"
drat_sha=$(sha "$drat")
drat_bytes=$(wc -c < "$drat" | tr -d ' ')
lrat_sha=$(sha "$lrat")
lrat_bytes=$(wc -c < "$lrat" | tr -d ' ')
echo "drat proof sha256 $drat_sha bytes $drat_bytes"
echo "drat proof lines: $dadd additions (the last is the empty clause), $ddel deletions"
echo "lrat proof sha256 $lrat_sha bytes $lrat_bytes"
echo "lrat proof lines: $ladd additions, $ldel deletions"

python3 "$here/sat_receipt.py" -f "$run" -i "$n" "$k" "$r" -l "$got_sym" \
  -c "$got" -d "$drat_sha" "$drat_bytes" "$dadd" "$ddel" \
  -L "$lrat_sha" "$lrat_bytes" "$ladd" "$ldel" \
  || reject "cannot write the receipt"
echo "ACCEPT burcroffCNF $n $k $r input $got"
exit 0
