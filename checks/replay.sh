#!/usr/bin/env bash
# Run after building PisotFloors, PisotReview.Challenge and PisotReview.Solution.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/compare.XXXXXXXX")
echo "Exports under $work"
# Same export targets as Lake/CLI/Check.lean (compareIt) in Lean v4.35.0.
targets=(Quot Quot.mk Quot.lift Quot.ind PisotFloors.pisot_composite
  propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
  Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
  String.mk Char optParam autoParam semiOutParam outParam)
for side in Challenge Solution; do
  module=PisotReview.Solution
  if [ "$side" = Challenge ]; then module=PisotReview.Challenge; fi
  lake env leanexport "$module" -- PisotFloors.growing_moduli "${targets[@]}" > "$work/$side.ndjson"
done
lake comparator --challenge-from-export="$work/Challenge.ndjson" \
  --solution-from-export="$work/Solution.ndjson"
lake env con-ron --jobs=6 "$work/Solution.ndjson"
(cd "$work" && sha256sum Challenge.ndjson Solution.ndjson)
additional=(PisotFloors.pisot_progression_criterion PisotFloors.Pisot.progression_mod_nine
  PisotFloors.Pisot.progression_real PisotFloors.sparse_family PisotFloors.multinacci
  PisotFloors.parity_obstruction PisotFloors.totally_real_cubic PisotFloors.cubic_mod_twenty_seven
  PisotFloors.Pisot.separation PisotFloors.Pisot.eventual_correction PisotFloors.chebyshev_visits
  PisotFloors.powerTrace_of_roots
  PisotFloors.Pisot.dichotomy
  PisotFloors.Pisot.trace_dvd_of_roots
  PisotFloors.cubic_conjugates
  PisotFloors.cubic_parity
  PisotFloors.quartic_conjugates
  PisotFloors.sparse_avoidance)
lake env leanexport PisotFloors -- "${targets[@]}" "${additional[@]}" > "$work/Extended.ndjson"
lake env con-ron --jobs=6 "$work/Extended.ndjson"
(cd "$work" && sha256sum Extended.ndjson)
