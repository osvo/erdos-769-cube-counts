# Lean scope

Lean 4.33.1 and mathlib v4.33.1, commit `0df444a360eaa60ab8c11dca51a86af692955474`. The sources are standalone modules with mathlib imports. No external axiom is added.

The geometric predicate `Meier.Admissible` requires positive real side lengths, containment and unique coverage of the half-open unit cube in three coordinates.

* `Meier.all_constructions` proves admission for all 15 listed values and every value at least 48. The proof interprets cutting trees geometrically.
* `Meier.reduction` produces a smaller or equal unlisted admissible value with the property `NoBlock` from any unlisted admissible value through 47.
* `Meier.cheap_wall` gives an exterior wall with total payment at most 17 under the tiling hypotheses and the count bounds 2 through 47.

These files do not prove completeness of the sweep, the residual search, the line bound, or the absence of a counterexample. The negative direction in the paper uses C++.

## Reproduction

Use a prepared mathlib project with the versions above and the appropriate library cache. Set `PROOFS` to the absolute path of this directory. From the root of that mathlib project on Linux, use an empty build directory as follows.

```sh
set -eu
build=$(mktemp -d)
cp "$PROOFS"/*.lean "$build"/
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
bin=$(lake env lean --print-prefix)/bin
cd "$build"
for name in MeierTile MeierCuts MeierGrid MeierConstructions MeierReduction MeierBoundary
do
  "$bin/lean" -j3 -R . --trust=0 -o "$name.olean" "$name.lean"
done
"$bin/lean" -j3 -R . --trust=0 MeierAudit.lean
for name in MeierTile MeierCuts MeierGrid MeierConstructions MeierReduction MeierBoundary
do
  "$bin/leanchecker" --fresh "$name"
done
```

The local checks used the Windows versions of Lean and leanchecker with an explicit absolute library path. `MeierAudit.lean` inspects the axioms of 63 declarations and prints the main statements. Dependencies reported are subsets of `propext`, `Classical.choice` and `Quot.sound`.
