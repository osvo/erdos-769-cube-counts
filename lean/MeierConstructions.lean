import MeierGrid

/-!
# Explicit constructions, including the entire infinite tail

The closed list in this file is an existence result. The impossibility
argument for omitted sizes belongs to the accompanying paper and code.
-/

namespace Meier

open Cut

theorem one : Realizes 1 := ⟨1, by decide, .single (by decide)⟩

theorem twenty : Realizes 20 := by
  have tile : Cut 2 2 2 1 := .single (by decide)
  have row : Cut 2 2 3 5 := tile.z (grid 1 2 2 1)
  have slab : Cut 2 3 3 11 := row.y (grid 1 2 1 3)
  exact ⟨3, by decide, slab.x (grid 1 1 3 3)⟩

theorem thin : Cut 3 4 4 22 := by
  have tile : Cut 3 3 3 1 := .single (by decide)
  have row : Cut 3 3 4 10 := tile.z (grid 1 3 3 1)
  exact row.y (grid 1 3 1 4)

theorem thirtyEight : Realizes 38 :=
  ⟨4, by decide, thin.x (grid 1 1 4 4)⟩

theorem thirtyNine : Realizes 39 := twenty.more (n := 19) twenty

theorem fortyNine : Realizes 49 := by
  have r : Cut 3 6 6 45 := (grid 2 1 3 3).x (grid 1 1 6 6)
  exact ⟨6, by decide, (grid 3 1 2 2).x r⟩

theorem fiftyOne : Realizes 51 := by
  have u : Cut 3 2 6 15 := (grid 2 1 1 3).x (grid 1 1 2 6)
  have v : Cut 3 4 2 10 := (grid 2 1 2 1).x (grid 1 1 4 2)
  have w : Cut 3 6 6 47 := u.y (v.z thin)
  exact ⟨6, by decide, (grid 3 1 2 2).x w⟩

theorem fiftyFour : Realizes 54 := by
  have tile : Cut 3 3 3 1 := .single (by decide)
  have layer : Cut 4 4 3 22 := (tile.x (grid 1 1 3 3)).y (grid 1 4 1 3)
  have r : Cut 4 4 8 48 := (layer.z layer).z (grid 2 2 2 1)
  have h : Cut 4 8 8 50 := (grid 4 1 1 2).y r
  exact ⟨8, by decide, (grid 4 1 2 2).x h⟩

theorem tail (n : ℕ) (hn : 48 ≤ n) : Realizes n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hu : 55 ≤ n
    · have t := (ih (n-7) (by omega) (by omega)).seven
      rwa [Nat.sub_add_cancel (by omega : 7 ≤ n)] at t
    have cases : n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact twenty.seven.seven.seven.seven
    · exact fortyNine
    · exact one.seven.seven.seven.seven.seven.seven.seven
    · exact fiftyOne
    · exact thirtyEight.seven.seven
    · exact thirtyNine.seven.seven
    · exact fiftyFour

def listed (n : ℕ) : Prop :=
  n = 1 ∨ n = 8 ∨ n = 15 ∨ n = 20 ∨ n = 22 ∨ n = 27 ∨ n = 29 ∨
  n = 34 ∨ n = 36 ∨ n = 38 ∨ n = 39 ∨ n = 41 ∨ n = 43 ∨ n = 45 ∨ n = 46

theorem listed_construct {n : ℕ} (h : listed n) : Realizes n := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact one
  · exact one.seven
  · exact one.seven.seven
  · exact twenty
  · exact one.seven.seven.seven
  · exact twenty.seven
  · exact one.seven.seven.seven.seven
  · exact twenty.seven.seven
  · exact one.seven.seven.seven.seven.seven
  · exact thirtyEight
  · exact thirtyNine
  · exact twenty.seven.seven.seven
  · exact one.seven.seven.seven.seven.seven.seven
  · exact thirtyEight.seven
  · exact thirtyNine.seven

theorem all_constructions (n : ℕ) (hn : listed n ∨ 48 ≤ n) : Admissible n :=
  (hn.elim listed_construct (tail n)).admissible

theorem every_count_from_48 (n : ℕ) (hn : 48 ≤ n) : Admissible n :=
  (tail n hn).admissible

end Meier
