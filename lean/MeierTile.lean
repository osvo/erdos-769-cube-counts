import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Half-open cubings

This module gives the geometric interface. A finite partition by positive
half-open cubes, with an arbitrary support predicate, can be glued along a
disjoint union. The membership and containment conditions at the unit cube
are explicit.
-/
namespace Meier

abbrev Pt := Fin 3 → ℝ
structure Cube where
  origin : Pt
  side : ℝ

def Cube.contains (Q : Cube) (x : Pt) : Prop :=
  ∀ j, Q.origin j ≤ x j ∧ x j < Q.origin j + Q.side

def Cube.inside (Q : Cube) : Prop :=
  0 < Q.side ∧ ∀ j, 0 ≤ Q.origin j ∧ Q.origin j + Q.side ≤ 1

def unit (x : Pt) : Prop := ∀ j, 0 ≤ x j ∧ x j < 1

def Admissible (k : ℕ) : Prop :=
  ∃ Q : Fin k → Cube, (∀ i, (Q i).inside) ∧
    ∀ x, unit x → ∃! i, (Q i).contains x

def Partition (P : Pt → Prop) (k : ℕ) : Prop :=
  ∃ Q : Fin k → Cube, (∀ i, 0 < (Q i).side) ∧
    (∀ x, P x ↔ ∃ i, (Q i).contains x) ∧
    ∀ x i j, (Q i).contains x → (Q j).contains x → i = j

theorem Partition.one (Q : Cube) (hs : 0 < Q.side) :
    Partition Q.contains 1 := by
  refine ⟨fun _ => Q, fun _ => hs, fun x => ?_, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩

theorem Partition.replace {P R : Pt → Prop} {k : ℕ} (hp : Partition P k)
    (he : ∀ x, P x ↔ R x) : Partition R k := by
  rwa [← funext fun x => propext (he x)]

theorem Partition.glue {P R S : Pt → Prop} {m n : ℕ}
    (hp : Partition P m) (hr : Partition R n)
    (hu : ∀ x, S x ↔ P x ∨ R x)
    (hd : ∀ x, P x → R x → False) : Partition S (m+n) := by
  obtain ⟨f, hf, cf, uf⟩ := hp
  obtain ⟨g, hg, cg, ug⟩ := hr
  let e : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
  let h : Fin m ⊕ Fin n → Cube := Sum.elim f g
  have pos : ∀ i, 0 < (h i).side := by
    rintro (i|i)
    · exact hf i
    · exact hg i
  have unique : ∀ x i j, (h i).contains x → (h j).contains x → i = j := by
    rintro x (i|i) (j|j) hi hj
    · exact congrArg Sum.inl (uf x i j hi hj)
    · exact (hd x ((cf x).mpr ⟨i, hi⟩) ((cg x).mpr ⟨j, hj⟩)).elim
    · exact (hd x ((cf x).mpr ⟨j, hj⟩) ((cg x).mpr ⟨i, hi⟩)).elim
    · exact congrArg Sum.inr (ug x i j hi hj)
  refine ⟨fun i => h (e.symm i), fun i => pos _, ?_, ?_⟩
  · intro x
    rw [hu, cf, cg]
    constructor
    · rintro (⟨i, hi⟩|⟨j, hj⟩)
      · refine ⟨e (.inl i), ?_⟩
        simpa only [Equiv.symm_apply_apply] using (show (h (.inl i)).contains x from hi)
      · refine ⟨e (.inr j), ?_⟩
        simpa only [Equiv.symm_apply_apply] using (show (h (.inr j)).contains x from hj)
    · rintro ⟨i, hi⟩
      change (h (e.symm i)).contains x at hi
      cases ha : e.symm i with
      | inl a => rw [ha] at hi; exact Or.inl ⟨a, hi⟩
      | inr a => rw [ha] at hi; exact Or.inr ⟨a, hi⟩
  · exact fun x i j hi hj => e.symm.injective (unique x _ _ hi hj)

theorem Partition.unitCube {k : ℕ} (p : Partition unit k) : Admissible k := by
  obtain ⟨q, h, c, u⟩ := p
  refine ⟨q, ?_, ?_⟩
  · intro i
    have hl : (q i).contains (q i).origin := fun j =>
      ⟨le_rfl, lt_add_of_pos_right _ (h i)⟩
    have hu := (c _).mpr ⟨i, hl⟩
    refine ⟨h i, fun j => ⟨(hu j).1, ?_⟩⟩
    by_contra! hj
    let x : Pt := Function.update (q i).origin j 1
    have hx : (q i).contains x := by
      intro l
      by_cases H : l = j
      · subst l
        simpa [x] using And.intro (hu j).2.le hj
      · simpa [x, H] using hl l
    have H := ((c _).mpr ⟨i, hx⟩ j).2
    simp [x] at H
  · intro x hx
    obtain ⟨i, hi⟩ := (c x).mp hx
    exact ⟨i, hi, fun j hj => u x j i hj hi⟩

end Meier
