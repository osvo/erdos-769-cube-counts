import MeierReduction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A low-cost outer face in dimension three

For the actual half-open cubing, a contact with a far wall means equality
of the upper coordinate with 1. Only the cost of an exterior face is
addressed here. The subsequent enumeration is a separate argument.
-/

namespace Meier
open Finset
open scoped BigOperators
noncomputable section
open Classical

abbrev Wall := Fin 3 × Bool

def touches (q : Cube) (w : Wall) : Prop :=
  if w.2 then q.origin w.1 + q.side = 1 else q.origin w.1 = 0

def walls (q : Cube) : Finset Wall := univ.filter (touches q)

def payment (q : Cube) (w : Wall) : ℕ :=
  if w ∈ walls q then if (walls q).card = 1 then 2 else 1 else 0

def corner (q : Cube) : Fin 3 → Bool := fun j => decide (q.origin j ≠ 0)

def atCorner (q : Cube) : Prop :=
  ∀ j, q.origin j = 0 ∨ q.origin j + q.side = 1

theorem not_full {k : ℕ} (q : Fin k → Cube) (hk : 2 ≤ k)
    (hn : ∀ i, (q i).inside)
    (hu : ∀ x, unit x → ∃! i, (q i).contains x) (i : Fin k) :
    (q i).side < 1 := by
  by_contra! h
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  have fixed (j : Fin k) : j = i := by
    have hh : (q j).contains (q j).origin :=
      fun t => ⟨le_rfl,lt_add_of_pos_right _ (hn j).1⟩
    have ht : unit (q j).origin := by
      intro t
      exact ⟨((hn j).2 t).1, ((hh t).2.trans_le ((hn j).2 t).2)⟩
    apply (hu _ ht).unique hh
    intro t
    have p := (hn i).2 t
    have r := ht t
    constructor <;> linarith
  have g := (fixed a).trans (fixed b).symm
  exact Nat.zero_ne_one (congrArg Fin.val g)

theorem wall_index_injective (q : Cube) (hs : q.side < 1) :
    Set.InjOn Prod.fst (walls q : Set Wall) := by
  rintro ⟨a,u⟩ ha ⟨b,v⟩ hb he
  change a = b at he
  subst b
  cases u <;> cases v <;> try rfl
  all_goals
    simp [walls, touches] at ha hb
    linarith

theorem wall_bound (q : Cube) (hs : q.side < 1) :
    (walls q).card ≤ 3 ∧ ((walls q).card = 3 → atCorner q) := by
  have h := card_image_of_injOn (s := walls q) (wall_index_injective q hs)
  have p := card_le_univ ((walls q).image Prod.fst)
  simp only [h,Fintype.card_fin] at p
  refine ⟨p, fun he j => ?_⟩
  have a : (walls q).image Prod.fst = univ := eq_univ_of_card _ (by simpa [h] using he)
  have hj : j ∈ (walls q).image Prod.fst := by rw [a]; exact mem_univ j
  obtain ⟨⟨d,t⟩,hd,hj⟩ := mem_image.mp hj
  change d = j at hj
  subst d
  cases t
  · exact Or.inl (by simpa [walls,touches] using hd)
  · exact Or.inr (by simpa [walls,touches] using hd)

theorem corner_count {k : ℕ} (q : Fin k → Cube)
    (hn : ∀ i, (q i).inside) (hu : ∀ x, unit x → ∃! i, (q i).contains x) :
    (univ.filter (fun i => atCorner (q i))).card ≤ 8 := by
  let s := univ.filter (fun i => atCorner (q i))
  have inj : Set.InjOn (fun i => corner (q i)) (s : Set (Fin k)) := by
    intro i hi j hj h
    have ci : atCorner (q i) := (mem_filter.mp hi).2
    have cj : atCorner (q j) := (mem_filter.mp hj).2
    let p : Pt := fun d => max ((q i).origin d) ((q j).origin d)
    have bound (l : Fin k) (d : Fin 3) : (q l).origin d < 1 :=
      (lt_add_of_pos_right _ (hn l).1).trans_le ((hn l).2 d).2
    have hp : unit p := fun d => ⟨(((hn i).2 d).1.trans (le_max_left _ _)),
      max_lt (bound i d) (bound j d)⟩
    have common (d : Fin 3) : (q i).origin d = 0 ↔ (q j).origin d = 0 := by
      have c : corner (q i) d = corner (q j) d := congrFun h d
      simpa [corner] using c
    apply (hu p hp).unique
    · intro d
      refine ⟨le_max_left _ _, ?_⟩
      rcases ci d with h0|h1
      · simpa [p, h0, (common d).mp h0] using (hn i).1
      · rw [h1]
        exact (hp d).2
    · intro d
      refine ⟨le_max_right _ _, ?_⟩
      rcases cj d with h0|h1
      · simpa [p, h0, (common d).mpr h0] using (hn j).1
      · rw [h1]
        exact (hp d).2
  have hc := card_le_univ (s.image (fun i => corner (q i)))
  rw [card_image_of_injOn inj] at hc
  simpa [Fintype.card_fun] using hc

theorem tile_payment (q : Cube) (hs : q.side < 1) :
    ∑ w, payment q w ≤ 2 + if atCorner q then 1 else 0 := by
  obtain ⟨p,h⟩ := wall_bound q hs
  unfold payment
  rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul]
  by_cases a : (walls q).card = 1
  · rw [if_pos a, a]
    omega
  rw [if_neg a, mul_one]
  by_cases b : atCorner q
  · rw [if_pos b]
    omega
  rw [if_neg b]
  have u : (walls q).card ≠ 3 := fun eq => b (h eq)
  omega

theorem cheap_wall {k : ℕ} (q : Fin k → Cube) (hk : 2 ≤ k) (hm : k ≤ 47)
    (hn : ∀ i, (q i).inside)
    (hu : ∀ x, unit x → ∃! i, (q i).contains x) :
    ∃ w, ∑ i, payment (q i) w ≤ 17 := by
  have total : ∑ w, ∑ i, payment (q i) w ≤ 2*k + 8 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ i, (2 + if atCorner (q i) then 1 else 0) :=
        sum_le_sum fun i _ => tile_payment _ (not_full q hk hn hu i)
      _ ≤ 2*k + 8 := by
        rw [sum_add_distrib, ← sum_filter]
        have h := corner_count q hn hu
        simp only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin]
        omega
  by_contra! h
  have h' : ∑ _w : Wall, 18 ≤ ∑ w, ∑ i, payment (q i) w :=
    sum_le_sum fun w _ => h w
  have hc : Fintype.card Wall = 6 := by simp [Wall]
  simp only [sum_const, smul_eq_mul, card_univ, hc] at h'
  omega

end
end Meier
