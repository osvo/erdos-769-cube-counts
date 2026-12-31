import MeierTile

/-! Integer slicing trees and their realization by half-open cubes. -/
namespace Meier

def seg (a s p : ℝ) : Prop := a ≤ p ∧ p < a+s

def brick (x y z a b c : ℝ) (p : Pt) : Prop :=
  seg x a (p 0) ∧ seg y b (p 1) ∧ seg z c (p 2)

theorem seg_split (x a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    seg x (a+b) t ↔ seg x a t ∨ seg (x+a) b t := by
  unfold seg
  constructor
  · rintro ⟨hx, ht⟩
    rcases lt_or_ge t (x+a) with h|h
    · exact .inl ⟨hx, h⟩
    · exact .inr ⟨h, by linarith⟩
  · rintro (⟨hl, hr⟩|⟨hl, hr⟩) <;> constructor <;> linarith

theorem seg_disjoint {x a b t : ℝ} (h : seg x a t) (g : seg (x+a) b t) : False :=
  (not_lt.mpr g.1) h.2

theorem cubeBrick (x y z t : ℝ) (ht : 0 < t) :
    Partition (brick x y z t t t) 1 := by
  let q : Cube := ⟨fun j => if j = 0 then x else if j = 1 then y else z, t⟩
  apply (Partition.one q ht).replace
  intro p
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨u, v, w⟩ j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl|rfl|rfl
    · exact u
    · exact v
    · exact w

/-- Only slicing constructions are needed for the existence direction. -/
inductive Cut : ℕ → ℕ → ℕ → ℕ → Prop where
  | single {a : ℕ} (ha : 0 < a) : Cut a a a 1
  | x {a b c d k l} : Cut a b c k → Cut d b c l → Cut (a+d) b c (k+l)
  | y {a b c d k l} : Cut a b c k → Cut a d c l → Cut a (b+d) c (k+l)
  | z {a b c d k l} : Cut a b c k → Cut a b d l → Cut a b (c+d) (k+l)

theorem Cut.partition {a b c k : ℕ} (T : Cut a b c k)
    (s : ℝ) (hs : 0 < s) (x y z : ℝ) :
    Partition (brick x y z (s*a) (s*b) (s*c)) k := by
  have split (u : ℝ) (m n : ℕ) (t : ℝ) :
      seg u (s*((m+n : ℕ) : ℝ)) t ↔ seg u (s*m) t ∨ seg (u+s*m) (s*n) t := by
    rw [Nat.cast_add, mul_add]
    exact seg_split _ _ _ _ (mul_nonneg hs.le (Nat.cast_nonneg _))
      (mul_nonneg hs.le (Nat.cast_nonneg _))
  induction T generalizing x y z with
  | @single a ha => exact cubeBrick x y z _ (mul_pos hs (Nat.cast_pos.mpr ha))
  | @x a b c d k l _ _ ih jh =>
    apply (ih x y z).glue (jh (x+s*a) y z)
    · intro p
      unfold brick
      rw [split, or_and_right]
    · exact fun _ h g => seg_disjoint h.1 g.1
  | @y a b c d k l _ _ ih jh =>
    apply (ih x y z).glue (jh x (y+s*b) z)
    · intro p
      unfold brick
      rw [split, or_and_right, and_or_left]
    · exact fun _ h g => seg_disjoint h.2.1 g.2.1
  | @z a b c d k l _ _ ih jh =>
    apply (ih x y z).glue (jh x y (z+s*c))
    · intro p
      unfold brick
      rw [split, and_or_left, and_or_left]
    · exact fun _ h g => seg_disjoint h.2.2 g.2.2

def Realizes (k : ℕ) : Prop := ∃ a, 0 < a ∧ Cut a a a k

theorem Realizes.admissible {k : ℕ} (h : Realizes k) : Admissible k := by
  obtain ⟨a, ha, t⟩ := h
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have p := t.partition (a : ℝ)⁻¹ (inv_pos.mpr ha') 0 0 0
  rw [inv_mul_cancel₀ ha'.ne'] at p
  apply Partition.unitCube
  apply p.replace
  intro q
  simp only [brick, seg, zero_add, unit]
  constructor
  · rintro ⟨u, v, w⟩ j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl|rfl|rfl
    · exact u
    · exact v
    · exact w
  · exact fun g => ⟨g 0, g 1, g 2⟩

end Meier
