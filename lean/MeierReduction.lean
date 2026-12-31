import MeierConstructions

/-!
# A least exception contains no tiled proper subcube

The two partitions in the obstruction contain the proposed subcube and its
relative complement. The classification of irreducible cubings is separate.
-/

namespace Meier

noncomputable def zoom (Q : Cube) (x : Pt) : Pt :=
  fun j => Q.origin j + Q.side * x j

noncomputable def normalize (Q R : Cube) : Cube :=
  ⟨fun j => (R.origin j - Q.origin j) / Q.side, R.side / Q.side⟩

theorem normalized_mem (Q R : Cube) (hq : 0 < Q.side) (x : Pt) :
    (normalize Q R).contains x ↔ R.contains (zoom Q x) := by
  unfold Cube.contains
  apply forall_congr'
  intro j
  simp only [normalize, zoom, ← add_div, div_le_iff₀ hq, lt_div_iff₀ hq]
  rw [mul_comm (x j) Q.side]
  constructor <;> rintro ⟨h, g⟩ <;> constructor <;> linarith

theorem zoom_unit (Q : Cube) (hq : 0 < Q.side) (x : Pt) :
    Q.contains (zoom Q x) ↔ unit x := by
  unfold Cube.contains unit zoom
  apply forall_congr'
  intro j
  rw [le_add_iff_nonneg_right, add_lt_add_iff_left, mul_nonneg_iff_of_pos_left hq]
  have h : Q.side * x j < Q.side ↔ x j < 1 := by
    simpa only [mul_one] using (show Q.side * x j < Q.side * 1 ↔ x j < 1 from mul_lt_mul_iff_right₀ hq)
  rw [h]

theorem Partition.normalizeCube {k : ℕ} {Q : Cube} (h : Partition Q.contains k)
    (hq : 0 < Q.side) : Admissible k := by
  obtain ⟨f, hf, cf, uf⟩ := h
  apply Partition.unitCube
  refine ⟨fun i => normalize Q (f i), fun i => div_pos (hf i) hq, ?_, ?_⟩
  · intro x
    rw [← zoom_unit Q hq, cf]
    exact exists_congr fun i => (normalized_mem Q (f i) hq x).symm
  · exact fun x i j hi hj => uf _ _ _ ((normalized_mem _ _ hq x).mp hi)
      ((normalized_mem _ _ hq x).mp hj)

theorem contract {m : ℕ} {Q : Cube} (hQ : Q.inside)
    (h : Partition (fun p => unit p ∧ ¬Q.contains p) m) : Admissible (1+m) := by
  apply Partition.unitCube
  apply (Partition.one Q hQ.1).glue h
  · intro p
    constructor
    · intro hp
      by_cases hq : Q.contains p
      · exact Or.inl hq
      · exact Or.inr ⟨hp, hq⟩
    · rintro (hq|hg)
      · exact fun j => ⟨(hQ.2 j).1.trans (hq j).1, (hq j).2.trans_le (hQ.2 j).2⟩
      · exact hg.1
  · exact fun _ hq hg => hg.2 hq

theorem listed_add {r t : ℕ} (hr : listed r) (ht : listed t) (h : r+t ≤ 48) :
    listed (r+t-1) := by
  unfold listed at *
  omega

def NoBlock (k : ℕ) : Prop :=
  ∀ (Q : Cube) (r m : ℕ), Q.inside → 2 ≤ r → 1 ≤ m → k = r+m →
    Partition Q.contains r → Partition (fun p => unit p ∧ ¬Q.contains p) m → False

theorem least_unlisted_noBlock {k : ℕ} (hk : k ≤ 47) (hu : ¬listed k)
    (hmin : ∀ j < k, Admissible j → listed j) : NoBlock k := by
  intro Q r m hq hr hm hsum hin hout
  have g := hmin r (by omega) (hin.normalizeCube hq.1)
  have f := hmin (1+m) (by omega) (contract hq hout)
  have h := listed_add g f (by omega)
  rw [show r + (1+m) - 1 = k by omega] at h
  exact hu h

theorem reduction {k : ℕ} (hk : k ≤ 47) (ha : Admissible k) (hu : ¬listed k) :
    ∃ j ≤ k, 2 ≤ j ∧ Admissible j ∧ ¬listed j ∧ NoBlock j := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : ∀ j < k, Admissible j → listed j
    · have ge : 2 ≤ k := by
        by_contra! b
        have g : k = 0 ∨ k = 1 := by omega
        rcases g with rfl|rfl
        · obtain ⟨f, _, cf⟩ := ha
          obtain ⟨i, _⟩ := cf (fun _ => 0) (fun _ => ⟨le_rfl, zero_lt_one⟩)
          exact Fin.elim0 i
        · exact hu (.inl rfl)
      exact ⟨k, le_rfl, ge, ha, hu, least_unlisted_noBlock hk hu h⟩
    · push Not at h
      obtain ⟨j, hj, gj, uj⟩ := h
      obtain ⟨r, hr, p⟩ := ih j hj (by omega) gj uj
      exact ⟨r, by omega, p⟩

end Meier
