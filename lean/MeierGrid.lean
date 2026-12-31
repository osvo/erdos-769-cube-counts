import MeierCuts

/-!
# Grid constructions and replacement of a leaf

The product grid and a single replacement by another slicing tree are
certified at the level of integer dimensions. The geometric interpretation
of the resulting tree is supplied by `Cut.partition`.
-/

namespace Meier
namespace Cut

variable {a b c k : ℕ}

theorem repeatX (h : Cut a b c k) (n : ℕ) (hn : 0 < n) :
    Cut (n * a) b c (n * k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n = 0
    · subst n
      simpa only [Nat.zero_add, one_mul] using h
    · rw [Nat.succ_mul, Nat.succ_mul]
      exact (ih (by omega)).x h

theorem repeatY (h : Cut a b c k) (n : ℕ) (hn : 0 < n) :
    Cut a (n * b) c (n * k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n = 0
    · subst n
      simpa only [Nat.zero_add, one_mul] using h
    · rw [Nat.succ_mul, Nat.succ_mul]
      exact (ih (by omega)).y h

theorem repeatZ (h : Cut a b c k) (n : ℕ) (hn : 0 < n) :
    Cut a b (n * c) (n * k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n = 0
    · subst n
      simpa only [Nat.zero_add, one_mul] using h
    · rw [Nat.succ_mul, Nat.succ_mul]
      exact (ih (by omega)).z h

theorem grid (s r t u : ℕ) (hs : 0 < s := by decide) (hr : 0 < r := by decide)
    (ht : 0 < t := by decide) (hu : 0 < u := by decide) :
    Cut (r*s) (t*s) (u*s) (u * (t * (r * 1))) :=
  (((single hs).repeatX r hr).repeatY t ht).repeatZ u hu

theorem scale (h : Cut a b c k) {s : ℕ} (hs : 0 < s) :
    Cut (a*s) (b*s) (c*s) k := by
  induction h with
  | single ha => exact single (Nat.mul_pos ha hs)
  | x _ _ u v => rw [Nat.add_mul]; exact u.x v
  | y _ _ u v => rw [Nat.add_mul]; exact u.y v
  | z _ _ u v => rw [Nat.add_mul]; exact u.z v

theorem graft (h : Cut a b c k) {s n : ℕ} (hs : 0 < s)
    (g : Cut s s s (n+1)) : Cut (a*s) (b*s) (c*s) (k+n) := by
  induction h with
  | @single a ha =>
    rw [Nat.mul_comm a s, Nat.add_comm 1 n]
    exact g.scale ha
  | @x a b c d k l p q u v =>
    rw [Nat.add_mul, show k + l + n = k + n + l by omega]
    exact u.x (q.scale hs)
  | @y a b c d k l p q u v =>
    rw [Nat.add_mul, show k + l + n = k + n + l by omega]
    exact u.y (q.scale hs)
  | @z a b c d k l p q u v =>
    rw [Nat.add_mul, show k + l + n = k + n + l by omega]
    exact u.z (q.scale hs)

end Cut

theorem Realizes.more {k n : ℕ} (h : Realizes k) (g : Realizes (n+1)) :
    Realizes (k+n) := by
  obtain ⟨a, ha, f⟩ := h
  obtain ⟨b, hb, t⟩ := g
  exact ⟨_, Nat.mul_pos ha hb, f.graft hb t⟩

theorem Realizes.seven {k : ℕ} (h : Realizes k) : Realizes (k+7) :=
  h.more ⟨2, by decide, Cut.grid 1 2 2 2⟩

end Meier
