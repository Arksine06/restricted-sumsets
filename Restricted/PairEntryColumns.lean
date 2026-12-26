module

public import Restricted.PairEntryDual
public import Restricted.PairEntryPascal

@[expose] public section
/-!
# Ordinary column and one wrapped contribution

The recurrence for a wrapped coordinate has an extra source on the row
n-d. At that row the source is exactly the missing Pascal predecessor.
-/

namespace Restricted.PairEntry
noncomputable section
open Module Wedge Recovery

variable (K : Type*) [Field K] {q : ℕ} [CharP K q]
variable {n i j d t : ℕ}

theorem power_coord (hchar : n < q) (hi : i < n) (hj : j < n) (ht : i+j=t+1) :
    coord K n i j ((rho 2 (J K n)^t) (botV K n 2)) = H K t i j := by
  induction t generalizing i j with
  | zero =>
    rw [pow_zero, one_apply_eq_self, coord_bot K n hi hj]
    rcases (show (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [H]
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, coord_shift K n hi hj, H_step K ht
      (hi.trans hchar) (hj.trans hchar)]
    apply congrArg₂ (· + ·)
    · split
      · exact ih (by omega) hj (by omega)
      · rfl
    · split
      · exact ih hi (by omega) (by omega)
      · rfl

/-- The term coming from wrapping the first coordinate. -/
def contribution (n d t i j : ℕ) : K :=
  if n-d ≤ i then H K (t+1) (i+d) j else 0

theorem contribution_step (hchar : 2*n-2 < q) (hn : 5 ≤ n)
    (hd : 3 ≤ d) (hdn : d ≤ n)
    (ht : i+j+d=t+3) (hb : t+3 ≤ 2*n-2) :
    contribution K n d (t+1) i j =
      (if 0 < i then contribution K n d t (i-1) j else 0) +
      (if 0 < j then contribution K n d t i (j-1) else 0) +
      (if i=n-d then H K (t+1) (n-1) j else 0) := by
  unfold contribution
  rcases lt_trichotomy i (n-d) with h|h|h
  · simp only [ite_eq_right (not_le.mpr h), ite_eq_right (by omega : ¬n-d ≤ i-1), ite_eq_right h.ne,
      ite_self, add_zero]
  · have e : (if 0 < i then (if n-d ≤ i-1 then H K (t+1) (i-1+d) j else 0) else 0) =
        0 := by
      split
      · rw [ite_eq_right (by omega : ¬n-d ≤ i-1)]
      · rfl
    rw [ite_eq_left h.ge, e, zero_add, ite_eq_left h, H_step K (by omega : i+d+j=t+1+2)
      (by omega : i+d < q) (by omega : j < q), ite_eq_left (by omega : 0 < i+d),
      show i+d-1 = n-1 by omega, add_comm, ite_eq_left h.ge]
  · rw [ite_eq_left h.le, ite_eq_left (by omega : 0 < i), ite_eq_left (by omega : n-d ≤ i-1),
      ite_eq_right h.ne', add_zero, H_step K (by omega : i+d+j=t+1+2)
        (by omega : i+d < q) (by omega : j < q), ite_eq_left (by omega : 0 < i+d),
      show i+d-1 = i-1+d by omega, ite_eq_left h.le]

omit [CharP K q] in
theorem contribution_final (hi : i < n) (hj : j < n)
    (hs : i+j+d = 2*n-2) :
    contribution K n d (2*(n-2)) i j = H K (2*(n-2)+1) (i+d) j := by
  unfold contribution
  split
  · rfl
  · rw [show i+d = j by omega]
    simp [H]

end
end Restricted.PairEntry
