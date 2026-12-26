module

public import Restricted.PairEntryBase

@[expose] public section
/-!
# A two-entry Pascal recurrence

Only factorials strictly below the characteristic enter. The identity
includes the two cases in which one of the predecessors is missing.
-/

namespace Restricted.PairEntry
noncomputable section

variable (K : Type*) [Field K] {q : ℕ} [CharP K q]

theorem factorial_unit {r : ℕ} (h : r < q) :
    (Nat.factorial r : K) ≠ 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    exact fun e => (Nat.not_le.mpr h)
      (Nat.le_of_dvd (Nat.succ_pos r) ((CharP.cast_eq_zero_iff K q _).mp e))

omit [CharP K q] in
theorem H_flip (t i j : ℕ) : H K t j i = - H K t i j := by
  rw [H, H, mul_comm (Nat.factorial j : K), ← neg_div, ← mul_neg, neg_sub]

theorem H_scale {i j : ℕ} (t : ℕ) (hi : i < q) (hj : j < q) :
    H K t i j * ((Nat.factorial i : K) * (Nat.factorial j : K)) =
      (Nat.factorial t : K) * ((j : K)-i) :=
  div_mul_cancel₀ _ (mul_ne_zero (factorial_unit K hi) (factorial_unit K hj))

private theorem H_left {i j : ℕ} (t : ℕ) (hi : i < q) (hj : j < q) :
    (if 0 < i then H K t (i-1) j else 0) *
      ((Nat.factorial i : K) * (Nat.factorial j : K)) =
      i * (Nat.factorial t : K) * ((j : K)-i+1) := by
  cases i with
  | zero => simp
  | succ i =>
    rw [ite_eq_left (Nat.succ_pos i), Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul,
      mul_assoc ((i+1 : ℕ) : K), mul_left_comm, H_scale K t (by omega) hj, Nat.cast_succ]
    ring

private theorem H_right {i j : ℕ} (t : ℕ) (hi : i < q) (hj : j < q) :
    (if 0 < j then H K t i (j-1) else 0) *
      ((Nat.factorial i : K) * (Nat.factorial j : K)) =
      j * (Nat.factorial t : K) * ((j : K)-i-1) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [ite_eq_left (Nat.succ_pos j), Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul,
      mul_left_comm (Nat.factorial i : K), mul_left_comm, H_scale K t hi (by omega),
      Nat.cast_succ]
    ring

theorem H_step {i j t : ℕ} (h : i+j=t+2) (hi : i < q) (hj : j < q) :
    H K (t+1) i j = (if 0 < i then H K t (i-1) j else 0) +
      (if 0 < j then H K t i (j-1) else 0) := by
  apply mul_right_cancel₀ (mul_ne_zero (factorial_unit K hi) (factorial_unit K hj))
  rw [H_scale K _ hi hj, add_mul, H_left K t hi hj, H_right K t hi hj,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have e := congrArg (fun z : ℕ => (z : K)) h
  simp only [Nat.cast_add, Nat.cast_ofNat] at e
  linear_combination ((i : K)-j)*(Nat.factorial t : K) * e

end
end Restricted.PairEntry
