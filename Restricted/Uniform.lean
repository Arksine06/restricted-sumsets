module

public import Restricted.UniformEven
public import Restricted.UniformOdd

@[expose] public section
/-!
The paired-difference functional for all weights s ≥ 8. Each successive
pair uses the two largest remaining noncentral exponents. In weighted
coordinates each pair may be scaled by the inverse of the factorial of
their sum. The recurrence uses descending order on the noncentral labels
and reverses it in the final step.
-/

namespace Restricted.Uniform

theorem exists_good (K : Type*) [Field K] (t s q : ℕ) [CharP K q]
    (ht : 2 ≤ t) (hs : 8 ≤ s) (hts : 2*t+1 ≤ s) (hq : s < q)
    (h₂ : (2 : K) ≠ 0) : ∃ P : Coeff K (t+1), Good P s := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 => omega
    | 1 => omega
    | 2 => exact ⟨_,base₂_good K s q hs hq h₂⟩
    | 3 => exact ⟨_,base₃_good K s q hs hq h₂⟩
    | m+4 =>
      obtain ⟨P,hP⟩ := ih (m+2) (by omega) (by omega) (by omega)
      exact ⟨_,hP.prepend (by omega) h₂⟩

/-- The dual vanishes on every one-box image. Its value on the sole
admissible hook of an a by (s+1-a) rectangle is nonzero. -/
theorem exists_dual (K : Type*) [Field K] (a s q : ℕ) [CharP K q]
    (ha : 3 ≤ a) (hs : 8 ≤ s) (has : 2*a ≤ s+1) (hq : s < q) :
    Nonempty (Dual K a s) := by
  have h₂ : (2 : K) ≠ 0 := by
    have hn := (CharP.cast_eq_zero_iff K q 2)
    rw [Nat.cast_ofNat] at hn
    exact fun h => Nat.not_le.mpr (by omega : 2 < q) (Nat.le_of_dvd (by decide) (hn.mp h))
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨_,h⟩ := exists_good K t s q (by omega) hs (by omega) hq h₂
  exact h.toDual h₂

/-- The rectangle can be chosen inside any admissible k by l rectangle. -/
theorem large_dual (K : Type*) [Field K] (k l s q : ℕ) [CharP K q]
    (hk : 3 ≤ k) (hl : k ≤ l) (hs : 8 ≤ s) (hn : s < k+l)
    (hchar : k*l+1 < q) :
    ∃ a : ℕ, 3 ≤ a ∧ a ≤ k ∧ 2*a ≤ s+1 ∧ s+1-a ≤ l ∧ Nonempty (Dual K a s) := by
  let a := min k ((s+1)/2)
  have hkl := Nat.mul_le_mul_right l hk
  refine ⟨a,by omega,by omega,by omega,by omega,?_⟩
  exact exists_dual K a s q (by omega) hs (by omega) (by omega)

end Restricted.Uniform
