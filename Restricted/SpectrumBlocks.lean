module

public import Restricted.SpectrumCoordinates
public import Mathlib.Algebra.Polynomial.Eval.SMul

@[expose] public section
/-!
# Local polynomial chains

Given a split factorization with distinct labels, remove one primary factor.
Multiplying the resulting cofactor by successive powers of its missing linear
term produces one Jordan chain per label. The construction also allows
labels of multiplicity zero.
-/

namespace Restricted.Spectrum
open Polynomial Finset Module
noncomputable section

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {n : ℕ}
variable (a : ι → K) (m : ι → ℕ)

def cofactor (i : ι) : K[X] := ∏ b ∈ univ.erase i, (X - C (a b)) ^ m b

def chain (i : ι) (j : ℕ) : K[X] := cofactor a m i * (X - C (a i))^j

theorem monic_cofactor (i : ι) : (cofactor a m i).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _

theorem monic_chain (i : ι) (j : ℕ) : (chain a m i j).Monic :=
  (monic_cofactor a m i).mul ((monic_X_sub_C _).pow _)

theorem degree_chain (i : ι) (j : ℕ) :
    (chain a m i j).natDegree = (cofactor a m i).natDegree + j := by
  rw [chain, natDegree_mul (monic_cofactor a m i).ne_zero
    ((monic_X_sub_C _).pow _).ne_zero, natDegree_pow, natDegree_X_sub_C, mul_one]

theorem chain_complete (i : ι) :
    chain a m i (m i) = ∏ b, (X - C (a b)) ^ m b :=
  prod_erase_mul univ (fun b => (X - C (a b)) ^ m b) (mem_univ i)

theorem chain_step (i : ι) (j : ℕ) :
    chain a m i j * (X - C (a i)) = chain a m i (j+1) := by
  rw [chain, chain, pow_succ, mul_assoc]

variable {a m} {x : Fin n → K}

theorem cofactor_degree (h : p x = ∏ b, (X - C (a b)) ^ m b) (i : ι) :
    (cofactor a m i).natDegree + m i = n := by
  rw [← degree_chain, chain_complete, ← h, natDegree_p]

theorem chain_lt (h : p x = ∏ b, (X - C (a b)) ^ m b) (i : ι) (j : Fin (m i)) :
    (chain a m i j.val).natDegree < n := by
  rw [degree_chain, ← cofactor_degree h i]
  omega

theorem chain_action {M : End K (Fin n → K)} (hm : Monomial x M)
    (h : p x = ∏ b, (X - C (a b)) ^ m b) (i : ι) (j : Fin (m i)) :
    M (vec n (chain a m i j.val)) = a i • vec n (chain a m i j.val) +
      if h' : j.val+1 < m i then vec n (chain a m i (⟨j.val+1,h'⟩ : Fin (m i)).val) else 0 := by
  rw [hm.step _ (a i), chain_step]
  have hd := cofactor_degree h i
  have hj := degree_chain a m i j.val
  split
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_smul, sub_zero]
  · rw [show j.val+1 = m i by omega, chain_complete, ← h,
        show n-1 = (chain a m i j.val).natDegree by omega,
        (monic_chain a m i j.val).coeff_natDegree, one_smul, sub_self]

omit [DecidableEq ι] in
theorem factor_sum (h : p x = ∏ b, (X - C (a b)) ^ m b) :
    ∑ b, m b = n := by
  have e := natDegree_p x
  rw [h, natDegree_prod_of_monic _ _ (fun b _ => (monic_X_sub_C _).pow _)] at e
  simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using e

end
end Restricted.Spectrum
