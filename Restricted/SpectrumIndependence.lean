module

public import Restricted.SpectrumBlocks

@[expose] public section
/-!
# Independence of local chains

Separate the polynomial blocks by pairwise coprimality. Within each
block a translation identifies its coefficients with ordinary monomial
coefficients. This proves independence without assuming a Jordan theorem.
-/

namespace Restricted.Spectrum
open Polynomial Finset Module
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

private theorem shifted_coefficients {r : ℕ} (a : K) (c : Fin r → K)
    (h : ∑ j, c j • (X - C a)^j.val = 0) (i : Fin r) : c i = 0 := by
  have e := congrArg (fun f : K[X] => f.comp (X+C a)) h
  simp only [Polynomial.sum_comp, smul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right,
    zero_comp] at e
  have e' := congrArg (fun f : K[X] => f.coeff i.val) e
  simpa [AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow, ← Fin.ext_iff] using e'

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → K} {m : ι → ℕ}
variable {x : Fin n → K}

private theorem separate_blocks (h : p x = ∏ b, (X - C (a b)) ^ m b)
    (ha : Function.Injective a) (F : ι → K[X])
    (hd : ∀ i, (F i).natDegree < n) (hv : ∀ i, cofactor a m i ∣ F i)
    (hz : ∑ i, F i = 0) (i : ι) : F i = 0 := by
  have other (b j : ι) (hne : b ≠ j) : (X - C (a b)) ^ m b ∣ F j :=
    dvd_trans (dvd_prod_of_mem (fun k => (X - C (a k)) ^ m k)
      (show b ∈ univ.erase j from mem_erase.mpr ⟨hne,mem_univ b⟩)) (hv j)
  have all_dvd : p x ∣ F i := by
    rw [h]
    refine prod_dvd_of_coprime (fun _ _ _ _ hne => (pairwise_coprime_X_sub_C ha hne).pow)
      (fun b _ => ?_)
    by_cases hb : b = i
    · subst b
      have heq := add_sum_erase univ F (mem_univ i)
      rw [hz] at heq
      rw [eq_neg_of_add_eq_zero_left heq]
      exact dvd_neg.mpr (dvd_sum fun j hj => other i j (mem_erase.mp hj).1.symm)
    · exact other b i hb
  by_contra hne
  have e := natDegree_le_of_dvd all_dvd hne
  rw [natDegree_p] at e
  exact (hd i).not_ge e

theorem chains_independent (h : p x = ∏ b, (X - C (a b)) ^ m b)
    (ha : Function.Injective a) :
    LinearIndependent K
      (fun z : Σ b : ι, Fin (m b) => vec n (chain a m z.1 z.2.val)) := by
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨i,j⟩
  have hn : 0 < n := Nat.zero_lt_of_lt (chain_lt h i j)
  let F (b : ι) := ∑ t : Fin (m b), c ⟨b,t⟩ • chain a m b t.val
  have hd (b : ι) : (F b).natDegree < n := by
    apply lt_of_le_of_lt _ (Nat.sub_lt hn Nat.one_pos)
    apply natDegree_sum_le_of_forall_le
    intro t _
    exact (natDegree_smul_le _ _).trans (Nat.le_sub_one_of_lt (chain_lt h b t))
  have hdiv (b : ι) : cofactor a m b ∣ F b := by
    apply dvd_sum
    intro t _
    rw [chain, ← mul_smul_comm]
    exact dvd_mul_right _ _
  have hzero : ∑ b, F b = 0 := by
    apply vec_eq_zero
    · apply lt_of_le_of_lt _ (Nat.sub_lt hn Nat.one_pos)
      exact natDegree_sum_le_of_forall_le _ _ fun b _ => Nat.le_sub_one_of_lt (hd b)
    · rw [Fintype.sum_sigma] at hc
      simpa only [map_sum, F, map_smul] using hc
  have hi := separate_blocks h ha F hd hdiv hzero i
  have hmul : cofactor a m i * (∑ t : Fin (m i), c ⟨i,t⟩ • (X - C (a i))^t.val) = 0 := by
    rw [Finset.mul_sum]
    simpa only [F, chain, mul_smul_comm] using hi
  exact shifted_coefficients (a i) (fun t => c ⟨i,t⟩)
    ((mul_eq_zero.mp hmul).resolve_left (monic_cofactor a m i).ne_zero) j

end
end Restricted.Spectrum
