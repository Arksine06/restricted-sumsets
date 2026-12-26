module

public import Restricted.SpectrumWedge

@[expose] public section
/-!
# Annihilators for arithmetic progression models

For nonzero step the roots are distinct, and every restricted index sum
lies in one interval. At step zero use the repeated-root shift directly.
-/

namespace Restricted.Spectrum
open Finset Polynomial Module Function Recovery Wedge exteriorPower
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem act_eq_aeval (f : K[X]) (Z : End K V) (v : V) :
    act f Z v = aeval Z f v := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  simp only [act, LinearMap.smul_apply]

theorem equation_of_annihilator {W : ℕ} {f : K[X]} {Z : End K V}
    (hm : f.Monic) (hd : f.natDegree = W+1) (hz : aeval Z f = 0) (v : V) :
    ∃ b, evalMonic Z b v W = 0 := by
  refine ⟨fun i => f.coeff (W+1-i), ?_⟩
  rw [← act_monic f hm W hd, act_eq_aeval, hz, LinearMap.zero_apply]

theorem step_injective {n W : ℕ} (a d : K) (hd : d ≠ 0)
    (hn : n ≤ W) (hK : Good K W) :
    Injective (fun i : Fin n => a+i.val*d) := by
  have aux (i j : Fin n) (hlt : i.val < j.val) : (i.val : K) ≠ j.val := by
    intro e
    apply hK (j.val-i.val) (by omega) (by omega)
    rw [Nat.cast_sub hlt.le, e, sub_self]
  intro i j he
  have hh : (i.val : K) = j.val := mul_right_cancel₀ hd (add_left_cancel he)
  exact Fin.ext (le_antisymm (le_of_not_gt fun h => aux j i h hh.symm)
    (le_of_not_gt fun h => aux i j h hh))

def intervalPoly (k l : ℕ) (a d : K) : K[X] :=
  ∏ j ∈ range (k*l+1), (X - C (k*a + (tri k+j : ℕ)*d))

theorem interval_root {k l : ℕ} (a d : K) (t : Fin k → Fin (k+l)) (ht : Injective t) :
    (intervalPoly k l a d).eval (∑ i, (a + (t i).val*d)) = 0 := by
  obtain ⟨lo,hi⟩ := index_window t ht
  unfold intervalPoly
  rw [eval_prod]
  refine prod_eq_zero (mem_range.mpr (by omega :
    (∑ i, (t i).val)-tri k < k*l+1)) ?_
  rw [eval_sub, eval_X, eval_C, Nat.add_sub_of_le lo, sum_add_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum,
      sub_self]

theorem interval_annihilates {k l : ℕ} {M : End K V} (a d : K)
    (B : Basis (Fin (k+l)) K V)
    (hB : ∀ i : Fin (k+l), M (B i) = (a+i.val*d) • B i) :
    aeval (rho k M) (intervalPoly k l a d) = 0 := by
  apply (B.exteriorPower k).ext
  intro s
  let t := Set.powersetCard.ofFinEmbEquiv.symm s
  have he : rho k M (ιMulti K k (B ∘ t)) =
      (∑ i, (a + (t i).val*d)) • ιMulti K k (B ∘ t) :=
    eigen_wedge (fun i => hB (t i))
  rw [basis_apply, ιMulti_family, ← act_eq_aeval, act_eigen _ he,
      interval_root a d _ t.injective, zero_smul, LinearMap.zero_apply]

theorem model {k l : ℕ} {M : End K (Fin (k+l) → K)}
    (a d : K) (hKW : k+l ≤ k*l) (hK : Good K (k*l))
    (hm : Monomial (fun i : Fin (k+l) => a+i.val*d) M)
    (v : ⋀[K]^k (Fin (k+l) → K)) :
    ∃ b, evalMonic (rho k M) b v (k*l) = 0 := by
  by_cases hd : d = 0
  · subst d
    simp only [mul_zero, add_zero] at hm
    obtain ⟨B,hB⟩ := constant_basis a hm
    apply equation_of_annihilator ((monic_X_sub_C (k • a)).pow (k*l+1))
      (by rw [natDegree_pow, natDegree_X_sub_C, mul_one])
    rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    exact shifted_nilpotent k l a B hB
  · obtain ⟨B,hB⟩ := distinct_basis (step_injective a d hd hKW hK) hm
    exact equation_of_annihilator
      (monic_prod_X_sub_C (fun j : ℕ => k*a+(tri k+j : ℕ)*d) (range (k*l+1)))
      (by simp only [natDegree_finsetProd_X_sub_C_eq_card, card_range])
      (interval_annihilates a d B hB) v

end
end Restricted.Spectrum
