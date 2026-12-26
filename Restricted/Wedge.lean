module

public import Restricted.Derive
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

@[expose] public section
/-! Additive action on the exterior power, defined by its universal property. -/
namespace Restricted.Wedge
open Finset Function Module exteriorPower
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def rho (k : ℕ) : End K V →ₗ[K] End K (⋀[K]^k V) :=
  (alternatingMapLinearEquiv.toLinearMap).comp (derivative (ιMulti K k))

theorem rho_apply (k : ℕ) (M : End K V) (x : Fin k → V) :
    rho k M (ιMulti K k x) = ∑ i, ιMulti K k (update x i (M (x i))) :=
  alternatingMapLinearEquiv_apply_ιMulti (derivative (ιMulti K k) M) x

theorem lift_ext {N : Type*} [AddCommGroup N] [Module K N] {k : ℕ}
    {M R : (⋀[K]^k V) →ₗ[K] N}
    (h : ∀ x : Fin k → V, M (ιMulti K k x) = R (ιMulti K k x)) : M = R := by
  apply exteriorPower.linearMap_ext
  ext x
  exact h x

theorem rho_comm (k : ℕ) (M R : End K V) :
    rho k (M*R - R*M) = rho k M * rho k R - rho k R * rho k M := by
  apply lift_ext
  intro x
  simp only [map_sub, LinearMap.sub_apply, mul_apply_eq_comp, rho_apply, map_sum]
  conv_rhs => rhs; rw [sum_comm]
  change (∑ i, ιMulti K k (subAt (M*R) x i)) - (∑ i, ιMulti K k (subAt (R*M) x i)) =
    (∑ i, ∑ j, ιMulti K k (subAt M (subAt R x i) j)) -
      ∑ i, ∑ j, ιMulti K k (subAt R (subAt M x j) i)
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ i), subAt_same, subAt_same]
  intro j _ hj
  rw [subAt_comm _ _ x i j hj.symm, sub_self]

end
end Restricted.Wedge
