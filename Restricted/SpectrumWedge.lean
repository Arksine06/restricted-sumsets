module

public import Restricted.SpectrumWindow
public import Restricted.Wedge
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

@[expose] public section
/-!
# Exterior powers of a shift and of a diagonalizable operator
-/

namespace Restricted.Spectrum
open Finset Module Function Recovery Wedge exteriorPower
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {n k l : ℕ} {M : End K V}

theorem shift_apply (B : Basis (Fin n) K V)
    (hM : ∀ i : Fin n, M (B i) =
      if h : i.val+1 < n then B ⟨i.val+1,h⟩ else 0)
    (t : Fin k → Fin n) :
    rho k M (ιMulti K k (B ∘ t)) =
      ∑ j, if h : (t j).val+1 < n then
        ιMulti K k (B ∘ update t j (⟨(t j).val+1,h⟩ : Fin n)) else 0 := by
  rw [rho_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [comp_apply, hM]
  split
  · rw [comp_update]
  · exact (ιMulti K k).map_update_zero _ _

/-- After enough shifts the total index sum exceeds the window.
    A repeated index already annihilates the wedge. -/
theorem shift_vanishes (B : Basis (Fin (k+l)) K V)
    (hM : ∀ i : Fin (k+l), M (B i) =
      if h : i.val+1 < k+l then B ⟨i.val+1,h⟩ else 0)
    (r : ℕ) (t : Fin k → Fin (k+l))
    (h : tri k + k*l < (∑ i, (t i).val) + r) :
    ((rho k M)^r) (ιMulti K k (B ∘ t)) = 0 := by
  induction r generalizing t with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    by_cases ht : Injective t
    · exact False.elim ((index_window t ht).2.not_gt (by simpa using h))
    · obtain ⟨i,j,he,hne⟩ := not_injective_iff.mp ht
      exact (ιMulti K k).map_eq_zero_of_eq _ (congrArg B he) hne
  | succ r ih =>
    rw [pow_succ, mul_apply_eq_comp, shift_apply B hM, map_sum]
    refine sum_eq_zero fun j _ => ?_
    split
    · apply ih
      rw [index_increment]
      omega
    · exact map_zero _

theorem shift_nilpotent (k l : ℕ) (B : Basis (Fin (k+l)) K V)
    (hM : ∀ i : Fin (k+l), M (B i) =
      if h : i.val+1 < k+l then B ⟨i.val+1,h⟩ else 0) :
    (rho k M)^(k*l+1) = 0 := by
  apply (B.exteriorPower k).ext
  intro s
  rw [basis_apply, ιMulti_family, LinearMap.zero_apply]
  apply shift_vanishes B hM
  have ht := (index_window _ (Set.powersetCard.ofFinEmbEquiv.symm s).injective).1
  omega

theorem eigen_wedge {t : Fin k → V} {μ : Fin k → K}
    (h : ∀ i, M (t i) = μ i • t i) :
    rho k M (ιMulti K k t) = (∑ i, μ i) • ιMulti K k t := by
  rw [rho_apply, Finset.sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [h, (ιMulti K k).map_update_smul, update_eq_self]

theorem rho_scalar (k : ℕ) (a : K) :
    rho k (a • (1 : End K V)) = (k • a) • 1 := by
  apply lift_ext
  intro t
  have e : ∀ i, (a • (1 : End K V)) (t i) = a • t i := by simp
  rw [eigen_wedge (μ := fun _ => a) e, sum_const, card_univ, Fintype.card_fin,
    LinearMap.smul_apply, one_apply_eq_self]

theorem shifted_nilpotent (k l : ℕ) (a : K) (B : Basis (Fin (k+l)) K V)
    (hM : ∀ i : Fin (k+l), M (B i) = a • B i +
      if h : i.val+1 < k+l then B ⟨i.val+1,h⟩ else 0) :
    (rho k M - (k • a) • 1)^(k*l+1) = 0 := by
  rw [← rho_scalar, ← map_sub (rho k) M (a • 1)]
  apply shift_nilpotent k l B
  intro i
  rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hM, add_sub_cancel_left]

theorem spectral {F : Type*} [Field F] [DecidableEq F] {D : End K (Fin n → K)}
    (ι : F →+* K) (x : ℕ → F) (hi : Set.InjOn x (range n))
    (hm : Monomial (fun i : Fin n => ι (x i.val)) D)
    (k : ℕ) (v : ⋀[K]^k (Fin n → K)) :
    Spectral ι (sums k ((range n).image x)) (rho k D) v := by
  have hxi : Injective (fun i : Fin n => ι (x i.val)) := by
    intro i j h
    exact Fin.ext (hi (mem_range.mpr i.isLt) (mem_range.mpr j.isLt) (ι.injective h))
  obtain ⟨B,hB⟩ := distinct_basis hxi hm
  let t := fun s : Set.powersetCard (Fin n) k => Set.powersetCard.ofFinEmbEquiv.symm s
  refine spectral_of_basis ι _ _ (B.exteriorPower k)
    (fun s => ∑ i, x (t s i).val) (fun s => tuple_sum x hi _ (t s).injective) ?_ v
  intro s
  rw [basis_apply, ιMulti_family, map_sum]
  exact eigen_wedge (fun i => hB (t s i))

end
end Restricted.Spectrum
