module

public import Restricted.StringData

@[expose] public section
/-! Reverse the chain with the weights of the lowering operator. -/
namespace Restricted.Wedge
open Finset Function Module exteriorPower Recovery
noncomputable section
variable (K : Type*) [Field K] (n : ℕ)

def factor : ℕ → K
  | 0 => 1
  | i+1 => ((i+1 : ℕ) : K) * (n - ((i+1 : ℕ) : K)) * factor i

theorem factor_ne {W : ℕ} (hn : n ≤ W+1) (hg : Good K W) {i : ℕ} (hi : i < n) :
    factor K n i ≠ 0 := by
  induction i with
  | zero => rw [factor]; exact one_ne_zero
  | succ i ih =>
    rw [factor]
    apply mul_ne_zero _ (ih (by omega))
    refine mul_ne_zero (hg _ (by omega) (by omega)) ?_
    rw [← Nat.cast_sub (by omega : i+1 ≤ n)]
    exact hg _ (by omega) (by omega)

def revEnd : End K (Space K n) :=
  (Pi.basisFun K (Fin n)).constr K (fun i => factor K n i.val • vec K n (n-1-i.val))

def revBack : End K (Space K n) :=
  (Pi.basisFun K (Fin n)).constr K (fun i =>
    (factor K n (n-1-i.val))⁻¹ • vec K n (n-1-i.val))

theorem revEnd_vec {i : ℕ} (h : i < n) :
    revEnd K n (vec K n i) = factor K n i • vec K n (n-1-i) := by
  conv_lhs => rw [revEnd,vec_lt K n h,Basis.constr_basis]

theorem revBack_vec {i : ℕ} (h : i < n) :
    revBack K n (vec K n i) = (factor K n (n-1-i))⁻¹ • vec K n (n-1-i) := by
  conv_lhs => rw [revBack,vec_lt K n h,Basis.constr_basis]

theorem rev_injective {W : ℕ} (hn : n ≤ W+1) (hg : Good K W) (k : ℕ) :
    Function.Injective (exteriorPower.map k (revEnd K n)) := by
  refine exteriorPower.map_injective (revBack K n) ?_
  apply end_ext
  intro i hi
  rw [LinearMap.comp_apply,revEnd_vec _ _ hi,map_smul,
    revBack_vec K n (by omega : n-1-i < n), show n-1-(n-1-i) = i by omega,
    smul_smul,mul_inv_cancel₀ (factor_ne K n hn hg hi), one_smul, LinearMap.id_apply]

theorem rev_F : revEnd K n * F K n = J K n * revEnd K n := by
  apply end_ext
  intro i hi
  rw [mul_apply_eq_comp,mul_apply_eq_comp,F_vec K n hi, map_smul, revEnd_vec _ _ hi, map_smul,J_vec]
  cases i with
  | zero =>
    rw [show n-1-0+1 = n by omega, vec_ge K n le_rfl]
    simp
  | succ i =>
    rw [Nat.add_sub_cancel, revEnd_vec K n (by omega : i < n), smul_smul,
      show n-1-(i+1)+1 = n-1-i by omega, factor]

theorem rev_F_pow (s : ℕ) : revEnd K n * F K n ^ s = J K n ^ s * revEnd K n := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, rev_F, ← mul_assoc, pow_succ]

theorem intertwine {V : Type*} [AddCommGroup V] [Module K V] (k : ℕ)
    (T R S : End K V) (h : T*R = S*T) (v : ⋀[K]^k V) :
    exteriorPower.map k T (rho k R v) = rho k S (exteriorPower.map k T v) := by
  suffices he : exteriorPower.map k T * rho k R = rho k S * exteriorPower.map k T from
    DFunLike.congr_fun he v
  apply lift_ext
  intro x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,map_apply_ιMulti,rho_apply,rho_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  have ht : T (R (x i)) = S (T (x i)) := DFunLike.congr_fun h _
  rw [map_apply_ιMulti,comp_update,ht]
  rfl

theorem mapped_pure {k : ℕ} (f : Fin k → ℕ) (hb : ∀ i, f i < n) :
    exteriorPower.map k (revEnd K n) (pureV K n f) =
      (∏ i, factor K n (f i)) • pureV K n (fun i => n-1-f i) := by
  rw [pureV,map_apply_ιMulti]
  have he : revEnd K n ∘ (vec K n ∘ f) =
      (fun i => factor K n (f i) • vec K n (n-1-f i)) :=
    funext fun i => revEnd_vec K n (hb i)
  rw [he]
  exact (ιMulti K k).map_smul_univ (fun i => factor K n (f i)) (fun i => vec K n (n-1-f i))

end
end Restricted.Wedge
