module

public import Restricted.Tuples
public import Restricted.Recovery

@[expose] public section
/-!
Every matrix unit in the s-th upper diagonal has the same image under
the linearized power map. The coefficients of the lowering power are
computed by following a single basis vector through the successive steps.
-/
namespace Restricted.Wedge
open Finset Module
noncomputable section

structure DiagonalData (K : Type*) [Field K] (n k s : ℕ) where
  units : ℕ → End K (ExtSpace K n k)
  coeff : ℕ → K
  last : ℕ
  head : units 0 = rho k (wrap K n (s+1))
  adjacent : ∀ i : ℕ, i < last → Recovery.Related (rho k (J K n)) (units (i+1)) (units i)
  decomp : rho k (F K n ^ s) = ∑ i ∈ range (last+1), coeff i • units i
  commute : ∀ x, rho k (F K n ^ s) (rho k (F K n) x) = rho k (F K n) (rho k (F K n ^ s) x)
  shift : ∀ x, rho k (H K n) (rho k (F K n ^ s) x) =
    rho k (F K n ^ s) (rho k (H K n) x) - (2*(s : K)) • rho k (F K n ^ s) x

namespace DiagonalData

variable (K : Type*) [Field K] (n : ℕ)

/-- Scalar acquired by the j-th basis element after s lowering steps. -/
def weight : ℕ → ℕ → K
  | 0, _ => 1
  | s+1, j => weight s j * (↑(j-s : ℕ) * (n - ↑(j-s : ℕ)))

theorem weight_zero (s j : ℕ) (h : j < s) : weight K n s j = 0 := by
  cases s with
  | zero => omega
  | succ s => simp [weight, Nat.sub_eq_zero_of_le (by omega : j ≤ s)]

theorem on_vec (s j : ℕ) (hj : j < n) :
    (F K n ^ s) (vec K n j) = weight K n s j • vec K n (j-s) := by
  induction s with
  | zero => simp [weight]
  | succ s ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_smul,F_vec K n (by omega : j-s < n),smul_smul,
      weight, Nat.sub_sub]

/-- Units are numbered right to left, beginning at the companion correction. -/
def unitAt (s i : ℕ) := E K n (n-(s+1)-i) (n-1-i)

theorem decomposition (s : ℕ) (hs : s < n) :
    F K n ^ s = ∑ i ∈ range (n-(s+1)+1), weight K n s (n-1-i) • unitAt K n s i := by
  apply end_ext
  intro j hj
  rw [on_vec K n s j hj, LinearMap.sum_apply]
  by_cases hj' : j < s
  · rw [weight_zero K n s j hj',zero_smul]
    symm
    refine sum_eq_zero (fun i hi => ?_)
    have := mem_range.mp hi
    rw [LinearMap.smul_apply,unitAt,E_vec K n _ _ hj,ite_eq_right (by omega),smul_zero]
  · rw [sum_eq_single_of_mem (n-1-j) (mem_range.mpr (by omega))]
    · rw [LinearMap.smul_apply,unitAt,E_vec K n _ _ hj,
        show n-1-(n-1-j) = j by omega,ite_eq_left rfl,show n-(s+1)-(n-1-j) = j-s by omega]
    intro i hi hne
    have := mem_range.mp hi
    rw [LinearMap.smul_apply,unitAt,E_vec K n _ _ hj,ite_eq_right (by omega),smul_zero]

theorem shift_unit (a b : ℕ) (hb : b+1 < n) :
    J K n * E K n a (b+1) - E K n a (b+1) * J K n =
      E K n (a+1) (b+1) - E K n a b := by
  apply end_ext
  intro i hi
  have he : E K n a (b+1) (J K n (vec K n i)) = E K n a b (vec K n i) := by
    rw [J_vec,E_vec K n a b hi]
    by_cases h : i+1 < n
    · simp only [E_vec K n _ _ h,Nat.add_left_inj]
    rw [vec_ge K n (by omega : n ≤ i+1),map_zero,ite_eq_right (by omega)]
  rw [LinearMap.sub_apply,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,he,
    E_vec K n a (b+1) hi,E_vec K n (a+1) (b+1) hi]
  split
  · rw [J_vec]
  · rw [map_zero]

theorem neighbors (k s i : ℕ) (hi : i < n-(s+1)) :
    Recovery.Related (rho k (J K n)) (rho k (unitAt K n s (i+1))) (rho k (unitAt K n s i)) := by
  let a := n-(s+1)-(i+1)
  let b := n-1-(i+1)
  have ha : n-(s+1)-i = a+1 := by unfold a; omega
  have hb : n-1-i = b+1 := by unfold b; omega
  have he := congrArg (rho k) (shift_unit K n a b (by omega))
  rw [rho_comm, map_sub] at he
  refine ⟨-rho k (E K n a (b+1)),?_⟩
  unfold unitAt
  rw [ha,hb]
  apply DFunLike.ext
  intro x
  have hx := DFunLike.congr_fun he x
  simp only [LinearMap.add_apply,LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.neg_apply,map_neg] at hx ⊢
  change rho k (E K n a b) x = _
  rw [neg_sub_neg,← neg_sub,hx]
  abel


theorem power_shift (s : ℕ) :
    H K n * F K n ^ s - F K n ^ s * H K n = (-(2*(s : K))) • F K n ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    apply DFunLike.ext
    intro x
    have hh := DFunLike.congr_fun (HF K n) ((F K n ^ s) x)
    have hi := DFunLike.congr_fun ih x
    simp only [LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.smul_apply] at hh hi
    rw [pow_succ',LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,
      LinearMap.smul_apply,mul_apply_eq_comp,sub_eq_iff_eq_add'.mp hh,sub_eq_iff_eq_add'.mp hi,
      map_add,map_smul,Nat.cast_succ]
    module

theorem powers_commute (k s : ℕ) (x : ExtSpace K n k) :
    rho k (F K n ^ s) (rho k (F K n) x) = rho k (F K n) (rho k (F K n ^ s) x) := by
  have h := rho_comm k (F K n ^ s) (F K n)
  rw [← pow_succ,← pow_succ',sub_self,map_zero] at h
  have hx := DFunLike.congr_fun h.symm x
  rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.zero_apply] at hx
  exact sub_eq_zero.mp hx

theorem powers_shift (k s : ℕ) (x : ExtSpace K n k) :
    rho k (H K n) (rho k (F K n ^ s) x) =
      rho k (F K n ^ s) (rho k (H K n) x) - (2*(s : K)) • rho k (F K n ^ s) x := by
  have h := rho_comm k (H K n) (F K n ^ s)
  rw [power_shift K n s,map_smul] at h
  have hx := DFunLike.congr_fun h.symm x
  rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.smul_apply,neg_smul] at hx
  rw [sub_eq_iff_eq_add'.mp hx,sub_eq_add_neg]

end DiagonalData

/-- Diagonal and commutation data used by the recovery test. -/
def diagonalData (K : Type*) [Field K] (n k s : ℕ) (hs : s < n) : DiagonalData K n k s where
  units i := rho k (DiagonalData.unitAt K n s i)
  coeff i := DiagonalData.weight K n s (n-1-i)
  last := n-(s+1)
  head := rfl
  adjacent := DiagonalData.neighbors K n k s
  decomp := by
    rw [DiagonalData.decomposition K n s hs,map_sum]
    exact sum_congr rfl (fun _ _ => map_smul _ _ _)
  commute := DiagonalData.powers_commute K n k s
  shift := DiagonalData.powers_shift K n k s

end
end Restricted.Wedge
