module

public import Restricted.Spectrum
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section
/-! The shift, lowering map, diagonal and companion correction in one slot. -/
namespace Restricted.Wedge
open Finset Module
noncomputable section

variable (K : Type*) [Field K] (n : ℕ)

abbrev Space (K : Type*) (n : ℕ) := Fin n → K

/-- Out-of-range indices have zero vector. -/
def vec (i : ℕ) : Space K n :=
  if h : i < n then (Pi.basisFun K (Fin n)) ⟨i,h⟩ else 0

theorem vec_lt {i : ℕ} (hi : i < n) :
    vec K n i = (Pi.basisFun K (Fin n)) ⟨i,hi⟩ := dite_eq_left hi

theorem vec_ge {i : ℕ} (hi : n ≤ i) : vec K n i = 0 := dite_eq_right (not_lt.mpr hi)

theorem vec_eval (i : ℕ) (j : Fin n) :
    vec K n i j = if j.val = i then 1 else 0 := by
  by_cases h : i < n
  · rw [vec_lt K n h, Pi.basisFun_apply, Pi.single_apply]
    simp only [Fin.ext_iff]
  rw [vec_ge K n (le_of_not_gt h), Pi.zero_apply, ite_eq_right (by omega)]

theorem end_ext {R T : End K (Space K n)}
    (h : ∀ i < n, R (vec K n i) = T (vec K n i)) : R = T := by
  apply (Pi.basisFun K (Fin n)).ext
  intro i
  simpa only [vec_lt K n i.isLt] using h i.val i.isLt

def J : End K (Space K n) :=
  (Pi.basisFun K (Fin n)).constr K (fun i => vec K n (i.val+1))

def F : End K (Space K n) :=
  (Pi.basisFun K (Fin n)).constr K (fun i =>
    ((i.val : K) * (n - (i.val : K))) • vec K n (i.val-1))

def H : End K (Space K n) :=
  (Pi.basisFun K (Fin n)).constr K (fun i =>
    (2*(i.val : K) - n + 1) • vec K n i.val)

def E (a b : ℕ) : End K (Space K n) :=
  (Pi.basisFun K (Fin n)).constr K (fun i => if i.val=b then vec K n a else 0)

def wrap (d : ℕ) := E K n (n-d) (n-1)

theorem J_vec (i : ℕ) : J K n (vec K n i) = vec K n (i+1) := by
  by_cases h : i < n
  · rw [J, vec_lt K n h, Basis.constr_basis]
  rw [vec_ge K n (le_of_not_gt h), map_zero, vec_ge K n (by omega : n ≤ i + 1)]

theorem F_vec {i : ℕ} (h : i < n) :
    F K n (vec K n i) = ((i : K)*(n-(i : K))) • vec K n (i-1) := by
  rw [F, vec_lt K n h, Basis.constr_basis]

theorem H_vec (i : ℕ) :
    H K n (vec K n i) = (2*(i : K) - n + 1) • vec K n i := by
  by_cases h : i < n
  · conv_lhs => rw [H, vec_lt K n h, Basis.constr_basis]
  rw [vec_ge K n (le_of_not_gt h), map_zero, smul_zero]

theorem E_vec (a b : ℕ) {i : ℕ} (hi : i < n) :
    E K n a b (vec K n i) = if i=b then vec K n a else 0 := by
  rw [E, vec_lt K n hi, Basis.constr_basis]

theorem JF : J K n * F K n - F K n * J K n = H K n := by
  apply end_ext
  intro i hi
  have left : J K n (F K n (vec K n i)) = ((i : K)*(n-(i : K))) • vec K n i := by
    rw [F_vec K n hi, map_smul, J_vec]
    by_cases h : i = 0
    · simp [h]
    rw [Nat.sub_add_cancel (by omega)]
  have right : F K n (J K n (vec K n i)) =
      (((i : K)+1)*(n-((i : K)+1))) • vec K n i := by
    rw [J_vec]
    by_cases h : i+1 < n
    · rw [F_vec K n h, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    rw [vec_ge K n (by omega : n ≤ i + 1), map_zero, show n = i+1 by omega]
    simp
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, left, right, H_vec]
  module

theorem HJ : H K n * J K n - J K n * H K n = (2 : K) • J K n := by
  apply end_ext
  intro i _
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, J_vec, H_vec, H_vec,
      map_smul, J_vec, LinearMap.smul_apply, J_vec, Nat.cast_add, Nat.cast_one]
  module

theorem HF : H K n * F K n - F K n * H K n = (-2 : K) • F K n := by
  apply end_ext
  intro i hi
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, F_vec K n hi, map_smul, H_vec, H_vec,
    map_smul, F_vec K n hi, LinearMap.smul_apply, F_vec K n hi]
  by_cases h : i = 0
  · simp [h]
  rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  module

def companion (c : ℕ → K) : End K (Space K n) :=
  J K n + ∑ d ∈ Icc 1 n, c d • wrap K n d

theorem monomial (x : ℕ → K) :
    Spectrum.Monomial (fun i : Fin n => x i.val) (companion K n (Recovery.coefs x n)) := by
  intro i
  have hv : Pi.single i (1 : K) = vec K n i.val := by
    rw [vec_lt K n i.isLt,Pi.basisFun_apply]
  rw [hv,companion,LinearMap.add_apply, J_vec, LinearMap.sum_apply]
  by_cases h : i.val+1 < n
  · rw [dite_eq_left h,vec_lt K n h, Pi.basisFun_apply]
    refine add_eq_left.mpr (sum_eq_zero fun d _ => ?_)
    rw [LinearMap.smul_apply, wrap, E_vec K n _ _ i.isLt, ite_eq_right (by omega), smul_zero]
  rw [dite_eq_right h, vec_ge K n (by omega : n ≤ i.val+1), zero_add]
  funext j
  rw [Finset.sum_apply, sum_eq_single_of_mem (n-j.val) (mem_Icc.mpr ⟨by omega,by omega⟩)]
  · rw [LinearMap.smul_apply, wrap, E_vec K n _ _ i.isLt, ite_eq_left (by omega),
      Pi.smul_apply, vec_eval, ite_eq_left (by omega), smul_eq_mul, mul_one]
    exact Spectrum.coefs_eq x n j
  intro d hd hne
  have := mem_Icc.mp hd
  rw [LinearMap.smul_apply, wrap, E_vec K n _ _ i.isLt, ite_eq_left (by omega),
    Pi.smul_apply, vec_eval, ite_eq_right (by omega), smul_zero]

end
end Restricted.Wedge
