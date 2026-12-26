module

public import Restricted.Spectrum
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
/-!
# Multiplication modulo the root polynomial

For a polynomial of degree less than n, multiplying its coefficient vector
by the companion operator subtracts a single multiple of the root polynomial.
-/

namespace Restricted.Spectrum
open Polynomial Finset Module
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

/-- Keep coefficients of degrees strictly less than n. -/
def vec (n : ℕ) : K[X] →ₗ[K] (Fin n → K) where
  toFun f i := f.coeff i.val
  map_add' f g := by ext i; simp
  map_smul' r f := by ext i; simp

@[simp] theorem vec_apply (f : K[X]) (i : Fin n) : vec n f i = f.coeff i.val := rfl

theorem vec_eq_zero {f : K[X]} (h : f.natDegree < n) (hz : vec n f = 0) : f = 0 := by
  by_contra hne
  exact leadingCoeff_ne_zero.mpr hne (congrFun hz ⟨f.natDegree,h⟩)

theorem vec_expand (f : K[X]) :
    vec n f = ∑ i : Fin n, f.coeff i.val • Pi.single i 1 := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private theorem low_shift (f : K[X]) :
    (∑ i : Fin n, f.coeff i.val • Pi.single i.succ 1) = vec (n+1) (X * f) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [Finset.sum_apply]
  | succ i => simp [Finset.sum_apply, Pi.single_apply, coeff_X_mul]

theorem Monomial.multiply {x : Fin n → K} {M : End K (Fin n → K)}
    (hm : Monomial x M) (f : K[X]) :
    M (vec n f) = vec n (X * f) - (f.coeff (n-1)) • vec n (p x) := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ n =>
    rw [vec_expand, map_sum, Fin.sum_univ_castSucc]
    have h1 (i : Fin n) : M (Pi.single i.castSucc 1) = Pi.single i.succ 1 := by
      rw [hm, dite_eq_left (by simp)]
      rfl
    have h2 : M (Pi.single (Fin.last n) 1) = -vec (n+1) (p x) := by
      rw [hm, dite_eq_right (by simp)]
      rfl
    simp only [map_smul, h1, h2, Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel,
      low_shift, smul_neg, sub_eq_add_neg]

theorem Monomial.step {x : Fin n → K} {M : End K (Fin n → K)} (hm : Monomial x M)
    (f : K[X]) (a : K) :
    M (vec n f) = a • vec n f +
      (vec n (f * (X - C a)) - f.coeff (n-1) • vec n (p x)) := by
  rw [hm.multiply, mul_sub, mul_comm f X, mul_comm f (C a), C_mul', map_sub, map_smul]
  abel

end
end Restricted.Spectrum
