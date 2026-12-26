module

public import Restricted.RecoveryRoots

@[expose] public section
/-!
# Companion operators in monomial coordinates

The last column convention matches the coefficients in the recovery argument.
No assumption is made on the number of distinct entries of the root list.
-/

namespace Restricted.Spectrum
open Polynomial Finset Module
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

/-- Product over a finite list, with repetitions. -/
def p (x : Fin n → K) : K[X] := ∏ i, (X - C (x i))

/-- Multiplicity in the prescribed list, including zero for missing values. -/
def caps [DecidableEq K] (x : Fin n → K) (a : K) : ℕ :=
  (univ.filter fun i => x i = a).card

/-- The companion operator written on the monomial basis. -/
def Monomial (x : Fin n → K) (M : End K (Fin n → K)) : Prop :=
  ∀ i : Fin n, M (Pi.single i 1) =
    if h : i.val + 1 < n then Pi.single (⟨i.val+1,h⟩ : Fin n) 1
    else fun r => -(p x).coeff r.val

theorem monic_p (x : Fin n → K) : (p x).Monic :=
  monic_prod_X_sub_C x univ

theorem natDegree_p (x : Fin n → K) : (p x).natDegree = n := by
  simp [p]

theorem p_eq_rootsPoly (x : ℕ → K) (n : ℕ) :
    p (fun i : Fin n => x i.val) = Recovery.rootsPoly x n := by
  unfold p Recovery.rootsPoly
  exact Fin.prod_univ_eq_prod_range (fun i => X - C (x i)) n

theorem coefs_eq (x : ℕ → K) (n : ℕ) (i : Fin n) :
    Recovery.coefs x n (n-i.val) = - (p (fun j : Fin n => x j.val)).coeff i.val := by
  rw [p_eq_rootsPoly, Recovery.coefs, Nat.sub_sub_self i.isLt.le]

end
end Restricted.Spectrum
