module

public import Restricted.Projection

@[expose] public section
/-! Exponents from projected occupation numbers. -/

open Finset Polynomial
namespace Restricted.Projection

variable {q n : ℕ} [Fact q.Prime]

/-- Number of copies of the value a in the projected enumeration. -/
def caps (x : Fin n → ZMod q) (a : ZMod q) : ℕ :=
  (univ.filter fun i => x i = a).card

/-- Maximal shift length plus one at each projected sum.
The value is zero if no admissible selection has that sum. -/
def multiplicity (x : Fin n → ZMod q) (k : ℕ) (r : ZMod q) : ℕ :=
  (univ.filter fun j : ZMod q → Fin (n + 1) =>
      (∀ a, (j a : ℕ) ≤ caps x a) ∧
      (∑ a, (j a : ℕ)) = k ∧ (∑ a, (j a : ℕ) • a) = r).sup
    (fun j => (∑ a, (j a : ℕ) * (caps x a - (j a : ℕ))) + 1)

noncomputable def exponentPolynomial (x : Fin n → ZMod q) (k : ℕ) : (ZMod q)[X] :=
  ∏ r : ZMod q, (X - C r) ^ multiplicity x k r

omit [Fact q.Prime] in
theorem caps_le (x : Fin n → ZMod q) (a : ZMod q) : caps x a ≤ n := by
  unfold caps
  apply (card_filter_le _ _).trans
  simp

theorem multiplicity_ge {x : Fin n → ZMod q} {k : ℕ} {r : ZMod q}
    {j : ZMod q → ℕ} (hcap : ∀ a, j a ≤ caps x a)
    (hk : (∑ a, j a) = k) (hr : (∑ a, j a • a) = r) :
    (∑ a, j a * (caps x a - j a)) + 1 ≤ multiplicity x k r := by
  let J : ZMod q → Fin (n+1) :=
    fun a => ⟨j a, Nat.lt_succ_of_le ((hcap a).trans (caps_le _ _))⟩
  unfold multiplicity
  exact Finset.le_sup (f := fun h : ZMod q → Fin (n+1) =>
    (∑ a, (h a : ℕ) * (caps x a - (h a : ℕ))) + 1)
    (b := J) (mem_filter.mpr ⟨mem_univ _, hcap, hk, hr⟩)

theorem exponentPolynomial_ne_zero (x : Fin n → ZMod q) (k : ℕ) :
    exponentPolynomial x k ≠ 0 := by
  exact prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_sub_C_ne_zero i)

/-- The low-degree part of the exterior-power calculation. -/
def DegreeData : Prop :=
  ∀ (q k l : ℕ) [Fact q.Prime], 2 ≤ k → k ≤ l → k*l+1 < q →
    ∀ x : Fin (k+l) → ZMod q, k*l+1 ≤ (exponentPolynomial x k).natDegree

/-- The rigidity test on the strict range. -/
def PowerData : Prop :=
  ∀ (q k l : ℕ) [Fact q.Prime], 3 ≤ k → k ≤ l → k*l+1 < q →
    ∀ x : Fin (k+l) → ZMod q, ∃ (E : Type) (_ : Ring E) (_ : Algebra (ZMod q) E) (Z : E),
      Entries (ZMod q) Z (k*l+1) q ∧ aeval Z (exponentPolynomial x k) = 0

end Restricted.Projection
