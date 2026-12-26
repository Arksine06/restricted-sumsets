module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-!
# Lifting small extremizers

The letters on the left of the equations below are indexed by the actual
residue labels in the two exceptional sets. The equations are equalities of
sums of *distinct* pairs. The calculations take place in an arbitrary
additive commutative group and require no division.
-/

namespace Restricted

variable {G : Type*} [AddCommGroup G]

/-- The five relations force an affine copy of the order-eleven pattern. -/
theorem rigid11 (x : ℕ → G) (hne : x 1 ≠ x 0)
    (a : x 0 + x 1 = x 5 + x 7)
    (b : x 0 + x 5 = x 1 + x 4)
    (c : x 0 + x 7 = x 2 + x 5)
    (d : x 1 + x 5 = x 2 + x 4)
    (e : x 2 + x 7 = x 4 + x 5) :
    addOrderOf (x 1 - x 0) = 11 ∧
    x 2 = x 0 + 2 • (x 1 - x 0) ∧
    x 4 = x 0 + 4 • (x 1 - x 0) ∧
    x 5 = x 0 + 5 • (x 1 - x 0) ∧
    x 7 = x 0 + 7 • (x 1 - x 0) := by
  have h2 : x 2 = x 0 + 2 • (x 1 - x 0) := by
    linear_combination (norm := abel) b - d
  have h4 : x 4 = x 0 + 4 • (x 1 - x 0) := by
    linear_combination (norm := abel) h2 + h2 + c - e
  have h5 : x 5 = x 0 + 5 • (x 1 - x 0) := by
    linear_combination (norm := abel) h4 + b
  have h7 : x 7 = x 0 + 7 • (x 1 - x 0) := by
    linear_combination (norm := abel) h2 + h5 + c
  have torsion : 11 • (x 1 - x 0) = 0 := by
    linear_combination (norm := abel) -a - h5 - h7
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact ⟨addOrderOf_eq_prime torsion (sub_ne_zero.mpr hne), h2, h4, h5, h7⟩

/-- The seven relations force an affine copy of the order-seventeen pattern. -/
theorem rigid17 (x : ℕ → G) (hne : x 1 ≠ x 0)
    (a : x 0 + x 1 = x 4 + x 14)
    (b : x 0 + x 10 = x 13 + x 14)
    (c : x 0 + x 12 = x 2 + x 10)
    (d : x 0 + x 13 = x 1 + x 12)
    (e : x 0 + x 14 = x 1 + x 13)
    (f : x 0 + x 14 = x 2 + x 12)
    (g : x 1 + x 4 = x 10 + x 12) :
    addOrderOf (x 1 - x 0) = 17 ∧
    x 2 = x 0 + 2 • (x 1 - x 0) ∧
    x 4 = x 0 + 4 • (x 1 - x 0) ∧
    x 10 = x 0 + 10 • (x 1 - x 0) ∧
    x 12 = x 0 + 12 • (x 1 - x 0) ∧
    x 13 = x 0 + 13 • (x 1 - x 0) ∧
    x 14 = x 0 + 14 • (x 1 - x 0) := by
  have h2 : x 2 = x 0 + 2 • (x 1 - x 0) := by
    linear_combination (norm := abel) d + e - f
  have h4 : x 4 = x 0 + 4 • (x 1 - x 0) := by
    linear_combination (norm := abel) b - a + c + d + h2
  have h10 : x 10 = x 0 + 10 • (x 1 - x 0) := by
    linear_combination (norm := abel) h4 + b + c + d + d + e + h2 - g
  have h12 : x 12 = x 0 + 12 • (x 1 - x 0) := by
    linear_combination (norm := abel) h10 + c + h2
  have h13 : x 13 = x 0 + 13 • (x 1 - x 0) := by
    linear_combination (norm := abel) h12 + d
  have h14 : x 14 = x 0 + 14 • (x 1 - x 0) := by
    linear_combination (norm := abel) h13 + e
  have torsion : 17 • (x 1 - x 0) = 0 := by
    linear_combination (norm := abel) -a - h4 - h14
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact ⟨addOrderOf_eq_prime torsion (sub_ne_zero.mpr hne), h2, h4, h10, h12, h13, h14⟩

end Restricted
