module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace Restricted

/-- Exactly k distinct elements. Each sum is counted once. -/
def sums {G : Type*} [AddCommGroup G] [DecidableEq G] (k : ℕ) (A : Finset G) : Finset G :=
  (A.powersetCard k).image (fun B => ∑ x ∈ B, x)

end Restricted
