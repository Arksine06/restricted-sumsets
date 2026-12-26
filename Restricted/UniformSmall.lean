module

public import Restricted.UniformFull
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Fintype.Pi

@[expose] public section
/-!
Evaluate the small tables on ordered exponent tuples. Each check ranges
over the whole rectangle. The raising test uses increasing tuples. The
hook test keeps the changed slot in place and alternates over all
permutations, so the signs of the hooks are checked explicitly.
-/
noncomputable section
namespace Restricted.Uniform
open Finset Equiv Certificates

variable {n k l s : ℕ} {K : Type*} [Field K]

def shape (f : Fin n → ℕ) : List ℕ := List.ofFn (fun i => f i - i.val)

def table (u : Certificates.Dual) (f : Fin u.a → ℕ) : ℤ :=
  if (∀ i, f i < u.a+u.b) ∧ (∀ i j, i < j → f i < f j) then u.eval (shape f)
  else 0

def testAnn (u : Certificates.Dual) : Bool :=
  decide (∀ f : Fin u.a → Fin (u.a+u.b), (∀ i j, i < j → f i < f j) →
    (∑ i, table u (inc (fun x => (f x).val) i)) = (0 : ℤ))

def signedMove (u : Certificates.Dual) : ℤ :=
  ∑ i : Fin u.a, ∑ σ : Perm (Fin u.a), (Perm.sign σ : ℤ) * table u (move u.s i ∘ σ)

def testMove (u : Certificates.Dual) : Bool := decide (signedMove u = u.hook)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem verify_moves : duals.all testMove = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem verify_raises : duals.all testAnn = true := by decide +kernel

end Restricted.Uniform
