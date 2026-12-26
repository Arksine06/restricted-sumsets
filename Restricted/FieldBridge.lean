module

public import Restricted.Strict
public import Restricted.Tuples
public import Restricted.RecoveryEigen
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
/-!
Interface between the finite-field operator calculation and the strict
classification. The witnesses are constructed for every distinct enumeration
in the regular parameter range, independently of the equality hypothesis.
-/
namespace Restricted
open Module Finset Recovery

/-- Enumerate a finite set without repetition on the relevant interval.
    Outside that interval the enumeration is not used. -/
theorem enumerate_field {F : Type*} [Field F] [DecidableEq F]
    (X : Finset F) {n : ℕ} (hc : X.card = n) :
    ∃ x : ℕ → F, Set.InjOn x (range n) ∧ (range n).image x = X := by
  let e := (Finset.equivFinOfCardEq hc).symm
  let x := fun i : ℕ ↦ if h : i < n then (e ⟨i,h⟩).val else 0
  have eq (i : ℕ) (h : i < n) : x i = (e ⟨i,h⟩).val := dite_eq_left h
  refine ⟨x, ?_, ?_⟩
  · intro i hi j hj he
    rw [eq i (mem_range.mp hi), eq j (mem_range.mp hj)] at he
    exact congrArg Fin.val (e.injective (Subtype.ext he))
  · ext y
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      rw [eq i (mem_range.mp hi)]
      exact (e _).property
    · intro hy
      obtain ⟨i, hi⟩ := e.surjective ⟨y,hy⟩
      refine mem_image.mpr ⟨i.val, mem_range.mpr i.isLt, ?_⟩
      rw [eq i.val i.isLt]
      exact congrArg Subtype.val hi

noncomputable section
variable (q k l : ℕ) [Fact q.Prime]

/-- The concrete exterior space of the cofactor calculation. -/
abbrev WedgeCoords := ↥(Wedge.ExtSpace (AlgebraicClosure (ZMod q)) (k+l) k)

local notation "𝕂" => AlgebraicClosure (ZMod q)
local notation "𝕍" => WedgeCoords q k l

/-- The operator identities used in the prime-field argument.
    The last alternative provides a pair of functionals with nonzero minor.
    The first alternative is the geometric witness for the telescoping test. -/
structure FieldWitness (x : ℕ → ZMod q) where
  A : End 𝕂 𝕍
  B : End 𝕂 𝕍
  H : End 𝕂 𝕍
  D : ℕ → End 𝕂 𝕍
  Z : End 𝕂 𝕍
  P : ℤ → End 𝕂 𝕍
  v : 𝕍
  high : ∀ t > 0, P t v = 0
  low : P 0 v = v
  string : StringData A B H v (k*l)
  nonzero : v ≠ 0
  nilpotent : A^(k*l+1) = 0
  graded : Graded P A D (k+l)
    (coefs (fun i ↦ algebraMap (ZMod q) 𝕂 (x i)) (k+l)) Z
  spectral : Spectral (algebraMap (ZMod q) 𝕂) (sums k ((range (k+l)).image x)) Z v
  models : ∀ a d : 𝕂, Realizes P A D v (k*l) (k+l) (fun i ↦ a + i*d)
  tests : ∀ i : ℕ, 3 ≤ i → i ≤ k+l →
    Nonempty (Witness A B H (D i) v (k*l) (i-1)) ∨
    ∃ r t : 𝕍 →ₗ[𝕂] 𝕂, r ((A^(k*l+1-i)) v) * t (variation A (D i) v (k*l)) ≠
      t ((A^(k*l+1-i)) v) * r (variation A (D i) v (k*l))

/-- The uniform family of realizations on the exterior space, including
    the geometric and exceptional-minor tests. -/
def FieldData : Prop :=
  ∀ (p r t : ℕ) [Fact p.Prime], 3 ≤ r → r ≤ t → r*t+1 < p →
    ¬(p = 11 ∧ r = 3 ∧ t = 3) → ¬(p = 17 ∧ r = 3 ∧ t = 5) →
    ∀ x : ℕ → ZMod p, Set.InjOn x (range (r+t)) → Nonempty (FieldWitness p r t x)

theorem primeRegular_of_data (data : FieldData) : PrimeRegular := by
  intro p r t hp hr ht hlt h11 h17 X hc he
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hi, hx⟩ := enumerate_field X hc
  obtain ⟨w⟩ := data p r t hr ht hlt h11 h17 x hi
  have hne : x 0 ≠ x 1 := fun e ↦ Nat.zero_ne_one (hi
    (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) e)
  have hrt : r+t ≤ r*t := by
    have := Nat.mul_le_mul_right t hr
    omega
  have hw : r*t = r*(r+t-r) := by rw [Nat.add_sub_cancel_left]
  rw [← hx] at he ⊢
  exact progression_of_card (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) x hne
    r hw (by omega) hrt (good_of_char hlt)
    w.high w.low w.string w.nonzero w.nilpotent w.graded w.spectral w.models w.tests
    (by rw [← hw]; exact he)

end
end Restricted
