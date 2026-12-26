module

public import Restricted.FieldComplete
public import Restricted.Quotient
public import Restricted.Shapes

@[expose] public section
/-!
# Equality in the strict restricted sumset bound

The two exceptional clauses of "classification" are stated with the
square sets and injective homomorphisms into the ambient group. The
auxiliary propositions PrimeRegular and SumProjection have both been
proved, and neither occurs among the hypotheses of the theorem.
-/
namespace Restricted
open Finset

universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Finite G]

/-- The lower bound in the strict range, including the endpoint choices of h. -/
theorem strict_lower (X : Finset G) (h : ℕ) (hh : h ≤ X.card)
    (ht : h*(X.card-h)+1 < (Nat.card G).minFac) :
    h*(X.card-h)+1 ≤ (sums h X).card :=
  Projection.lower_of_degree Projection.degreeData (Nat.card G).minFac X.card
    G X h rfl hh le_rfl ht

/-- The main theorem. This statement includes both h = 3 and h = 5 at order 17. -/
theorem strict_classification (X : Finset G) (h : ℕ) (hh : 3 ≤ h) (hm : h+3 ≤ X.card)
    (ht : h*(X.card-h)+1 < (Nat.card G).minFac) :
    (sums h X).card = h*(X.card-h)+1 ↔
    classification (Nat.card G).minFac (min h (X.card-h)) (max h (X.card-h)) X := by
  rw [classification_iff_shapes]
  exact strict_of_inputs prime_regular sum_projection X h hh hm ht

/-- The exception-free range. -/
theorem inner_progressions (X : Finset G) (h : ℕ) (hh : 4 ≤ h) (hm : h+4 ≤ X.card)
    (ht : h*(X.card-h)+1 < (Nat.card G).minFac) :
    (sums h X).card = h*(X.card-h)+1 ↔ AP X X.card := by
  rw [strict_classification X h (by omega) (by omega) ht,classification]
  have hn : min h (X.card-h) + max h (X.card-h) = X.card := by omega
  have he : min h (X.card-h) ≠ 3 := by omega
  simp [hn, he]

/-- The only possible cardinalities of an exceptional set are six and eight. -/
theorem other_sizes (X : Finset G) (h : ℕ) (hh : 3 ≤ h) (hm : h+3 ≤ X.card)
    (ht : h*(X.card-h)+1 < (Nat.card G).minFac)
    (h6 : X.card ≠ 6) (h8 : X.card ≠ 8) :
    (sums h X).card = h*(X.card-h)+1 ↔ AP X X.card := by
  rw [strict_classification X h hh hm ht,classification]
  have hn : min h (X.card-h) + max h (X.card-h) = X.card := by omega
  rw [hn]
  refine ⟨fun H => ?_, Or.inl⟩
  rcases H with ha|⟨_,h1,h2,_⟩|⟨_,h1,h2,_⟩
  · exact ha
  · omega
  · omega

end Restricted
