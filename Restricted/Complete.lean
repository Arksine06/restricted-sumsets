module

public import Restricted.PairClassification
public import Restricted.Four

@[expose] public section
/-!
# Corrected form of the strict inverse statement

Include the two-summand case and its four-point degeneracy. All branches
refer to the same restricted sumset definition and the ambient group order.
-/
namespace Restricted
open Finset
universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G]

def corrected (p k l : ℕ) (X : Finset G) : Prop :=
  classification p k l X ∨ (k = 2 ∧ l = 2 ∧ parallelogram X)

variable [Finite G]

theorem fixed_classification {k l : ℕ} (hk : 2 ≤ k) (hl : k ≤ l) (hl3 : 3 ≤ l)
    (ht : k*l+1 < (Nat.card G).minFac) (X : Finset G) (hc : X.card = k+l) :
    (sums k X).card = k*l+1 ↔ classification (Nat.card G).minFac k l X := by
  by_cases he : k = 2
  · subst k
    rw [pair_classification hl3 ht X hc]
    simp [classification]
  have h := strict_classification X k (by omega) (by omega) (by rw [hc,Nat.add_sub_cancel_left]; exact ht)
  rw [hc,Nat.add_sub_cancel_left,min_eq_left hl,max_eq_right hl] at h
  exact h

theorem corrected_fixed {k l : ℕ} (hk : 2 ≤ k) (hl : k ≤ l)
    (ht : k*l+1 < (Nat.card G).minFac) (X : Finset G) (hc : X.card = k+l) :
    (sums k X).card = k*l+1 ↔ corrected (Nat.card G).minFac k l X := by
  by_cases hl3 : 3 ≤ l
  · rw [fixed_classification hk hl hl3 ht X hc]
    simp [corrected,show l ≠ 2 by omega]
  have hk2 : k = 2 := by omega
  have hl2 : l = 2 := by omega
  subst k l
  have he : (sums 2 X).card = 5 ↔ parallelogram X := pair_four hc ht
  have hs : corrected (Nat.card G).minFac 2 2 X ↔ AP X 4 ∨ parallelogram X := by
    simp [corrected,classification]
  rw [hs]
  exact ⟨fun h => Or.inr (he.mp h),fun h => h.elim (pair_sufficient (by decide) ht) he.mpr⟩

/-- Complete strict inverse theorem for the original range of summand counts. -/
theorem corrected_classification (X : Finset G) (h : ℕ) (hh : 2 ≤ h) (hm : h+2 ≤ X.card)
    (ht : h*(X.card-h)+1 < (Nat.card G).minFac) :
    (sums h X).card = h*(X.card-h)+1 ↔
    corrected (Nat.card G).minFac (min h (X.card-h)) (max h (X.card-h)) X := by
  by_cases e : h ≤ X.card-h
  · rw [min_eq_left e,max_eq_right e]
    exact corrected_fixed hh e ht X (by omega)
  have e' : X.card-h ≤ h := by omega
  rw [min_eq_right e',max_eq_left e', ← complement_card X h (by omega), Nat.mul_comm h]
  rw [Nat.mul_comm h] at ht
  exact corrected_fixed (by omega) e' ht X (by omega)

end Restricted
