module

public import Restricted.GroupCountCopies

@[expose] public section
/-!
# Exact counts for arbitrary finite abelian groups

Each progression is counted twice by its possible steps. For an exceptional
pattern, each representation is counted by its affine stabilizer on the
prime field. The number of possible steps before this correction is the
number of nonzero elements annihilated by the least prime divisor.
-/

namespace Restricted
open Finset Orbits

variable (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- Unordered subsets attaining equality for k summands on k+l points. -/
def extremalSets (k l : ℕ) : Finset (Finset G) :=
  ((univ : Finset G).powersetCard (k+l)).filter fun X => (sums k X).card = k*l+1

namespace Count

def extraFamily (p k l : ℕ) : Finset (Finset G) :=
  (if p = 11 ∧ k = 3 ∧ l = 3 then copies G 11 Orbits.example11 else ∅) ∪
  (if p = 17 ∧ k = 3 ∧ l = 5 then copies G 17 Orbits.example17 else ∅)

variable {G} {p k l : ℕ}

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
theorem mem_selected {P : Prop} [Decidable P] {X : Finset G} {D : Finset (Finset G)} :
    X ∈ (if P then D else ∅) ↔ P ∧ X ∈ D := by
  split <;> simp_all

theorem mem_shape {X : Finset G} :
    X ∈ progressions G (k+l) ∪ extraFamily G p k l ↔ shapes p k l X := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  simp only [extraFamily,mem_union,mem_progressions,mem_selected,mem_copies,shapes,and_assoc]

theorem extra_info {X : Finset G} (hx : X ∈ extraFamily G p k l) :
    X.card = k+l ∧ ¬ AP X (k+l) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  rw [extraFamily,mem_union,mem_selected,mem_selected] at hx
  rcases hx with ⟨⟨_,rfl,rfl⟩,h⟩|⟨⟨_,rfl,rfl⟩,h⟩
  · have hc := copies_card_each h
    obtain ⟨a,d,hd,rfl⟩ := mem_copies.mp h
    exact ⟨hc.trans (by decide),no_ap (by decide) square11.2 a hd⟩
  · have hc := copies_card_each h
    obtain ⟨a,d,hd,rfl⟩ := mem_copies.mp h
    exact ⟨hc.trans (by decide),no_ap (by decide) square17.2 a hd⟩

theorem extra_disjoint :
    Disjoint (progressions G (k+l)) (extraFamily G p k l) :=
  disjoint_left.mpr fun _ hx hy => (extra_info hy).2 (mem_progressions.mp hx)

theorem extra_card (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G] (p k l : ℕ) :
    (extraFamily G p k l).card =
    if (p = 11 ∧ k = 3 ∧ l = 3) ∨ (p = 17 ∧ k = 3 ∧ l = 5) then
      2 * Fintype.card G * ((primeTorsion G p).card - 1) / (p-1)
    else 0 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  by_cases h₁ : p = 11 ∧ k = 3 ∧ l = 3
  · obtain ⟨rfl,rfl,rfl⟩ := h₁
    rw [extraFamily,ite_eq_left (by decide),ite_eq_right (by decide),union_empty,ite_eq_left (by decide)]
    exact copies_card G (by decide : 0 ∈ Orbits.example11) (by decide) stab11
  by_cases h₂ : p = 17 ∧ k = 3 ∧ l = 5
  · obtain ⟨rfl,rfl,rfl⟩ := h₂
    rw [extraFamily,ite_eq_right (by decide),ite_eq_left (by decide),empty_union,ite_eq_left (by decide)]
    exact copies_card G (by decide : 0 ∈ Orbits.example17) (by decide) stab17
  rw [extraFamily,ite_eq_right h₁,ite_eq_right h₂,union_empty,card_empty,ite_eq_right (not_or.mpr ⟨h₁,h₂⟩)]

theorem family_of_classification
    (hn : k+l ≤ (Nat.card G).minFac)
    (hc : ∀ X : Finset G, X.card = k+l →
      ((sums k X).card = k*l+1 ↔ classification (Nat.card G).minFac k l X)) :
    extremalSets G k l = progressions G (k+l) ∪ extraFamily G (Nat.card G).minFac k l := by
  ext X
  simp only [extremalSets,mem_filter,mem_powersetCard,subset_univ,true_and]
  constructor
  · rintro ⟨hX,hs⟩
    exact mem_shape.mpr ((classification_iff_shapes _ _ _ _).mp ((hc X hX).mp hs))
  · intro hx
    have hX : X.card = k+l := (mem_union.mp hx).elim
      (fun h => size_ap hn (mem_progressions.mp h)) (fun h => (extra_info h).1)
    exact ⟨hX,(hc X hX).mpr ((classification_iff_shapes _ _ _ _).mpr (mem_shape.mp hx))⟩

end Count

open Restricted.Count

/-- The exact number of extremal sets for the strict inverse problem.
The classification premise can be discharged for every k ≥ 2, l ≥ 3
in the indicated range. -/
theorem group_count (k l : ℕ) (hk : 2 ≤ k) (hl : k ≤ l) (hl3 : 3 ≤ l)
    (ht : k*l+1 < (Nat.card G).minFac)
    (hc : ∀ X : Finset G, X.card = k+l →
      ((sums k X).card = k*l+1 ↔ classification (Nat.card G).minFac k l X)) :
    (extremalSets G k l).card = Fintype.card G * (Fintype.card G - 1) / 2 +
    if ((Nat.card G).minFac = 11 ∧ k = 3 ∧ l = 3) ∨
        ((Nat.card G).minFac = 17 ∧ k = 3 ∧ l = 5) then
      2 * Fintype.card G * ((primeTorsion G (Nat.card G).minFac).card - 1) /
        ((Nat.card G).minFac - 1)
    else 0 := by
  have hn : k+l+2 ≤ (Nat.card G).minFac := by
    have := Nat.mul_le_mul_right l hk
    omega
  rw [family_of_classification (by omega) hc,card_union_of_disjoint extra_disjoint,
    progressions_card G (by omega) hn,extra_card]

end Restricted
