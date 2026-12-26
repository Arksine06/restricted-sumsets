module

public import Restricted.Classification

@[expose] public section
/-! A four-set has a repeated pair sum exactly when it is a parallelogram. -/
namespace Restricted
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Cardinality four is required separately in the classification. -/
def parallelogram (X : Finset G) : Prop :=
  ∃ a u v : G, X = {a,a+u,a+v,a+u+v}

omit [AddCommGroup G] in
theorem distinct_four {a b c d : G} (h : ({a,b,c,d} : Finset G).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h1 : a ∉ ({b,c,d} : Finset G) := by
    intro ha
    rw [insert_eq_of_mem ha] at h
    have := card_le_three (a := b) (b := c) (c := d)
    omega
  rw [card_insert_of_notMem h1] at h
  have h2 : b ∉ ({c,d} : Finset G) := by
    intro hb
    rw [insert_eq_of_mem hb] at h
    have := card_insert_le c ({d} : Finset G)
    rw [card_singleton] at this
    omega
  rw [card_insert_of_notMem h2] at h
  have h3 : c ≠ d := by
    rintro rfl
    simp at h
  simp only [mem_insert, mem_singleton,not_or] at h1 h2
  exact ⟨h1.1,h1.2.1,h1.2.2,h2.1,h2.2,h3⟩

theorem parallelogram_iff {X : Finset G} :
    parallelogram X ↔ ∃ a b c d : G, X = {a,b,c,d} ∧ a+d = b+c := by
  constructor
  · rintro ⟨a,u,v,rfl⟩
    exact ⟨a,a+u,a+v,a+u+v,rfl,by abel⟩
  · rintro ⟨a,b,c,d,rfl,he⟩
    refine ⟨a,b-a,c-a,?_⟩
    have hd : a + (b-a) + (c-a) = d := by
      apply add_left_cancel (a := a)
      rw [he]
      abel
    rw [hd, add_sub_cancel, add_sub_cancel]

theorem parallelogram_of_collision {X : Finset G} (hc : X.card = 4)
    (hh : (sums 2 X).card < 6) : parallelogram X := by
  let f := fun S : Finset G => ∑ x ∈ S, x
  have hn : ¬ Set.InjOn f (↑(X.powersetCard 2)) := by
    intro hi
    have he : (sums 2 X).card = 6 :=
      (card_image_of_injOn hi).trans (by rw [card_powersetCard,hc]; decide)
    omega
  unfold Set.InjOn at hn
  push Not at hn
  obtain ⟨S,hS,T,hT,he,hne⟩ := hn
  obtain ⟨hs,cs⟩ := mem_powersetCard.mp hS
  obtain ⟨ht,ct⟩ := mem_powersetCard.mp hT
  obtain ⟨a,d,had,rfl⟩ := card_eq_two.mp cs
  obtain ⟨b,c,hbc,rfl⟩ := card_eq_two.mp ct
  have h : a+d = b+c := by simpa [f,had,hbc] using he
  have hab : a ≠ b := by
    rintro rfl
    exact hne (by rw [add_left_cancel h])
  have hac : a ≠ c := by
    rintro rfl
    rw [add_comm b] at h
    exact hne (by rw [add_left_cancel h,pair_comm])
  have hdb : d ≠ b := by
    rintro rfl
    rw [add_comm a] at h
    exact hne (by rw [add_left_cancel h,pair_comm])
  have hdc : d ≠ c := by
    rintro rfl
    exact hab (add_right_cancel h)
  have hc' : ({a,b,c,d} : Finset G).card = 4 :=
    card_eq_four.mpr ⟨a,b,c,d,hab,hac,had,hbc,hdb.symm,hdc.symm,rfl⟩
  apply parallelogram_iff.mpr
  refine ⟨a,b,c,d,?_,h⟩
  have sub : ({a,b,c,d} : Finset G) ⊆ X := by
    simp only [insert_subset_iff,singleton_subset_iff] at hs ht ⊢
    exact ⟨hs.1,ht.1,ht.2,hs.2⟩
  exact (eq_of_subset_of_card_le sub (by omega)).symm

theorem collision_of_parallelogram {X : Finset G} (hc : X.card = 4)
    (hp : parallelogram X) : (sums 2 X).card < 6 := by
  let f := fun S : Finset G => ∑ x ∈ S, x
  have hi : ¬ Set.InjOn f (↑(X.powersetCard 2)) := by
    intro hi
    obtain ⟨a,b,c,d,rfl,he⟩ := parallelogram_iff.mp hp
    obtain ⟨hab,hac,had,hbc,_,_⟩ := distinct_four hc
    have h : ({a,d} : Finset G) = {b,c} := hi
      (mem_powersetCard.mpr ⟨by simp, card_pair had⟩)
      (mem_powersetCard.mpr ⟨by simp [insert_subset_iff], card_pair hbc⟩)
      (by simpa [f,had,hbc] using he)
    have ha : a ∈ ({b,c} : Finset G) := h ▸ mem_insert_self a {d}
    simp [hab,hac] at ha
  have hle : (sums 2 X).card ≤ (X.powersetCard 2).card := card_image_le
  have hne : (sums 2 X).card ≠ (X.powersetCard 2).card :=
    fun h => hi (card_image_iff.mp h)
  have he : (X.powersetCard 2).card = 6 := by rw [card_powersetCard,hc]; decide
  omega

theorem pair_four [Finite G] {X : Finset G} (hc : X.card = 4)
    (ht : 5 < (Nat.card G).minFac) :
    (sums 2 X).card = 5 ↔ parallelogram X := by
  have hb := strict_lower X 2 (by omega) (by rw [hc]; exact ht)
  rw [hc] at hb
  exact ⟨fun he => parallelogram_of_collision hc (by omega),fun hp =>
    by have := collision_of_parallelogram hc hp; omega⟩

end Restricted
