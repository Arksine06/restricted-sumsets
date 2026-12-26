module

public import Restricted.Four

@[expose] public section
/-! Counting the four-element case by disjoint pairs with a common sum. -/
namespace Restricted.Four
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [DecidableEq G] in
theorem double_injective (ht : 5 < (Nat.card G).minFac) :
    Function.Injective (fun x : G => x+x) := by
  intro x y h
  by_contra hne
  have hd : x-y ≠ 0 := sub_ne_zero.mpr hne
  have hz : 2 • (x-y) = 0 := by
    rw [two_nsmul,sub_add_sub_comm,sub_eq_zero]
    exact h
  have lo : 2 ≤ addOrderOf (x-y) := by
    have := addOrderOf_pos (x-y)
    have hn : addOrderOf (x-y) ≠ 1 := by
      intro e
      have hh := addOrderOf_nsmul_eq_zero (x-y)
      rw [e,one_smul] at hh
      exact hd hh
    omega
  have hi := Nat.le_of_dvd (by decide : 0 < 2) (addOrderOf_dvd_of_nsmul_eq_zero hz)
  have := Nat.minFac_le_of_dvd lo (addOrderOf_dvd_natCard (x-y))
  omega

def pairs (s : G) : Finset (Finset G) :=
  (univ.powersetCard 2).filter (fun S => ∑ x ∈ S, x = s)

theorem mem_pairs {s : G} {S : Finset G} :
    S ∈ pairs s ↔ S.card = 2 ∧ ∑ x ∈ S, x = s := by
  simp [pairs, mem_powersetCard]

theorem make_pair {s a b : G} (hne : a ≠ b) (he : a+b = s) :
    ({a,b} : Finset G) ∈ pairs s := by
  apply mem_pairs.mpr
  exact ⟨card_pair hne,(sum_pair hne).trans he⟩

theorem partner {s x : G} {S : Finset G} (h : S ∈ pairs s) (hx : x ∈ S) :
    S = {x,s-x} := by
  obtain ⟨hc,he⟩ := mem_pairs.mp h
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
  rw [sum_pair hab] at he
  rw [← he]
  rcases mem_insert.mp hx with rfl|h'
  · rw [add_sub_cancel_left]
  · rw [mem_singleton.mp h',add_sub_cancel_right,pair_comm]

theorem disjoint (s : G) : (↑(pairs s) : Set (Finset G)).PairwiseDisjoint id := by
  rw [pairwiseDisjoint_iff]
  intro S hS T hT h
  obtain ⟨x,hx⟩ := h
  have := mem_inter.mp hx
  exact (partner hS this.1).trans (partner hT this.2).symm

theorem count_pairs (ht : 5 < (Nat.card G).minFac) (s : G) :
    (pairs s).card = (Fintype.card G-1)/2 := by
  have hi := double_injective ht
  obtain ⟨c,hc⟩ := Finite.surjective_of_injective hi s
  change c+c = s at hc
  have hu : (pairs s).biUnion id = univ.erase c := by
    ext x
    rw [mem_biUnion,mem_erase]
    constructor
    · rintro ⟨T,hT,hx⟩
      refine ⟨fun he => ?_,mem_univ _⟩
      have hp := partner hT hx
      have hcard := (mem_pairs.mp hT).1
      rw [hp,he,← hc,add_sub_cancel_left] at hcard
      simp at hcard
    rintro ⟨hne,_⟩
    have hx : x ≠ s-x := by
      intro e
      have he : x+x = s := by
        calc
          x+x = (s-x)+x := congrArg (· + x) e
          _ = s := sub_add_cancel s x
      exact hne (hi (he.trans hc.symm))
    exact ⟨{x,s-x},make_pair hx (add_sub_cancel ..),mem_insert_self _ _⟩
  have h := card_biUnion (disjoint s)
  simp only [hu,card_erase_of_mem (mem_univ _),card_univ, id_eq] at h
  rw [sum_const_nat (m := 2) (s := pairs s) (fun T hT => (mem_pairs.mp hT).1)] at h
  omega


def joinPairs (C : Finset (Finset G)) := C.biUnion id

def setsAt (s : G) := ((pairs s).powersetCard 2).image joinPairs

theorem recover_pair_set {s : G} {C : Finset (Finset G)} (hc : C ⊆ pairs s) :
    (joinPairs C).image (fun x => ({x,s-x} : Finset G)) = C := by
  ext S
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨T,hT,hx⟩ := mem_biUnion.mp hx
    exact (partner (hc hT) hx) ▸ hT
  · intro hs
    have hn : S.Nonempty := card_pos.mp (by rw [(mem_pairs.mp (hc hs)).1]; decide)
    obtain ⟨x,hx⟩ := hn
    exact mem_image.mpr ⟨x,mem_biUnion.mpr ⟨S,hs,hx⟩,(partner (hc hs) hx).symm⟩

theorem count_at (ht : 5 < (Nat.card G).minFac) (s : G) :
    (setsAt s).card = ((Fintype.card G - 1)/2).choose 2 := by
  have hi : Set.InjOn (joinPairs (G := G)) (↑((pairs s).powersetCard 2) : Set (Finset (Finset G))) := by
    intro C hC D hD he
    rw [← recover_pair_set (mem_powersetCard.mp hC).1,he,
        recover_pair_set (mem_powersetCard.mp hD).1]
  rw [setsAt,card_image_of_injOn hi,card_powersetCard,count_pairs ht]

omit [AddCommGroup G] [Fintype G] in
theorem join_two (S T : Finset G) : joinPairs {S,T} = S ∪ T := by
  ext x
  simp [joinPairs]

theorem sum_at {s : G} {X : Finset G} (h : X ∈ setsAt s) :
    X.card = 4 ∧ parallelogram X ∧ ∑ x ∈ X, x = s+s := by
  obtain ⟨C,hc,rfl⟩ := mem_image.mp h
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hc
  obtain ⟨S,T,hst,rfl⟩ := card_eq_two.mp hc
  obtain ⟨hS,hT⟩ := (show S ∈ pairs s ∧ T ∈ pairs s by
    simpa [insert_subset_iff] using hs)
  have hdis : Disjoint S T := disjoint s hS hT hst
  obtain ⟨cs,es⟩ := mem_pairs.mp hS
  obtain ⟨ct,et⟩ := mem_pairs.mp hT
  rw [join_two,card_union_of_disjoint hdis,cs,ct,sum_union hdis,es,et]
  refine ⟨rfl,parallelogram_iff.mpr ?_,rfl⟩
  obtain ⟨a,d,had,rfl⟩ := card_eq_two.mp cs
  obtain ⟨b,c,hbc,rfl⟩ := card_eq_two.mp ct
  rw [sum_pair had] at es
  rw [sum_pair hbc] at et
  exact ⟨a,b,c,d,by ext x; simp; tauto, es.trans et.symm⟩

theorem at_of_four {X : Finset G} (hc : X.card = 4) (hp : parallelogram X) :
    ∃ s, X ∈ setsAt s := by
  obtain ⟨a,b,c,d,rfl,he⟩ := parallelogram_iff.mp hp
  obtain ⟨hab,hac,had,hbc,_,_⟩ := distinct_four hc
  have hne : ({a,d} : Finset G) ≠ {b,c} := by
    intro e
    have ha : a ∈ ({b,c} : Finset G) := e ▸ mem_insert_self a {d}
    simp [hab,hac] at ha
  refine ⟨a+d,mem_image.mpr ⟨{{a,d},{b,c}},mem_powersetCard.mpr
    ⟨insert_subset (make_pair had rfl) (singleton_subset_iff.mpr (make_pair hbc he.symm)),
    card_pair hne⟩,?_⟩⟩
  rw [join_two]
  ext x
  simp
  tauto

/-- Ordered by common pair sum, the fibers are disjoint. -/
theorem four_count (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G]
    (ht : 5 < (Nat.card G).minFac) :
    (((univ : Finset G).powersetCard 4).filter (fun X => (sums 2 X).card = 5)).card =
      Fintype.card G * ((Fintype.card G - 1)/2).choose 2 := by
  have hf : ((univ : Finset G).powersetCard 4).filter (fun X => (sums 2 X).card = 5) =
      univ.biUnion setsAt := by
    ext X
    simp only [mem_filter,mem_powersetCard,subset_univ,true_and,mem_biUnion,mem_univ]
    constructor
    · rintro ⟨hc,he⟩
      exact at_of_four hc ((pair_four hc ht).mp he)
    · rintro ⟨s,hs⟩
      obtain ⟨hc,hp,_⟩ := sum_at hs
      exact ⟨hc,(pair_four hc ht).mpr hp⟩
  have hd : (↑(univ : Finset G) : Set G).PairwiseDisjoint setsAt := by
    rw [pairwiseDisjoint_iff]
    rintro s _ t _ ⟨X,hX⟩
    obtain ⟨hs,ht'⟩ := mem_inter.mp hX
    exact double_injective ht ((sum_at hs).2.2.symm.trans (sum_at ht').2.2)
  rw [hf,card_biUnion hd]
  simp [count_at ht]

end Restricted.Four
