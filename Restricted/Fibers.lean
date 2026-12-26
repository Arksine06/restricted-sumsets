module

public import Restricted.FibersBase
public import Restricted.Ordinary

@[expose] public section
/-!
# Projected sums and occupation vectors

Selections of distinct elements within disjoint fibers add without
violating the distinctness requirement. We bound the cardinality of
one projected fiber from below by maximizing over occupation vectors.
-/

open Finset Polynomial
open scoped Pointwise
namespace Restricted.Projection

variable {q : ℕ}

section Ordered
variable [hq : Fact q.Prime]
variable {κ : Type*}

/-- The Frobenius calculation works in the endomorphism ring of the
ordered tensor space, which need not be commutative. -/
theorem commuting_Frobenius {R : Type*} [Ring R] [CharP R q]
    (s : Finset κ) (T : κ → R) (hc : ∀ i j, Commute (T i) (T j)) :
    (∑ i ∈ s, T i) ^ q = ∑ i ∈ s, (T i) ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hq.out.ne_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha,
      add_pow_char_of_commute q (Commute.sum_right s T (T a) (fun i _ => hc a i)), ih]

end Ordered

section Counting
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {p k : ℕ}
variable {φ : G →+ ZMod q} {B : Finset G}

/-- Element fiber over a single quotient value. -/
def fiber (φ : G →+ ZMod q) (B : Finset G) (a : ZMod q) : Finset G :=
  B.filter fun x => φ x = a

/-- The partial restricted sums supported on the fiber labels in s, with
the projected sum and selection size prescribed by j on those labels. -/
def partialFiber (φ : G →+ ZMod q) (B : Finset G) (j : ZMod q → ℕ)
    (s : Finset (ZMod q)) : Finset G :=
  fiber φ (sums (∑ a ∈ s, j a) (B.filter fun x => φ x ∈ s)) (∑ a ∈ s, j a • a)

theorem partialFiber_empty (φ : G →+ ZMod q) (B : Finset G) (j : ZMod q → ℕ) :
    0 ∈ partialFiber φ B j ∅ := by
  unfold partialFiber fiber
  rw [sum_empty, sum_empty]
  refine mem_filter.mpr ⟨?_, map_zero φ⟩
  exact mem_image.mpr ⟨∅, mem_powersetCard.mpr ⟨empty_subset _, card_empty⟩, sum_empty⟩

theorem partialFiber_insert (φ : G →+ ZMod q) (B : Finset G) (j : ZMod q → ℕ)
    {a : ZMod q} {s : Finset (ZMod q)} (ha : a ∉ s) :
    sums (j a) (fiber φ B a) + partialFiber φ B j s ⊆ partialFiber φ B j (insert a s) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨hub, huc⟩ := mem_powersetCard.mp hu
  obtain ⟨hys, hyp⟩ := mem_filter.mp hy
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hys
  obtain ⟨hvb, hvc⟩ := mem_powersetCard.mp hv
  have hd : Disjoint u v := by
    refine disjoint_left.mpr ?_
    intro t ht ht'
    exact ha ((mem_filter.mp (hub ht)).2 ▸ (mem_filter.mp (hvb ht')).2)
  unfold partialFiber fiber
  rw [sum_insert ha, sum_insert ha]
  refine mem_filter.mpr ⟨mem_image.mpr ⟨u ∪ v, mem_powersetCard.mpr ⟨?_, ?_⟩, sum_union hd⟩, ?_⟩
  · intro t ht
    rcases mem_union.mp ht with h | h
    · obtain ⟨hb, he⟩ := mem_filter.mp (hub h)
      exact mem_filter.mpr ⟨hb, mem_insert.mpr (Or.inl he)⟩
    · obtain ⟨hb, he⟩ := mem_filter.mp (hvb h)
      exact mem_filter.mpr ⟨hb, mem_insert.mpr (Or.inr he)⟩
  · rw [card_union_of_disjoint hd, huc, hvc]
  · rw [map_add, hyp, map_sum]
    have hp : (∑ t ∈ u, φ t) = ∑ _ ∈ u, a :=
      sum_congr rfl (fun t ht => (mem_filter.mp (hub ht)).2)
    rw [hp, sum_const, huc]

/-- Iteration of the ordinary sumset estimate, with truncation allowed at
every intermediate step. The selected summands come from disjoint fibers. -/
theorem count_partial (hp : 0 < p)
    [Finite G] (hmin : p ≤ (Nat.card G).minFac)
    {j w : ZMod q → ℕ}
    (hs : ∀ a, min p (w a + 1) ≤ (sums (j a) (fiber φ B a)).card)
    (s : Finset (ZMod q)) :
    min p ((∑ a ∈ s, w a) + 1) ≤ (partialFiber φ B j s).card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, zero_add]
    exact (min_le_right _ _).trans (card_pos.mpr ⟨0, partialFiber_empty φ B j⟩)
  | @insert a s ha ih =>
    rw [sum_insert ha]
    have ha' := hs a
    have hb : (sums (j a) (fiber φ B a)).Nonempty := card_pos.mp (by omega)
    have hc : (partialFiber φ B j s).Nonempty := card_pos.mp (by omega)
    apply le_trans _ (card_le_card (partialFiber_insert φ B j ha))
    apply le_trans _ (ordinary_bound hmin hb hc)
    omega

variable [Fact q.Prime]

/-- A single occupation vector supplies a lower bound, even when several
vectors land in the same projected sum. -/
theorem count_vector (hp : 0 < p)
    [Finite G] (hmin : p ≤ (Nat.card G).minFac)
    {j : ZMod q → ℕ} {r : ZMod q} (hk : ∑ a, j a = k) (hr : ∑ a, j a • a = r)
    (hs : ∀ a, min p (j a * ((fiber φ B a).card - j a) + 1) ≤
      (sums (j a) (fiber φ B a)).card) :
    min p ((∑ a, j a * ((fiber φ B a).card - j a)) + 1) ≤
      (fiber φ (sums k B) r).card := by
  have ht := count_partial hp hmin
    (w := fun a => j a * ((fiber φ B a).card - j a)) hs univ
  unfold partialFiber at ht
  simpa only [hk, hr, mem_univ, filter_true] using ht

variable {n l : ℕ}

/-- An enumeration of the projected multiset with its exact multiplicities. -/
theorem enumerate_caps (φ : G →+ ZMod q) (h : B.card = n) :
    ∃ x : Fin n → ZMod q, ∀ a, caps x a = (fiber φ B a).card := by
  let e := (Finset.equivFinOfCardEq h).symm
  let f : Fin n → G := fun i => (e i : G)
  have hi : Function.Injective f := fun _ _ h' => e.injective (Subtype.ext h')
  have hr : univ.image f = B := by
    ext b
    constructor
    · intro hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      exact (e i).property
    · intro hb
      obtain ⟨i,he⟩ := e.surjective ⟨b,hb⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val he⟩
  refine ⟨φ ∘ f, ?_⟩
  intro a
  unfold fiber
  rw [← hr, filter_image, card_image_of_injective _ hi]
  rfl

omit [Fact q.Prime] [DecidableEq G] in
theorem fiber_lt (h : 1 < (B.image φ).card) (a : ZMod q) :
    (fiber φ B a).card < B.card := by
  by_contra! hge
  have he : fiber φ B a = B := eq_of_subset_of_card_le (filter_subset _ _) hge
  have hsub : B.image φ ⊆ {a} := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact mem_singleton.mpr (mem_filter.mp (show t ∈ fiber φ B a by rwa [he])).2
  exact (not_le.mpr h) (by simpa only [card_singleton] using card_le_card hsub)

omit [DecidableEq G] in
/-- A local weight can only decrease because both the selected and the
unselected dimensions in each fiber can only decrease. -/
theorem local_weight {j : ZMod q → ℕ} (h : ∀ a, j a ≤ (fiber φ B a).card)
    (hk : ∑ a, j a = k) (hc : B.card = k+l) (a : ZMod q) :
    j a * ((fiber φ B a).card - j a) ≤ k*l := by
  have hu : ∑ b, (fiber φ B b).card = B.card := by
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have hv : ∑ b, ((fiber φ B b).card - j b) = l := by
    rw [sum_tsub_distrib _ (fun b _ => h b), hu, hc, hk, Nat.add_sub_cancel_left]
  exact Nat.mul_le_mul
    ((single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq hk)
    ((single_le_sum (f := fun b => (fiber φ B b).card - j b)
      (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq hv)

/-- For each r the maximal admissible exponent is a lower bound on
its fiber size. Smaller-set bounds are needed only in the strict range. -/
theorem count_multiplicity [Finite G] (hp : k*l+1 < p)
    (hmin : p ≤ (Nat.card G).minFac) (hc : B.card = k+l)
    (hnc : 1 < (B.image φ).card)
    (ih : ∀ (A : Finset G) (t : ℕ), A.card < B.card → t ≤ A.card →
      t * (A.card - t) + 1 < p → t * (A.card - t) + 1 ≤ (sums t A).card)
    {x : Fin (k+l) → ZMod q} (hx : ∀ a, caps x a = (fiber φ B a).card)
    (r : ZMod q) :
    min p (multiplicity x k r) ≤ (fiber φ (sums k B) r).card := by
  by_cases htop : p ≤ (fiber φ (sums k B) r).card
  · exact (min_le_left _ _).trans htop
  apply (min_le_right _ _).trans
  unfold multiplicity
  apply Finset.sup_le
  intro j hj
  obtain ⟨hcap,hk,hr⟩ := (mem_filter.mp hj).2
  simp only [hx] at hcap ⊢
  have hh := count_vector (by omega : 0 < p) hmin (φ := φ) (B := B)
    (j := fun a => (j a : ℕ)) hk hr (fun a => (min_le_right _ _).trans
      (ih _ _ (fiber_lt hnc a) (hcap a)
        ((Nat.add_le_add_right (local_weight (j := fun b => (j b : ℕ)) hcap hk hc a) 1).trans_lt hp)))
  exact (min_le_iff.mp hh).resolve_left htop

end Counting
end Restricted.Projection
