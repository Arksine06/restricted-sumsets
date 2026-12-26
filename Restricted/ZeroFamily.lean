module

public import Restricted.ZeroCount
public import Restricted.ProjectionDegree

@[expose] public section
/-!
# Classification of sets of cardinality k+l missing the k-term zero sum
when p = kl+2

Let C be the centered progression with step two. Every nonzero multiple
of C avoids zero. Outside the two exceptional triples, the inverse
theorem forces every such set to have this form.
-/

namespace Restricted.Zero
open Finset Orbits

def extras (p k l : ℕ) [NeZero p] : Finset (Finset (ZMod p)) :=
  if p = 11 ∧ k = 3 ∧ l = 3 then dilates (insert (0 : ZMod p) (squareSet p))
  else if p = 17 ∧ k = 3 ∧ l = 5 then dilates (squareSet p)
  else ∅

def family (p k l : ℕ) [NeZero p] : Finset (Finset (ZMod p)) :=
  dilates (centered p (k+l)) ∪ extras p k l

def extraCount (p k l : ℕ) : ℕ :=
  if (p = 11 ∧ k = 3 ∧ l = 3) ∨ (p = 17 ∧ k = 3 ∧ l = 5) then 2 else 0

theorem total11 : ∑ b ∈ B11, b = 0 := by decide +kernel

theorem total17 : ∑ b ∈ B17, b = 0 := by decide +kernel

theorem family11 : family 11 3 3 = normalizedSets 11 zero11 := by
  rw [table11.1]
  rfl

theorem family17 : family 17 3 5 = normalizedSets 17 zero17 := by
  rw [table17.1]
  rfl

variable {p k l n : ℕ} [Fact p.Prime]

theorem ordinary_family (h11 : ¬ (p = 11 ∧ k = 3 ∧ l = 3))
    (h17 : ¬ (p = 17 ∧ k = 3 ∧ l = 5)) :
    family p k l = dilates (centered p (k+l)) := by
  rw [family, extras, ite_eq_right h11, ite_eq_right h17, union_empty]

theorem family_card (hk : 3 ≤ k) (hl : k ≤ l) (hp : k*l+2 = p) :
    (family p k l).card = (p-1)/2 + extraCount p k l := by
  by_cases h11 : p = 11 ∧ k = 3 ∧ l = 3
  · obtain ⟨rfl,rfl,rfl⟩ := h11
    rw [family11,size11.1]
    rfl
  by_cases h17 : p = 17 ∧ k = 3 ∧ l = 5
  · obtain ⟨rfl,rfl,rfl⟩ := h17
    rw [family17,size17.1]
    rfl
  rw [ordinary_family h11 h17,count_centered (by omega) (boundary hk hl hp),
    extraCount,ite_eq_right (not_or.mpr ⟨h11,h17⟩),Nat.add_zero]

theorem centered_member (hk : 3 ≤ k) (hl : k ≤ l) (hp : k*l+2 = p)
    {X : Finset (ZMod p)} (hx : X ∈ dilates (centered p (k+l))) :
    X.card = k+l ∧ 0 ∉ sums k X := by
  obtain ⟨a,ha,rfl⟩ := (mem_dilates _ _).mp hx
  have hn := boundary hk hl hp
  have hd := mul_ne_zero (two_ne_zero (by omega) hn) ha
  rw [centered_eq]
  refine ⟨?_, (ap_zero_iff hk hl hp _ hd).mpr (center_sum _ _)⟩
  unfold positions
  rw [card_image_of_injOn (affine_inj _ _ _ (fun i hi => by
    rw [order_eq hd]; have := mem_range.mp hi; omega)), card_range]

theorem avoid_eq (hp : k*l+2 = p)
    {X : Finset (ZMod p)} (hc : X.card = k+l) (hz : 0 ∉ sums k X) :
    (sums k X).card = k*l+1 := by
  have hn : p ≤ (Nat.card (ZMod p)).minFac := by
    rw [Nat.card_eq_fintype_card,ZMod.card,(Fact.out : p.Prime).minFac_eq]
  have hsub : sums k X ⊆ univ.erase 0 := by
    intro y hy
    exact mem_erase.mpr ⟨fun h => hz (h ▸ hy),mem_univ _⟩
  have hu := card_le_card hsub
  rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at hu
  have hsubk : X.card-k = l := by omega
  have hlow := Projection.lower_of_degree Projection.degreeData p (k+l)
    (ZMod p) X k hc (by omega) hn (by rw [hsubk]; omega)
  rw [hsubk] at hlow
  omega

theorem family_iff (reg : PrimeRegular) (hk : 3 ≤ k) (hl : k ≤ l) (hp : k*l+2 = p)
    (X : Finset (ZMod p)) :
    X ∈ family p k l ↔ X.card = k+l ∧ 0 ∉ sums k X := by
  by_cases h11 : p = 11 ∧ k = 3 ∧ l = 3
  · obtain ⟨rfl,rfl,rfl⟩ := h11
    rw [family11, mem_normal search11 good11]
  by_cases h17 : p = 17 ∧ k = 3 ∧ l = 5
  · obtain ⟨rfl,rfl,rfl⟩ := h17
    rw [family17, mem_normal search17 good17]
  rw [ordinary_family h11 h17]
  refine ⟨centered_member hk hl hp, ?_⟩
  rintro ⟨hc,hz⟩
  obtain ⟨a,d,hd,rfl⟩ := reg p k l Fact.out hk hl (by omega) h11 h17 X hc (avoid_eq hp hc hz)
  exact centered_converse (two_ne_zero (by omega) (boundary hk hl hp)) hd
    ((ap_zero_iff hk hl hp a hd).mp hz)

theorem dilate_total {B X : Finset (ZMod p)} (hB : ∑ b ∈ B, b = 0)
    (hx : X ∈ dilates B) : ∑ x ∈ X, x = 0 := by
  obtain ⟨a,ha,rfl⟩ := (mem_dilates _ _).mp hx
  have hinj : Function.Injective (a * ·) := fun _ _ he => mul_left_cancel₀ ha he
  rw [dilate,sum_image hinj.injOn,← mul_sum,hB,mul_zero]

theorem family_total (hk : 3 ≤ k) (hl : k ≤ l) (hp : k*l+2 = p)
    {X : Finset (ZMod p)} (hx : X ∈ family p k l) : ∑ x ∈ X, x = 0 := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨a,_,rfl⟩ := (mem_dilates _ _).mp h
    exact reflected_zero_total (two_ne_zero (by omega) (boundary hk hl hp)) (centered_reflects _ _)
  unfold extras at h
  split at h
  · rename_i he
    obtain ⟨rfl,_,_⟩ := he
    exact dilate_total total11 h
  split at h
  · rename_i he
    obtain ⟨rfl,_,_⟩ := he
    exact dilate_total total17 h
  exact False.elim (notMem_empty _ h)

end Restricted.Zero
