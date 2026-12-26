module

public import Restricted.ZeroFamily

@[expose] public section
/-!
# Maximum sets avoiding a k-term zero sum at p = kl+2

The size bound follows from the classification at size k+l. Every
listed set has sum zero. A larger avoiding set would contain a subset
with k+l+1 elements, all of whose one-element deletions have sum zero.
Two different elements cannot both equal the total of this subset.
-/

namespace Restricted.Zero
open Finset Orbits

def IsMaximum {p : ℕ} (k : ℕ) (X : Finset (ZMod p)) : Prop :=
  0 ∉ sums k X ∧ ∀ Y : Finset (ZMod p), 0 ∉ sums k Y → Y.card ≤ X.card

noncomputable def maxima (p k : ℕ) [NeZero p] : Finset (Finset (ZMod p)) := by
  classical
  exact univ.powerset.filter (IsMaximum k)

variable {p k l : ℕ} [Fact p.Prime]

theorem mem_maxima (X : Finset (ZMod p)) : X ∈ maxima p k ↔ IsMaximum k X := by
  classical
  simp [maxima]

theorem sums_mono {X Y : Finset (ZMod p)} (h : X ⊆ Y) :
    sums k X ⊆ sums k Y := by
  intro y hy
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hy
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
  exact mem_image.mpr ⟨A,mem_powersetCard.mpr ⟨hs.trans h,hc⟩,rfl⟩

theorem card_le_of_family (hk : 3 ≤ k) (hl : k ≤ l) (hp : k*l+2 = p)
    (hc : ∀ X, X ∈ family p k l ↔ X.card = k+l ∧ 0 ∉ sums k X)
    {X : Finset (ZMod p)} (hz : 0 ∉ sums k X) : X.card ≤ k+l := by
  by_contra! hlt
  obtain ⟨C,hC,hcard⟩ := exists_subset_card_eq (show k+l+1 ≤ X.card by omega)
  have single (x : ZMod p) (hx : x ∈ C) : x = ∑ y ∈ C, y := by
    have hzero : 0 ∉ sums k (C.erase x) := fun h =>
      hz (sums_mono ((erase_subset x C).trans hC) h)
    have hsize : (C.erase x).card = k+l := by rw [card_erase_of_mem hx,hcard]; omega
    have he := family_total hk hl hp ((hc _).mpr ⟨hsize,hzero⟩)
    have hh := add_sum_erase C (fun y => y) hx
    rwa [he,add_zero] at hh
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < C.card by omega)
  exact hne ((single x hx).trans (single y hy).symm)

theorem attained (hk : 3 ≤ k) (hl : k ≤ l) (hp : k*l+2 = p) :
    ∃ X : Finset (ZMod p), X.card = k+l ∧ 0 ∉ sums k X := by
  refine ⟨dilate 1 (centered p (k+l)),centered_member hk hl hp ?_⟩
  exact (mem_dilates _ _).mpr ⟨1,one_ne_zero,rfl⟩

/-- A maximum size, an attaining set, the exact family, and its count. -/
def Result (p k l : ℕ) [NeZero p] : Prop :=
  (∀ X : Finset (ZMod p), 0 ∉ sums k X → X.card ≤ k+l) ∧
  (∃ X : Finset (ZMod p), X.card = k+l ∧ 0 ∉ sums k X) ∧
  maxima p k = family p k l ∧
  (maxima p k).card = (p-1)/2 + extraCount p k l

theorem result_of_family (hk : 3 ≤ k) (hl : k ≤ l) (hp : k*l+2 = p)
    (hc : ∀ X, X ∈ family p k l ↔ X.card = k+l ∧ 0 ∉ sums k X) :
    Result p k l := by
  have hb : ∀ X : Finset (ZMod p), 0 ∉ sums k X → X.card ≤ k+l :=
    fun _ => card_le_of_family hk hl hp hc
  have ht := attained hk hl hp
  have he : maxima p k = family p k l := by
    ext X
    rw [mem_maxima, hc]
    constructor
    · rintro ⟨hz,hs⟩
      obtain ⟨Y,hY,hzY⟩ := ht
      exact ⟨le_antisymm (hb X hz) (hY ▸ hs Y hzY),hz⟩
    · rintro ⟨hX,hz⟩
      exact ⟨hz,fun Y hy => (hb Y hy).trans_eq hX.symm⟩
  exact ⟨hb,ht,he,by rw [he,family_card hk hl hp]⟩

theorem exceptional11 : Result 11 3 3 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact result_of_family (by decide) (by decide) (by decide) fun X =>
    by rw [family11,mem_normal search11 good11]

theorem exceptional17 : Result 17 3 5 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact result_of_family (by decide) (by decide) (by decide) fun X =>
    by rw [family17,mem_normal search17 good17]

/-- The zero-sum corollary only needs the regular prime-field direction. -/
theorem result_of_regular (reg : PrimeRegular) (hk : 3 ≤ k) (hl : k ≤ l)
    (hp : k*l+2 = p) : Result p k l :=
  result_of_family hk hl hp (family_iff reg hk hl hp)

end Restricted.Zero
