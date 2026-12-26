module

public import Restricted.ZeroMaximum
public import Restricted.Classification

@[expose] public section
/-!
# All positive divisors of p−2

At size h+t the missing value for t summands complementary to h
summands is the total of the set. Normalize that hole by translation.
The previously classified family has total zero, so the translation
was zero. This handles either ordering of h and t, including h = 5
modulo 17. At either endpoint the sole maximum set is the set of
nonzero residues.
-/

namespace Restricted.Zero
open Finset Orbits

def divisorFamily (p h t : ℕ) [NeZero p] : Finset (Finset (ZMod p)) :=
  if min h t = 1 then {univ.erase 0} else family p (min h t) (max h t)

def divisorCount (p h t : ℕ) : ℕ :=
  if min h t = 1 then 1 else (p-1)/2 + extraCount p (min h t) (max h t)

/-- The bound, attainment, exact list and count of all maximizing sets. -/
def DivisorResult (p h t : ℕ) [NeZero p] : Prop :=
  (∀ X : Finset (ZMod p), 0 ∉ sums h X → X.card ≤ h+t) ∧
  (∃ X : Finset (ZMod p), X.card = h+t ∧ 0 ∉ sums h X) ∧
  maxima p h = divisorFamily p h t ∧
  (maxima p h).card = divisorCount p h t

section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {h t : ℕ}

theorem singleton_sums (X : Finset G) : sums 1 X = X := by
  ext x
  constructor
  · intro hx
    obtain ⟨B,hB,hx'⟩ := mem_image.mp hx
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hB
    obtain ⟨b,rfl⟩ := card_eq_one.mp hc
    rw [sum_singleton] at hx'
    exact hx' ▸ singleton_subset_iff.mp hs
  · intro hx
    exact mem_image.mpr ⟨{x},mem_powersetCard.mpr
      ⟨singleton_subset_iff.mpr hx,card_singleton _⟩,sum_singleton _ _⟩

theorem complement_zero {X : Finset G} (hc : X.card = h+t) :
    0 ∈ sums h X ↔ (∑ x ∈ X, x) ∈ sums t X := by
  constructor
  · intro hz
    obtain ⟨B,hB,he⟩ := mem_image.mp hz
    obtain ⟨hs,hb⟩ := mem_powersetCard.mp hB
    refine mem_image.mpr ⟨X \ B,mem_powersetCard.mpr ⟨sdiff_subset,?_⟩,?_⟩
    · rw [card_sdiff_of_subset hs]; omega
    · rw [sum_sdiff_eq_sub hs,he,sub_zero]
  · intro hz
    obtain ⟨B,hB,he⟩ := mem_image.mp hz
    obtain ⟨hs,hb⟩ := mem_powersetCard.mp hB
    refine mem_image.mpr ⟨X \ B,mem_powersetCard.mpr ⟨sdiff_subset,?_⟩,?_⟩
    · rw [card_sdiff_of_subset hs]; omega
    · rw [sum_sdiff_eq_sub hs,he,sub_self]

end

variable {p h t : ℕ} [Fact p.Prime]

theorem shift_away {X : Finset (ZMod p)} {b : ZMod p} (hm : t • b ∉ sums t X) :
    0 ∉ sums t (shift (-b) X) := by
  have hi : Function.Injective (fun x : ZMod p => x + -b) := fun _ _ e => add_right_cancel e
  intro hz
  unfold sums shift at hz
  rw [pick_image X _ hi.injOn] at hz
  obtain ⟨B,hB,he⟩ := mem_image.mp hz
  obtain ⟨C,hC,rfl⟩ := mem_image.mp hB
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hC
  rw [sum_image (hi.injOn.mono hs),sum_add_distrib,sum_const,hc,smul_neg,
    ← sub_eq_add_neg,sub_eq_zero] at he
  exact hm (mem_image.mpr ⟨C,hC,he⟩)

/-- Complementation preserves zero avoidance at the specified size as
soon as all normalized complementary sets have zero total. -/
theorem complement_avoid (hh : 1 ≤ h) (ht : 1 ≤ t) (hp : h*t+2 = p)
    (hzero : ∀ Y : Finset (ZMod p), Y.card = t+h → 0 ∉ sums t Y → ∑ y ∈ Y, y = 0)
    {X : Finset (ZMod p)} (hc : X.card = h+t) :
    0 ∉ sums h X ↔ 0 ∉ sums t X := by
  rw [not_iff_not.mpr (complement_zero hc)]
  constructor
  · intro hm
    have hK : Recovery.Good (ZMod p) (h*t) := Recovery.good_of_char (by omega : h*t+1 < p)
    have hhn := hK h hh (by have := Nat.mul_le_mul_left h ht; omega)
    have htn := hK t ht (by have := Nat.mul_le_mul_right t hh; omega)
    let b := (∑ x ∈ X, x) / (t : ZMod p)
    have hb : t • b = ∑ x ∈ X, x := by
      rw [nsmul_eq_mul]
      exact mul_div_cancel₀ _ htn
    have hy := hzero (shift (-b) X) (by rw [shift_card,hc,Nat.add_comm])
      (shift_away (by rwa [hb]))
    have hi : Function.Injective (fun x : ZMod p => x + -b) := fun _ _ e => add_right_cancel e
    rw [shift,sum_image hi.injOn,sum_add_distrib,sum_const,hc,smul_neg,
      ← sub_eq_add_neg,sub_eq_zero,← hb,add_smul] at hy
    have hsmall : h • b = 0 := add_right_cancel (hy.symm.trans (zero_add _).symm)
    rw [nsmul_eq_mul] at hsmall
    have hb0 := (mul_eq_zero.mp hsmall).resolve_left hhn
    rwa [← hb,hb0,smul_zero] at hm
  · intro hm
    rwa [hzero X (by omega) hm]


/-- A classification at the target size and the total of every listed set. -/
structure DivisorTable (p h t : ℕ) [Fact p.Prime] : Prop where
  member : ∀ X : Finset (ZMod p), X ∈ divisorFamily p h t ↔ X.card = h+t ∧ 0 ∉ sums h X
  total : ∀ X ∈ divisorFamily p h t, ∑ x ∈ X, x = 0
  count : (divisorFamily p h t).card = divisorCount p h t

theorem endpoint_table (ht : 1 ≤ t) (hp : 1*t+2 = p) : DivisorTable p 1 t := by
  rw [one_mul] at hp
  have hD : divisorFamily p 1 t = {univ.erase 0} := by
    rw [divisorFamily,min_eq_left ht,ite_eq_left rfl]
  have hs : ((univ : Finset (ZMod p)).erase 0).card = 1+t := by
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]; omega
  refine ⟨?_,?_,?_⟩
  · intro X
    rw [hD,mem_singleton,singleton_sums]
    constructor
    · rintro rfl
      exact ⟨hs,notMem_erase _ _⟩
    · rintro ⟨hc,hz⟩
      refine eq_of_subset_of_card_le ?_ (by omega)
      intro x hx
      exact mem_erase.mpr ⟨fun e => hz (e ▸ hx),mem_univ _⟩
  · intro X hx
    rw [hD,mem_singleton] at hx
    subst X
    have hK : Recovery.Good (ZMod p) 1 := Recovery.good_of_char (by omega : 1+1 < p)
    have h2 : (2 : ZMod p) ≠ 0 := by simpa using hK 2 (by decide) (by decide)
    apply reflected_zero_total h2
    intro x hx
    rw [zero_sub]
    exact mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hx).1,mem_univ _⟩
  · rw [hD,card_singleton,divisorCount,min_eq_left ht,ite_eq_left rfl]

theorem shorter_table (hh : 1 ≤ h) (ht : h ≤ t) (hp : h*t+2 = p) :
    DivisorTable p h t := by
  by_cases h₁ : h = 1
  · subst h; exact endpoint_table ht hp
  have h₃ : 3 ≤ h := by
    have ho := (Fact.out : p.Prime).eq_two_or_odd
    by_contra! hlt
    rw [show h = 2 by omega] at hp
    omega
  have hD : divisorFamily p h t = family p h t := by
    rw [divisorFamily,min_eq_left ht,max_eq_right ht,ite_eq_right h₁]
  refine ⟨?_,?_,?_⟩
  · rw [hD]; exact family_iff prime_regular h₃ ht hp
  · rw [hD]; exact fun _ => family_total h₃ ht hp
  · rw [hD,divisorCount,min_eq_left ht,max_eq_right ht,ite_eq_right h₁,family_card h₃ ht hp]

theorem divisor_table (hh : 1 ≤ h) (ht : 1 ≤ t) (hp : h*t+2 = p) :
    DivisorTable p h t := by
  rcases le_total h t with hle|hle
  · exact shorter_table hh hle hp
  have hy := shorter_table ht hle (by rwa [Nat.mul_comm] : t*h+2 = p)
  have hD : divisorFamily p h t = divisorFamily p t h := by
    rw [divisorFamily,divisorFamily,min_comm h t,max_comm h t]
  have ht0 (Y : Finset (ZMod p)) (hc : Y.card = t+h) (ha : 0 ∉ sums t Y) :
      ∑ y ∈ Y, y = 0 := hy.total _ ((hy.member Y).mpr ⟨hc,ha⟩)
  refine ⟨?_,?_,?_⟩
  · intro X
    rw [hD,hy.member,Nat.add_comm t h]
    exact and_congr_right (fun hc => (complement_avoid hh ht hp ht0 hc).symm)
  · rw [hD]; exact hy.total
  · rw [hD,hy.count,divisorCount,divisorCount,min_comm h t,max_comm h t]

/-- All one-point deletions of a larger avoiding set would have total zero. -/
theorem divisor_upper (hh : 1 ≤ h) (ht : 1 ≤ t) (data : DivisorTable p h t)
    (X : Finset (ZMod p)) (hz : 0 ∉ sums h X) : X.card ≤ h+t := by
  by_contra! hlt
  obtain ⟨C,hC,hcard⟩ := exists_subset_card_eq (show h+t+1 ≤ X.card by omega)
  have single (x : ZMod p) (hx : x ∈ C) : x = ∑ y ∈ C, y := by
    have hzero : 0 ∉ sums h (C.erase x) := fun he =>
      hz (sums_mono ((erase_subset x C).trans hC) he)
    have hsize : (C.erase x).card = h+t := by rw [card_erase_of_mem hx,hcard]; omega
    have he := data.total _ ((data.member _).mpr ⟨hsize,hzero⟩)
    have hs := add_sum_erase C (fun y => y) hx
    rwa [he,add_zero] at hs
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < C.card by omega)
  exact hne ((single x hx).trans (single y hy).symm)

end Restricted.Zero

namespace Restricted
open Finset Restricted.Zero

/-- All positive factorizations of p−2, with the number of summands
specified by the first factor. The size bound is sharp and every
maximum set is described and counted. -/
theorem zero_divisors {p h t : ℕ} [Fact p.Prime]
    (hh : 1 ≤ h) (ht : 1 ≤ t) (hp : h*t+2 = p) : Zero.DivisorResult p h t := by
  have data := divisor_table hh ht hp
  have hb := divisor_upper hh ht data
  have hpos : 0 < (divisorFamily p h t).card := by
    have : 0 < h*t := Nat.mul_pos hh ht
    rw [data.count,divisorCount]
    split <;> omega
  obtain ⟨Y,hY⟩ := card_pos.mp hpos
  obtain ⟨hsize,hzY⟩ := (data.member Y).mp hY
  have he : maxima p h = divisorFamily p h t := by
    ext X
    rw [mem_maxima,data.member]
    constructor
    · rintro ⟨hz,hs⟩
      exact ⟨le_antisymm (hb X hz) (hsize ▸ hs Y hzY),hz⟩
    · rintro ⟨hX,hz⟩
      exact ⟨hz,fun Z hZ => (hb Z hZ).trans_eq hX.symm⟩
  exact ⟨hb,⟨Y,hsize,hzY⟩,he,by rw [he,data.count]⟩

end Restricted
