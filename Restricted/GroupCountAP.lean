module

public import Restricted.GroupCountSteps

@[expose] public section
/-! Counting all arithmetic progressions without repeated parametrizations. -/

namespace Restricted.Count
open Finset

theorem constant_fibers {α β : Type*} [DecidableEq β] (D : Finset α) (f : α → β) {r : ℕ}
    (h : ∀ x ∈ D, (D.filter fun y => f y = f x).card = r) :
    (D.image f).card * r = D.card := by
  have hf : ∀ X ∈ D.image f, (D.filter fun y => f y = X).card = r := by
    intro X hx
    obtain ⟨x, hy, rfl⟩ := mem_image.mp hx
    exact h x hy
  have hall : (D.filter fun y => f y ∈ D.image f) = D :=
    filter_true_of_mem (fun y hy => mem_image_of_mem f hy)
  have hc := sum_card_fiberwise_eq_card_filter D (D.image f) f
  rwa [hall,sum_const_nat hf] at hc

variable (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G]

def apParams : Finset (G × G) := univ ×ˢ (univ.erase 0)
def progressions (n : ℕ) : Finset (Finset G) :=
  (apParams G).image (fun z => positions (range n) z.1 z.2)

variable {G} {n : ℕ} {a d : G}

theorem mem_apParams {z : G × G} : z ∈ apParams G ↔ z.2 ≠ 0 := by
  simp [apParams]

theorem mem_progressions {X : Finset G} : X ∈ progressions G n ↔ AP X n := by
  constructor
  · intro hx
    obtain ⟨z,hz,he⟩ := mem_image.mp hx
    exact ⟨z.1,z.2,mem_apParams.mp hz,he.symm⟩
  · rintro ⟨a,d,hd,he⟩
    exact mem_image.mpr ⟨(a,d),mem_apParams.mpr hd,he.symm⟩

omit [DecidableEq G] in
theorem order_lower (hd : d ≠ 0) : (Nat.card G).minFac ≤ addOrderOf d := by
  have ho : 2 ≤ addOrderOf d := by
    have hn : addOrderOf d ≠ 1 := by
      intro he
      have ht := addOrderOf_nsmul_eq_zero d
      rw [he,one_smul] at ht
      exact hd ht
    have := addOrderOf_pos d
    omega
  exact Nat.minFac_le_of_dvd ho (addOrderOf_dvd_natCard d)

theorem size_ap (hn : n ≤ (Nat.card G).minFac) {X : Finset G} (h : AP X n) :
    X.card = n := by
  obtain ⟨a,d,hd,rfl⟩ := h
  have hb := hn.trans (order_lower hd)
  rw [positions, card_image_of_injOn (affine_inj _ _ _ (fun _ hi => (mem_range.mp hi).trans_le hb)),
    card_range]

theorem ap_fiber (hn : 2 ≤ n) (ho : n+2 ≤ (Nat.card G).minFac)
    (a : G) (hd : d ≠ 0) :
    ((apParams G).filter fun z =>
      positions (range n) z.1 z.2 = positions (range n) a d) =
      {(a,d),(a+(n-1) • d,-d)} := by
  ext ⟨b,e⟩
  simp only [mem_filter,mem_apParams,mem_insert,mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨he,h⟩
    exact parameters hn (ho.trans (order_lower hd)) he h
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨hd,rfl⟩
    · exact ⟨neg_ne_zero.mpr hd, reverse_positions _ _ _⟩

theorem progressions_card (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G]
    (hn : 2 ≤ n) (ho : n+2 ≤ (Nat.card G).minFac) :
    (progressions G n).card = Fintype.card G * (Fintype.card G - 1) / 2 := by
  have hmul : (progressions G n).card * 2 = (apParams G).card := by
    apply constant_fibers
    rintro ⟨a,d⟩ h
    have hd : d ≠ 0 := mem_apParams.mp h
    rw [ap_fiber hn ho a hd, card_pair]
    intro he
    have he' : d = -d := congrArg Prod.snd he
    have hzero : 2 • d = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact he'.symm
    have hle := Nat.le_of_dvd (by decide : 0 < 2)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero)
    have := ho.trans (order_lower hd)
    omega
  rw [apParams,card_product,card_erase_of_mem (mem_univ _),card_univ] at hmul
  omega

end Restricted.Count
