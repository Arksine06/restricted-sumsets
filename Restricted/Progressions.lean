module

public import Restricted.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Ring

@[expose] public section
/-!
Elementary parts of the strict inverse problem. The exact range of sums of
distinct indices is proved by two nested inductions, with no field assumptions.
-/

open Finset
namespace Restricted

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem complement_card (A : Finset G) (k : ℕ) (hk : k ≤ A.card) :
    (sums (A.card - k) A).card = (sums k A).card := by
  let f := fun t : G => (∑ x ∈ A, x) - t
  have he : sums (A.card - k) A = (sums k A).image f := by
    ext y
    constructor
    · intro hy
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hy
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hB
      refine mem_image.mpr ⟨∑ x ∈ A \ B, x, ?_, ?_⟩
      · apply mem_image.mpr
        exact ⟨A \ B, mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hs]; omega⟩, rfl⟩
      · simp only [f, sum_sdiff_eq_sub hs, sub_sub_cancel]
    · intro hy
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hw
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hB
      refine mem_image.mpr ⟨A \ B, mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_⟩
      · rw [card_sdiff_of_subset hs,hc]
      · exact sum_sdiff_eq_sub hs
  rw [he,card_image_of_injective _ (show Function.Injective f from fun _ _ e => sub_right_injective e)]

theorem pick_image {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β)
    (hi : Set.InjOn f A) (k : ℕ) :
    (A.image f).powersetCard k = (A.powersetCard k).image (fun B => B.image f) := by
  ext B
  constructor
  · intro h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    let C := A.filter (fun x => f x ∈ B)
    have hC : C ⊆ A := filter_subset _ _
    have he : C.image f = B := by
      ext x
      constructor
      · intro hx
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hz).2
      · intro hx
        obtain ⟨z,hz,rfl⟩ := mem_image.mp (hs hx)
        exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hx⟩,rfl⟩
    exact mem_image.mpr ⟨C,mem_powersetCard.mpr ⟨hC, by
      rw [← card_image_of_injOn (hi.mono (show (C : Set α) ⊆ A from hC)), he,hc]⟩,he⟩
  · intro h
    obtain ⟨C,hC,rfl⟩ := mem_image.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hC
    exact mem_powersetCard.mpr ⟨image_mono f hs, by rw [card_image_of_injOn (hi.mono hs),hc]⟩

theorem hom_sums {H : Type*} [AddCommGroup H] [DecidableEq H]
    (φ : G →+ H) (A : Finset G) (hi : Set.InjOn φ A) (k : ℕ) :
    sums k (A.image φ) = (sums k A).image φ := by
  unfold sums
  rw [pick_image A φ hi, image_image, image_image]
  refine image_congr ?_
  intro B hB
  change ∑ x ∈ B.image φ, x = φ (∑ x ∈ B, x)
  rw [map_sum, sum_image (hi.mono (mem_powersetCard.mp hB).1)]

def idx (k : ℕ) (I : Finset ℕ) : Finset ℕ :=
  (I.powersetCard k).image fun B => ∑ i ∈ B, i

def tri (k : ℕ) := ∑ i ∈ range k, i

theorem idx_step (n k : ℕ) (x : ℕ) :
    x ∈ idx (k+1) (range (n+1)) ↔
    x ∈ idx (k+1) (range n) ∨ ∃ y ∈ idx k (range n), n + y = x := by
  unfold idx
  rw [range_add_one, powersetCard_succ_insert (notMem_range_self), image_union, mem_union, image_image]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    have h' : n ∉ B := fun h => notMem_range_self ((mem_powersetCard.mp hB).1 h)
    exact ⟨∑ i ∈ B, i,mem_image.mpr ⟨B,hB,rfl⟩,(sum_insert (f := fun i : ℕ => i) h').symm⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hy
    have h' : n ∉ B := fun h => notMem_range_self ((mem_powersetCard.mp hB).1 h)
    exact mem_image.mpr ⟨B,hB,sum_insert h'⟩

theorem idx_bounds (k l x : ℕ) :
    x ∈ idx k (range (k+l)) ↔ tri k ≤ x ∧ x ≤ tri k + k*l := by
  induction k generalizing l x with
  | zero => simp [idx,tri]
  | succ k ih =>
    induction l generalizing x with
    | zero =>
      have h := powersetCard_self (range (k+1))
      rw [card_range] at h
      simp only [Nat.add_zero,idx,h,image_singleton,mem_singleton,Nat.mul_zero,tri]
      omega
    | succ l il =>
      have ht : tri (k+1) = tri k + k := sum_range_succ _ _
      have he : (k+1)*(l+1) = k*(l+1)+(l+1) := by ring
      have hf : (k+1)*l = k*l+l := by ring
      rw [show k.succ + l.succ = (k+1+l)+1 by omega,idx_step,il]
      simp_rw [show k+1+l = k+(l+1) by omega, ih]
      constructor
      · rintro (h | ⟨y,hy,rfl⟩) <;> simp only [Nat.mul_succ] at * <;> omega
      · intro h
        by_cases hx : x ≤ tri (k+1)+(k+1)*l
        · exact Or.inl ⟨h.1,hx⟩
        · right
          exact ⟨x-(k+(l+1)),by omega,by omega⟩


theorem affine_sums (I : Finset ℕ) (a d : G) (k : ℕ)
    (hi : Set.InjOn (fun i : ℕ => a + i • d) I) :
    sums k (I.image fun i => a + i • d) =
      (idx k I).image fun j => k • a + j • d := by
  unfold sums idx
  rw [pick_image _ _ hi, image_image, image_image]
  refine image_congr ?_
  intro B hB
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hB
  change (∑ x ∈ B.image (fun i => a + i • d), x) = k • a + (∑ i ∈ B, i) • d
  rw [sum_image (hi.mono hs), sum_add_distrib, sum_const, hc, sum_nsmul_assoc]

omit [DecidableEq G] in
theorem affine_inj (I : Finset ℕ) (a d : G) (h : ∀ i ∈ I, i < addOrderOf d) :
    Set.InjOn (fun i : ℕ => a + i • d) I := by
  intro i hi j hj he
  exact nsmul_injOn_Iio_addOrderOf (x := d) (h i hi) (h j hj) (add_left_cancel he)

/-- All numbers in the interval occur, including its two endpoints. -/
theorem ap_card (k l : ℕ) (a d : G) (hn : k+l ≤ addOrderOf d)
    (hw : k*l < addOrderOf d) :
    (sums k ((range (k+l)).image fun i => a + i • d)).card = k*l+1 := by
  have hj := affine_inj (range (k+l)) a d (fun _ hi => (mem_range.mp hi).trans_le hn)
  have hI : idx k (range (k+l)) = (range (k*l+1)).image fun i => tri k + i := by
    ext x
    rw [idx_bounds, mem_image]
    constructor
    · intro h
      exact ⟨x-tri k,mem_range.mpr (by omega),by omega⟩
    · rintro ⟨i,hi,rfl⟩
      have := mem_range.mp hi
      omega
  rw [affine_sums _ _ _ _ hj, hI, image_image]
  refine (card_image_of_injOn ?_).trans (card_range _)
  intro i hi j hj' eq
  change k • a + (tri k + i) • d = k • a + (tri k + j) • d at eq
  rw [add_smul,add_smul] at eq
  exact nsmul_injOn_Iio_addOrderOf (x := d) ((mem_range.mp hi).trans_le hw)
    ((mem_range.mp hj').trans_le hw) (add_left_cancel (add_left_cancel eq))

theorem residue_card (I : Finset ℕ) (a d : G) (k p : ℕ)
    (hd : addOrderOf d = p) (hb : ∀ i ∈ I, i < p) (hp : 0 < p) :
    (sums k (I.image fun i => a + i • d)).card =
      ((idx k I).image fun i => i % p).card := by
  have hi := affine_inj I a d (by rw [hd]; exact hb)
  rw [affine_sums _ _ _ _ hi]
  let R := (idx k I).image fun i => i % p
  have hinj : Set.InjOn (fun i : ℕ => k • a + i • d) R := by
    apply affine_inj
    intro i h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    rw [hd]
    exact Nat.mod_lt _ hp
  have eq : R.image (fun i => k • a + i • d) =
      (idx k I).image (fun i => k • a + i • d) := by
    unfold R
    rw [image_image]
    apply image_congr
    intro x _
    change k • a + (x % p) • d = k • a + x • d
    congr 1
    rw [nsmul_eq_nsmul_iff_modEq,hd]
    exact Nat.mod_mod _ _
  rw [← eq, card_image_of_injOn hinj]

theorem example11 (a d : G) (hd : addOrderOf d = 11) :
    (sums 3 (({0,1,2,4,5,7} : Finset ℕ).image fun i => a + i • d)).card = 10 := by
  rw [residue_card _ _ _ _ 11 hd (by decide) (by decide)]
  decide +kernel

theorem example17 (a d : G) (hd : addOrderOf d = 17) :
    (sums 3 (({0,1,2,4,10,12,13,14} : Finset ℕ).image fun i => a + i • d)).card = 16 := by
  rw [residue_card _ _ _ _ 17 hd (by decide) (by decide)]
  decide +kernel

end Restricted
