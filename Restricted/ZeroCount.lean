module

public import Restricted.ZeroReflection

@[expose] public section
/-!
# Counting centered progressions

The variance of a progression of length n determines the square of its
step whenever n, n−1, n+1 are nonzero in the field. Thus the map from
nonzero scalar parameters to centered sets has fibers of size two.
-/

namespace Restricted.Zero
open Orbits Finset

variable {p k l n : ℕ} [Fact p.Prime]

def variance (n : ℕ) (X : Finset (ZMod p)) : ZMod p :=
  12 * (n * (∑ x ∈ X, x^2) - (∑ x ∈ X, x)^2)

theorem two_ne_zero (hn : 2 ≤ n) (hp : n+1 < p) : (2 : ZMod p) ≠ 0 := by
  simpa using (Recovery.good_of_char hp : Recovery.Good (ZMod p) n) 2 (by decide) (by omega)

theorem variance_centered (hn : 2 ≤ n) (hp : n+1 < p) {a : ZMod p} (ha : a ≠ 0) :
    variance n (dilate a (centered p n)) = (n : ZMod p)^2 * (n^2-1 : ZMod p) * (2*a)^2 := by
  have hstep := mul_ne_zero (two_ne_zero hn hp) ha
  have hi := affine_inj (range n) (-((n-1) • a)) (2*a)
    (fun i hi => by rw [order_eq hstep]; have := mem_range.mp hi; omega)
  rw [variance, centered_eq, positions, sum_image hi, sum_image hi]
  simp only [nsmul_eq_mul]
  exact Recovery.variance_ap _ _ _

theorem centered_opposite (a : ZMod p) (n : ℕ) :
    dilate (-a) (centered p n) = dilate a (centered p n) := by
  have he := reflected_neg_image (centered_reflects a n)
  simpa only [dilate, image_image, Function.comp_def, neg_mul] using he

theorem same_centered (hn : 2 ≤ n) (hp : n+1 < p)
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    dilate a (centered p n) = dilate b (centered p n) ↔ a = b ∨ a = -b := by
  constructor
  · intro he
    have hg : Recovery.Good (ZMod p) n := Recovery.good_of_char hp
    have h1 := hg n (by omega) (by omega)
    have hplus : (n : ZMod p)+1 ≠ 0 := by
      rw [← Nat.cast_succ]; exact hg _ (by omega) (by omega)
    have hminus : (n : ZMod p)-1 ≠ 0 := by
      rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_sub (by omega : 1 ≤ n)]
      exact hg _ (by omega) (by omega)
    have hfactor : (n : ZMod p)^2 * (n^2-1 : ZMod p) ≠ 0 := by
      rw [show (n^2-1 : ZMod p) = ((n : ZMod p)+1)*(n-1 : ZMod p) by ring]
      exact mul_ne_zero (pow_ne_zero _ h1) (mul_ne_zero hplus hminus)
    have hv := congrArg (variance n) he
    rw [variance_centered hn hp ha, variance_centered hn hp hb, mul_pow (2 : ZMod p),
      mul_pow (2 : ZMod p)] at hv
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀
      (pow_ne_zero 2 (two_ne_zero hn hp)) (mul_left_cancel₀ hfactor hv))
  · rintro (rfl | rfl)
    · rfl
    · exact centered_opposite _ _

theorem count_centered (hn : 2 ≤ n) (hp : n+1 < p) :
    (dilates (centered p n)).card = (p-1)/2 := by
  let D := univ.erase (0 : ZMod p)
  let f := fun a => dilate a (centered p n)
  have hf : ∀ X ∈ D.image f, (D.filter fun a => f a = X).card = 2 := by
    intro X hX
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hX
    have hb0 := (mem_erase.mp hb).1
    have he : (D.filter fun a => f a = f b) = {b,-b} := by
      ext a
      rw [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨ha,e⟩
        exact (same_centered hn hp (mem_erase.mp ha).1 hb0).mp e
      · rintro (rfl|rfl)
        · exact ⟨hb,rfl⟩
        · exact ⟨mem_erase.mpr ⟨neg_ne_zero.mpr hb0,mem_univ _⟩, centered_opposite b n⟩
    rw [he,card_pair (fun h => hb0 (alter_eq_zero (two_ne_zero hn hp) h))]
  have ht := sum_card_fiberwise_eq_card_filter D (D.image f) f
  have hall : (D.filter fun a => f a ∈ D.image f) = D :=
    filter_true_of_mem (fun a ha => mem_image_of_mem f ha)
  rw [hall, sum_const_nat hf, show D.card = p-1 by
    unfold D; rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]] at ht
  change (D.image f).card = (p-1)/2
  omega

end Restricted.Zero
