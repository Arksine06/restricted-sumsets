module

public import Restricted.ZeroTables
public import Restricted.Strict
public import Restricted.RecoveryRoots

@[expose] public section
/-!
# The missing sum of an arithmetic progression

For an arithmetic progression with endpoint sum c the restricted sumset
is invariant under reflection about k·c/2. If the sumset has just one
missing point, it is the fixed point of this reflection.
-/

namespace Restricted.Zero
open Finset Orbits

section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def Reflects (c : G) (X : Finset G) := ∀ x ∈ X, c - x ∈ X

theorem Reflects.sums {c : G} {X : Finset G} (h : Reflects c X) (k : ℕ) :
    Reflects (k • c) (Restricted.sums k X) := by
  intro z hz
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hz
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hB
  have hi : Function.Injective (fun x : G => c-x) := fun _ _ e => sub_right_injective e
  refine mem_image.mpr ⟨B.image (fun x => c-x), mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact h x (hs hx)
  · rw [card_image_of_injective _ hi, hc]
  · rw [sum_image hi.injOn, sum_sub_distrib, sum_const, hc]

theorem reflected_ap (n : ℕ) (a d : G) :
    Reflects (a + a + (n-1) • d) (positions (range n) a d) := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have hit := mem_range.mp hi
  refine mem_image.mpr ⟨n-1-i, mem_range.mpr (by omega), ?_⟩
  rw [eq_sub_iff_add_eq, add_add_add_comm, ← add_smul, Nat.sub_add_cancel (by omega)]

end

variable {p k l n : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem boundary (hk : 3 ≤ k) (hl : k ≤ l) (hp : k*l+2 = p) :
    k+l+1 < p := by
  have := Nat.mul_le_mul_right l hk
  omega

theorem order_eq {a : ZMod p} (ha : a ≠ 0) : addOrderOf a = p :=
  addOrderOf_eq_prime (by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]) ha

theorem alter_eq_zero (h2 : (2 : ZMod p) ≠ 0) {x : ZMod p} (h : x = -x) : x = 0 := by
  apply (mul_eq_zero.mp (show 2*x = 0 by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact h.symm)).resolve_left
  exact h2

theorem reflected_neg_image {X : Finset (ZMod p)} (h : Reflects 0 X) :
    X.image Neg.neg = X := by
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using h y hy
  · intro hx
    exact ⟨-x,by simpa using h x hx, neg_neg x⟩

theorem reflected_zero_total (h2 : (2 : ZMod p) ≠ 0) {X : Finset (ZMod p)}
    (h : Reflects 0 X) : ∑ x ∈ X, x = 0 := by
  have he := reflected_neg_image h
  apply alter_eq_zero h2
  calc
    (∑ x ∈ X, x) = ∑ x ∈ X.image Neg.neg, x := by rw [he]
    _ = -(∑ x ∈ X, x) := by rw [sum_image neg_injective.injOn, sum_neg_distrib]

theorem only_hole {X : Finset (ZMod p)} (hc : X.card = p-1)
    {u v : ZMod p} (hu : u ∉ X) (hv : v ∉ X) : u = v := by
  have he : X = univ.erase u := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨fun e => hu (e ▸ hx),mem_univ _⟩
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card,hc]
  by_contra h
  exact hv (he.symm ▸ mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩)

theorem reflected_hole (h2 : (2 : ZMod p) ≠ 0) {X : Finset (ZMod p)}
    {c : ZMod p} (h : Reflects c X) (hc : X.card = p-1) :
    0 ∉ X ↔ c = 0 := by
  have fixed {t : ZMod p} (ht : t ∉ X) : t = c-t :=
    only_hole hc ht (fun h' => ht (by simpa using h _ h'))
  constructor
  · intro hz
    simpa using (fixed hz).symm
  · rintro rfl
    obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card
      (show X.card < (univ : Finset (ZMod p)).card by
        rw [card_univ,ZMod.card,hc]
        have hp := (Fact.out : p.Prime).pos
        omega)
    have h0 := fixed ht
    rw [zero_sub] at h0
    rwa [← alter_eq_zero h2 h0]

theorem centered_eq (u : ZMod p) (n : ℕ) :
    dilate u (centered p n) = positions (range n) (-((n-1) • u)) (2*u) := by
  unfold centered dilate positions
  rw [image_image]
  apply image_congr
  intro i _
  simp only [Function.comp_apply, nsmul_eq_mul]
  ring

theorem center_sum (u : ZMod p) (n : ℕ) :
    -((n-1) • u) + -((n-1) • u) + (n-1) • (2*u) = 0 := by
  simp only [nsmul_eq_mul]
  ring

theorem centered_reflects (u : ZMod p) (n : ℕ) :
    Reflects 0 (dilate u (centered p n)) := by
  rw [centered_eq, ← center_sum u n]
  exact reflected_ap _ _ _

theorem centered_converse (h2 : (2 : ZMod p) ≠ 0) {a d : ZMod p}
    (hd : d ≠ 0) (h : a+a+(n-1) • d = 0) :
    positions (range n) a d ∈ dilates (centered p n) := by
  let u := d/2
  have hu : 2*u = d := mul_div_cancel₀ d h2
  have ha : a = -((n-1) • u) := by
    have hs := center_sum u n
    rw [hu] at hs
    apply mul_left_cancel₀ h2
    rw [two_mul,two_mul]
    exact add_right_cancel (h.trans hs.symm)
  rw [mem_dilates]
  exact ⟨u,div_ne_zero hd h2, by rw [centered_eq,ha,hu]⟩

theorem ap_zero_iff (hk : 3 ≤ k) (hl : k ≤ l) (hp : k*l+2 = p)
    {d : ZMod p} (a : ZMod p) (hd : d ≠ 0) :
    0 ∉ sums k (positions (range (k+l)) a d) ↔ a+a+(k+l-1) • d = 0 := by
  have hn := boundary hk hl hp
  have hg : Recovery.Good (ZMod p) (k*l) := Recovery.good_of_char (by omega : k*l+1 < p)
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using hg 2 (by decide) (by omega)
  have he := ap_card k l a d (by rw [order_eq hd]; omega) (by rw [order_eq hd]; omega)
  rw [show k*l+1 = p-1 by omega] at he
  rw [reflected_hole h2 ((reflected_ap (k+l) a d).sums k) he,nsmul_eq_mul,mul_eq_zero]
  exact or_iff_right (hg k (by omega) (by omega))

end Restricted.Zero
