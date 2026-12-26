module

public import Restricted.LiftsQuotient
public import Restricted.Orbits
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Assemble the strict inverse theorem from the prime-field and projection
statements. Both inputs are proved separately, in FieldComplete and Quotient.
Their combination is stated without extra hypotheses in Classification. -/

namespace Restricted
open Finset
universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

def AP (X : Finset G) (n : ℕ) : Prop :=
  ∃ a d : G, d ≠ 0 ∧ X = positions (range n) a d

def shapes (p k l : ℕ) (X : Finset G) : Prop :=
  AP X (k+l) ∨
    (p = 11 ∧ k = 3 ∧ l = 3 ∧
      ∃ a d : G, addOrderOf d = 11 ∧ X = positions Orbits.example11 a d) ∨
    (p = 17 ∧ k = 3 ∧ l = 5 ∧
      ∃ a d : G, addOrderOf d = 17 ∧ X = positions Orbits.example17 a d)

theorem sufficient [Finite G] (X : Finset G) {k l : ℕ} (hk : 3 ≤ k) (hl : k ≤ l)
    (ht : k*l+1 < (Nat.card G).minFac)
    (h : shapes (Nat.card G).minFac k l X) :
    (sums k X).card = k*l+1 := by
  rcases h with ⟨a,d,hne,rfl⟩ | ⟨_,rfl,rfl,a,d,hd,rfl⟩ | ⟨_,rfl,rfl,a,d,hd,rfl⟩
  · have ho : 2 ≤ addOrderOf d := by
      have hn : addOrderOf d ≠ 1 := by
        intro hz
        have hdz := addOrderOf_nsmul_eq_zero d
        rw [hz,one_smul] at hdz
        exact hne hdz
      have := addOrderOf_pos d
      omega
    have hh := Nat.minFac_le_of_dvd ho (addOrderOf_dvd_natCard d)
    have hw : k*l < addOrderOf d := by omega
    have hn : k + l ≤ k*l := by
      have hb := Nat.mul_le_mul_right l hk
      omega
    exact ap_card k l a d (hn.trans hw.le) hw
  · exact example11 a d hd
  · exact example17 a d hd

theorem lift_from_11 {X : Finset G} {φ : G →+ ZMod 11}
    (hφ : Set.InjOn φ (sums 3 X)) (hc : X.card = 6) (he : (sums 3 X).card = 10) :
    AP X 6 ∨ ∃ a d : G, addOrderOf d = 11 ∧ X = positions Orbits.example11 a d := by
  have hi := reflect_points hφ (by decide) (by omega)
  have he' : (sums 3 (X.image φ)).card = 10 := by
    rw [hom_sums _ _ hi,card_image_of_injOn hφ,he]
  rcases (Orbits.classify11 _ ((card_image_of_injOn hi).trans hc)).mp he'
    with ⟨a,d,_,ha⟩ | ⟨a,d,_,ha⟩
  · obtain ⟨b,e,h,hn,_⟩ := lift_progression hφ (by decide) (by omega)
      (by decide : 5 ≤ 6) hc (a := a) (d := d) ha
    exact Or.inl ⟨b,e,hn,h⟩
  · obtain ⟨b,e,h,hn,_⟩ := lift11 hφ (by decide) (by omega) hc
      (a := a) (d := d) (by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]) ha
    exact Or.inr ⟨b,e,hn,h⟩

theorem lift_from_17 {X : Finset G} {φ : G →+ ZMod 17}
    (hφ : Set.InjOn φ (sums 3 X)) (hc : X.card = 8) (he : (sums 3 X).card = 16) :
    AP X 8 ∨ ∃ a d : G, addOrderOf d = 17 ∧ X = positions Orbits.example17 a d := by
  have hi := reflect_points hφ (by decide) (by omega)
  have he' : (sums 3 (X.image φ)).card = 16 := by
    rw [hom_sums _ _ hi,card_image_of_injOn hφ,he]
  rcases (Orbits.classify17 _ ((card_image_of_injOn hi).trans hc)).mp he'
    with ⟨a,d,_,ha⟩ | ⟨a,d,_,ha⟩
  · obtain ⟨b,e,h,hn,_⟩ := lift_progression hφ (by decide) (by omega)
      (by decide : 5 ≤ 8) hc (a := a) (d := d) ha
    exact Or.inl ⟨b,e,hn,h⟩
  · obtain ⟨b,e,h,hn,_⟩ := lift17 hφ (by decide) (by omega) hc
      (a := a) (d := d) (by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]) ha
    exact Or.inr ⟨b,e,hn,h⟩

/-- Prime-field assertion, excluding the two small triples. -/
def PrimeRegular : Prop :=
  ∀ (q k l : ℕ), q.Prime → 3 ≤ k → k ≤ l → k*l+1 < q →
    ¬(q = 11 ∧ k = 3 ∧ l = 3) → ¬(q = 17 ∧ k = 3 ∧ l = 5) →
    ∀ X : Finset (ZMod q), X.card = k+l → (sums k X).card = k*l+1 → AP X (k+l)

/-- Assertion about equality and projection to a prime quotient. -/
def SumProjection : Prop :=
  ∀ (H : Type u) [AddCommGroup H] [DecidableEq H] [Finite H]
    (B : Finset H) (k l q : ℕ), 3 ≤ k → k ≤ l → B.card = k+l →
    k*l+1 < (Nat.card H).minFac → (sums k B).card = k*l+1 →
    q.Prime → q ∣ Nat.card H → ∀ φ : H →+ ZMod q,
      Function.Surjective φ → 1 < (B.image φ).card → Set.InjOn φ (sums k B)

theorem from_projection (reg : PrimeRegular)
    {p k l q : ℕ} (hq : q.Prime) (hkp : k*l+1 < p) (hpq : p ≤ q)
    (hk : 3 ≤ k) (hl : k ≤ l) {X : Finset G} (hc : X.card = k+l)
    (he : (sums k X).card = k*l+1) {φ : G →+ ZMod q}
    (hi : Set.InjOn φ (sums k X)) : shapes p k l X := by
  by_cases e11 : q = 11 ∧ k = 3 ∧ l = 3
  · obtain ⟨rfl,rfl,rfl⟩ := e11
    rcases lift_from_11 hi hc he with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨by omega,rfl,rfl,h⟩)
  by_cases e17 : q = 17 ∧ k = 3 ∧ l = 5
  · obtain ⟨rfl,rfl,rfl⟩ := e17
    rcases lift_from_17 hi hc he with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨by omega,rfl,rfl,h⟩)
  have hx := reflect_points hi (by omega) (by omega)
  have hs : (sums k (X.image φ)).card = k*l+1 := by
    rw [hom_sums _ _ hx,card_image_of_injOn hi,he]
  obtain ⟨a,d,_,ha⟩ := reg q k l hq hk hl (hkp.trans_le hpq) e11 e17 _
    ((card_image_of_injOn hx).trans hc) hs
  obtain ⟨b,e,h,hn,_⟩ := lift_progression hi (by omega) (by omega)
    (by omega : 5 ≤ k+l) hc ha
  exact Or.inl ⟨b,e,hn,h⟩


private theorem transport (K : AddSubgroup G) (B : Finset K) (a : G)
    {p k l : ℕ} (h : shapes p k l B) :
    shapes p k l (B.image (fun b : K => a+(b : G))) := by
  rcases h with ⟨b,d,hd,h⟩ | ⟨hp,hk,hl,b,d,hd,h⟩ | ⟨hp,hk,hl,b,d,hd,h⟩
  · exact Or.inl ⟨a + (b : G),(d : G), fun e => hd (Subtype.ext e),
      by rw [h, positions_subtype]⟩
  · exact Or.inr (Or.inl ⟨hp,hk,hl,a + (b : G),(d : G),
      by rw [AddSubgroup.addOrderOf_coe,hd],by rw [h, positions_subtype]⟩)
  · exact Or.inr (Or.inr ⟨hp,hk,hl,a + (b : G),(d : G),
      by rw [AddSubgroup.addOrderOf_coe,hd],by rw [h, positions_subtype]⟩)

/-- Explicit reduction of the forward direction to the regular prime-field
    case and the prime-quotient injectivity proposition. -/
theorem necessary_of_inputs [Finite G] (reg : PrimeRegular) (proj : SumProjection.{u})
    {X : Finset G} {k l : ℕ} (hk : 3 ≤ k) (hl : k ≤ l) (hc : X.card = k+l)
    (ht : k*l+1 < (Nat.card G).minFac) (he : (sums k X).card = k*l+1) :
    shapes (Nat.card G).minFac k l X := by
  obtain ⟨K,a,B,htK,hdiv,h0,hgen,hB,hS,hX⟩ := reduce_to_span X k (by omega)
  let _ : Nontrivial K := htK
  have hK : 1 < Nat.card K := Finite.one_lt_card
  have hmin := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : Nat.card K ≠ 1)).two_le
    (dvd_trans (Nat.minFac_dvd (Nat.card K)) hdiv)
  obtain ⟨q,hq,hqK,φ,hsur⟩ := prime_quotient K
  let _ : Fact q.Prime := ⟨hq⟩
  have hqG := Nat.minFac_le_of_dvd hq.two_le (dvd_trans hqK hdiv)
  have hBC := hB.trans hc
  have hSC := hS.trans he
  have hin := proj K B k l q hk hl hBC (ht.trans_le hmin) hSC hq hqK φ hsur
    (projection_nonconstant hsur h0 hgen)
  rw [hX]
  exact transport K B a (from_projection reg hq ht hqG hk hl hBC hSC hin)

/-- Combine the two directions, using complementary subset sizes. -/
theorem strict_of_inputs [Finite G] (reg : PrimeRegular) (proj : SumProjection.{u})
    (X : Finset G) (h : ℕ) (hh : 3 ≤ h) (hm : h+3 ≤ X.card)
    (ht : h*(X.card-h)+1 < (Nat.card G).minFac) :
    (sums h X).card = h*(X.card-h)+1 ↔
    shapes (Nat.card G).minFac (min h (X.card-h)) (max h (X.card-h)) X := by
  by_cases e : h ≤ X.card-h
  · rw [min_eq_left e,max_eq_right e]
    exact ⟨necessary_of_inputs reg proj hh e (by omega) ht,sufficient X hh e ht⟩
  · have e' : X.card-h ≤ h := by omega
    rw [min_eq_right e',max_eq_left e', ← complement_card X h (by omega), Nat.mul_comm h]
    rw [Nat.mul_comm h] at ht
    have hk : 3 ≤ X.card-h := by omega
    exact ⟨necessary_of_inputs reg proj hk e' (by omega) ht,sufficient X hk e' ht⟩

end Restricted
