module

public import Restricted.PairEntry
public import Restricted.PairProjection
public import Restricted.Classification

@[expose] public section
/-!
The two-summand inverse theorem for at least five points (Károlyi).
These parameters can use the same recovery and descent as the main theorem.
-/
namespace Restricted
open Finset Recovery Wedge
universe u

theorem pair_prime {q l : ℕ} [Fact q.Prime] (hl : 3 ≤ l) (hq : 2*l+1 < q)
    (X : Finset (ZMod q)) (hc : X.card = 2+l) (he : (sums 2 X).card = 2*l+1) :
    AP X (2+l) := by
  obtain ⟨x,hx,eq⟩ := enumerate_field X hc
  rw [← eq] at he ⊢
  let K := AlgebraicClosure (ZMod q)
  let ι := algebraMap (ZMod q) K
  let n := 2+l
  let c := coefs (fun i => ι (x i)) n
  let v := botV K n 2
  have hg : Good K (2*l) := good_of_char hq
  have hne : x 0 ≠ x 1 := fun e => Nat.zero_ne_one
    (hx (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) e)
  have hd : 2*(2+l-2) = 2*l := by omega
  refine progression_of_card ι x hne 2 hd.symm (by omega) (by omega)
    hg (bot_high K n 2) (bot_low K n 2) (stringData K 2 l)
    (bot_ne_zero K n (Nat.le_add_right _ _)) (J_nilpotent K 2 l)
    (graded K n 2 c) (Spectrum.spectral ι x hx (monomial K n (fun i => ι (x i))) 2 v)
    ?_ ?_ (by rw [hd]; exact he)
  · intro a d
    let y := fun i : ℕ => a+i*d
    obtain ⟨b,hb⟩ := Spectrum.model a d (by omega : 2+l ≤ 2*l) hg (monomial K (2+l) y) v
    exact ⟨_,b,Wedge.graded K n 2 (coefs y n),hb⟩
  · intro i hi hin
    right
    have h := PairEntry.minor_test K (Fact.out : Nat.Prime q) (by omega : 5 ≤ 2+l)
      (by omega) hi hin
    rw [hd, show 2*l-(i-1) = 2*l+1-i by omega] at h
    exact h

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Finite G]

/-- Sufficiency for all progressions occurring in the pair problem. -/
theorem pair_sufficient {l : ℕ} (hl : 2 ≤ l) (ht : 2*l+1 < (Nat.card G).minFac)
    {X : Finset G} (ha : AP X (2+l)) : (sums 2 X).card = 2*l+1 := by
  obtain ⟨a,d,hne,rfl⟩ := ha
  have ho : 2 ≤ addOrderOf d := by
    have hn : addOrderOf d ≠ 1 := by
      intro he
      have hz := addOrderOf_nsmul_eq_zero d
      rw [he,one_smul] at hz
      exact hne hz
    have := addOrderOf_pos d
    omega
  have := Nat.minFac_le_of_dvd ho (addOrderOf_dvd_natCard d)
  exact ap_card 2 l a d (by omega) (by omega)

/-- Two summands, above the four-point case. -/
theorem pair_classification {l : ℕ} (hl : 3 ≤ l) (ht : 2*l+1 < (Nat.card G).minFac)
    (X : Finset G) (hc : X.card = 2+l) :
    (sums 2 X).card = 2*l+1 ↔ AP X (2+l) := by
  refine ⟨fun he => ?_,pair_sufficient (by omega) ht⟩
  obtain ⟨K,a,B,htK,hdiv,h0,hgen,hB,hS,hX⟩ := reduce_to_span X 2 (by omega)
  let _ : Nontrivial K := htK
  have hK : 1 < Nat.card K := Finite.one_lt_card
  have hmin := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : Nat.card K ≠ 1)).two_le
    (dvd_trans (Nat.minFac_dvd (Nat.card K)) hdiv)
  obtain ⟨q,hq,hqK,φ,hsur⟩ := prime_quotient K
  let _ : Fact q.Prime := ⟨hq⟩
  have hqG := Nat.minFac_le_of_dvd hq.two_le (dvd_trans hqK hdiv)
  have hBC := hB.trans hc
  have hSC := hS.trans he
  have hi := pair_projection K B l q hl hBC (ht.trans_le hmin) hSC hq hqK φ hsur
    (projection_nonconstant hsur h0 hgen)
  have hx := reflect_points hi (by decide) (by omega)
  have hs : (sums 2 (B.image φ)).card = 2*l+1 := by
    rw [hom_sums _ _ hx,card_image_of_injOn hi,hSC]
  obtain ⟨r,t,_,heq⟩ := pair_prime hl (ht.trans_le hqG) _
    ((card_image_of_injOn hx).trans hBC) hs
  obtain ⟨b,d,hbd,hd,_⟩ := lift_progression hi (by decide) (by omega) (by omega : 5 ≤ 2+l)
    hBC heq
  exact ⟨a + (b : G),(d : G), fun e => hd (Subtype.ext e), by
    rw [hX,hbd,positions_subtype]⟩

end Restricted
