module

public import Restricted.Fibers

@[expose] public section
/-!
# A common reduction for the lower bound and rigidity

The induction parameter is the cardinality of the set. Each nonconstant
projection has smaller point fibers. Thus only the exterior power degree
bound, with repetition allowed in the projected list, enters from outside
the combinatorial argument.
-/

open Finset Polynomial
namespace Restricted.Projection
universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G]
  {p n k l q : ℕ} {B : Finset G}

theorem tiny_bound (B : Finset G) (hk : k < 2) (hc : B.card = k+l) :
    k*l+1 ≤ (sums k B).card := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · simp [sums]
  · rw [one_mul, Nat.add_comm l 1, ← hc]
    apply card_le_card
    intro x hx
    exact mem_image.mpr ⟨{x}, mem_powersetCard.mpr
      ⟨singleton_subset_iff.mpr hx, card_singleton x⟩, sum_singleton _ _⟩

/-- The inductive hypothesis supplies a divisor of the true projected
fiber polynomial. The degree comparison then bounds the number of sums. -/
theorem degree_step [Finite G] [Fact q.Prime] (hdeg : DegreeData)
    (hk : 2 ≤ k) (hl : k ≤ l) (hc : B.card = k+l)
    (hp : k*l+1 < p) (hmin : p ≤ (Nat.card G).minFac) (hpq : p ≤ q)
    {φ : G →+ ZMod q} (hnc : 1 < (B.image φ).card)
    (ih : ∀ (A : Finset G) (t : ℕ), A.card < B.card → t ≤ A.card →
      t * (A.card - t) + 1 < p → t * (A.card - t) + 1 ≤ (sums t A).card) :
    k*l+1 ≤ (sums k B).card := by
  by_contra! hsmall
  obtain ⟨x,hx⟩ := enumerate_caps φ hc
  have hdiv : exponentPolynomial x k ∣ fiberPolynomial φ (sums k B) :=
    fiber_dvd (hsmall.trans hp) (count_multiplicity hp hmin hc hnc ih hx)
  have hn : fiberPolynomial φ (sums k B) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero (φ i)
  exact (not_le.mpr hsmall) ((hdeg q k l hk hl (hp.trans_le hpq) x).trans
    ((natDegree_le_of_dvd hdiv hn).trans (degree_fiberPolynomial _ _)))

/-- The restricted sumset lower bound in the range needed for rigidity. -/
theorem lower_of_degree (hdeg : DegreeData) (p n : ℕ) :
    ∀ (H : Type u) [AddCommGroup H] [DecidableEq H] [Finite H]
      (A : Finset H) (t : ℕ), A.card = n → t ≤ A.card →
      p ≤ (Nat.card H).minFac → t*(A.card-t)+1 < p →
      t*(A.card-t)+1 ≤ (sums t A).card := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ _ A t hc ht hmin hp
    have go (k l : ℕ) (hA : A.card = k+l) (hl : k ≤ l) (hpk : k*l+1 < p) :
        k*l+1 ≤ (sums k A).card := by
      by_cases hk : k < 2
      · exact tiny_bound A hk hA
      obtain ⟨K,a,C,hnt,hdiv,h0,hgen,hC,hS,_⟩ := reduce_to_span A k (by omega)
      let : Nontrivial K := hnt
      have hK : 1 < Nat.card K := Finite.one_lt_card
      have hpK := hmin.trans (Nat.minFac_le_of_dvd
        (Nat.minFac_prime (by omega : Nat.card K ≠ 1)).two_le
        (dvd_trans (Nat.minFac_dvd (Nat.card K)) hdiv))
      obtain ⟨r,hr,hrK,φ,hsur⟩ := prime_quotient K
      let : Fact r.Prime := ⟨hr⟩
      have hpr := hpK.trans (Nat.minFac_le_of_dvd hr.two_le hrK)
      rw [← hS]
      apply degree_step hdeg (by omega) hl (hC.trans hA) hpk hpK hpr
        (projection_nonconstant hsur h0 hgen)
      intro D j hD hj hsmall
      exact ih D.card (by omega) K D j rfl hj hpK hsmall
    by_cases hle : t ≤ A.card-t
    · exact go t (A.card-t) (by omega) hle hp
    · rw [← complement_card A t ht, Nat.mul_comm t]
      rw [Nat.mul_comm t] at hp
      exact go (A.card-t) t (by omega) (by omega) hp

theorem sumProjection_of_power (hdeg : DegreeData) (hpow : PowerData) :
    SumProjection.{u} := by
  intro H _ _ _ A k l q hk hl hc hp he hq hd φ _ hnc
  let : Fact q.Prime := ⟨hq⟩
  have hpq := Nat.minFac_le_of_dvd hq.two_le hd
  obtain ⟨x,hx⟩ := enumerate_caps φ hc
  have hdiv : exponentPolynomial x k ∣ fiberPolynomial φ (sums k A) := by
    apply fiber_dvd (he.trans_lt hp)
    apply count_multiplicity hp le_rfl hc hnc _ hx
    intro C t _ ht hlt
    exact lower_of_degree hdeg _ _ H C t rfl ht le_rfl hlt
  obtain ⟨E,instR,instA,Z,hZ,ha⟩ := hpow q k l hk hl (hp.trans_le hpq) x
  rw [← he] at hZ
  exact (injectivity (by omega) (by omega) hnc hZ
    (aeval_eq_zero_of_dvd_aeval_eq_zero hdiv ha)).1

end Restricted.Projection
