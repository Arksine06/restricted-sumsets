module

public import Restricted.PairProjectionRows
public import Restricted.Frobenius
public import Restricted.ProjectionDegree

@[expose] public section
/-!
# Prime quotient rigidity for two distinct summands

For at least five points the same three operator tests work in the
second exterior power. This leaves the four-point case to elementary
pair cancellation.
-/

open Module Finset
namespace Restricted
open Wedge Projection

namespace Projection.Pairs
open Tests

theorem entries {q l : ℕ} [Fact q.Prime] (hl : 3 ≤ l)
    (hp : 2*l+1 < q) (c : ℕ → ZMod q) :
    Entries (ZMod q) (rho 2 (companion (ZMod q) (2+l) c)) (2*l+1) q := by
  have hn : 5 ≤ 2+l := by omega
  have hK : Recovery.Good (ZMod q) (2*l) := Recovery.good_of_char hp
  have h2 : (2 : ZMod q) ≠ 0 := by simpa using hK 2 (by decide) (by omega)
  have h3 : (3 : ZMod q) ≠ 0 := by simpa using hK 3 (by decide) (by omega)
  have hs := stringData (ZMod q) 2 l
  intro r hr
  by_cases hlo : r < 2
  · refine ⟨probe (ZMod q) (2+l) (pair 0 1) (botV (ZMod q) (2+l) 2) r, ?_, ?_, ?_⟩
    · intro j hj
      apply probe_earlier
      rw [pair_degree]
      omega
    · rw [probe_top _ _ _ _ _ (by rw [pair_degree]; omega)]
      have hbase : coord (ZMod q) (2+l) (pair 0 1)
          ((rho 2 (J (ZMod q) (2+l))^0) (botV (ZMod q) (2+l) 2)) ≠ 0 := by
        rw [pow_zero, one_apply_eq_self, bot_pair,
          coord_diag _ _ (f := pair 0 1) (by decide) (pair_bound (by omega) (by omega))]
        exact one_ne_zero
      simpa only [Nat.zero_add] using lower_power_ne hs hK hbase (m := r) (by omega)
    · omega
  by_cases hhi : r < 4
  · refine ⟨probe (ZMod q) (2+l) (pair 1 (r+1))
      (rho 2 (J (ZMod q) (2+l)) (botV (ZMod q) (2+l) 2)) 0, ?_, ?_, ?_⟩
    · intro j hj
      rw [probe_step _ _ _ (by omega)]
      apply probe_earlier
      rw [pair_degree]
      omega
    · rw [probe_step _ _ _ (by omega),
        probe_top _ _ _ _ _ (by rw [pair_degree]; omega),pow_zero,one_apply_eq_self]
      rcases (show r = 2 ∨ r = 3 by omega) with rfl|rfl
      · rw [triple _ _ hn]
        exact h2
      · rw [(fourth _ _ hn).1]
        exact h3
    · intro h
      rw [probe_apply, pow_zero, one_apply_eq_self, rho_frob, hook_zero _ _ _ h]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ r by omega)
    refine ⟨probe (ZMod q) (2+l) (pair 2 3) (botV (ZMod q) (2+l) 2) m, ?_, ?_, ?_⟩
    · intro j hj
      apply probe_earlier
      rw [pair_degree]
      omega
    · rw [probe_top _ _ _ _ _ (by rw [pair_degree]; omega)]
      apply lower_power_ne hs hK _ (by omega)
      rw [(fourth _ _ hn).2]
      exact h2
    · intro _
      rw [probe_apply, rho_frob, lower_zero _ _ hn]

end Projection.Pairs

universe u

def PairProjection : Prop :=
  ∀ (H : Type u) [AddCommGroup H] [DecidableEq H] [Finite H]
    (B : Finset H) (l q : ℕ), 3 ≤ l → B.card = 2+l →
    2*l+1 < (Nat.card H).minFac → (sums 2 B).card = 2*l+1 →
    q.Prime → q ∣ Nat.card H → ∀ φ : H →+ ZMod q,
      Function.Surjective φ → 1 < (B.image φ).card → Set.InjOn φ (sums 2 B)

theorem pair_projection : PairProjection.{u} := by
  intro H _ _ _ B l q hl hc hp he hq hd φ _ hnc
  let : Fact q.Prime := ⟨hq⟩
  have hpq := Nat.minFac_le_of_dvd hq.two_le hd
  obtain ⟨x,hx⟩ := enumerate_caps φ hc
  have hdiv : exponentPolynomial x 2 ∣ fiberPolynomial φ (sums 2 B) := by
    apply fiber_dvd (he.trans_lt hp)
    apply count_multiplicity hp le_rfl hc hnc _ hx
    intro C t _ ht hlt
    exact lower_of_degree degreeData _ _ H C t rfl ht le_rfl hlt
  have hZ := Pairs.entries hl (hp.trans_le hpq)
    (Recovery.coefs (extend (ZMod q) x) (2+l))
  rw [← he] at hZ
  have ha := exponent_annihilates 2 (prescribed _ x)
  exact (injectivity (by omega) (by omega) hnc hZ
    (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdiv ha)).1

end Restricted
