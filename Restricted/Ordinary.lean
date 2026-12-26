module

public import Mathlib.Combinatorics.Additive.CauchyDavenport

@[expose] public section
/-! Ordinary addition of nonempty fibres in a finite abelian group. -/

open scoped Pointwise

namespace Restricted

/-- A lower bound for the least prime divisor of the group order can be
used as the cutoff in the ordinary Cauchy–Davenport inequality. -/
theorem ordinary_bound {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    {p : ℕ} (hp : p ≤ (Nat.card G).minFac)
    {C D : Finset G} (hc : C.Nonempty) (hd : D.Nonempty) :
    min p (C.card + D.card - 1) ≤ (C + D).card := by
  have hmin : p ≤ AddMonoid.minOrder G := by
    refine AddMonoid.le_minOrder_iff_forall_addSubgroup.2 fun H hH _ ↦ ?_
    have : Nontrivial H := H.bot_or_nontrivial.resolve_left hH
    exact WithTop.coe_le_coe.2 (hp.trans (Nat.minFac_le_of_dvd Finite.one_lt_card
      (AddSubgroup.card_addSubgroup_dvd_card H)))
  have h := cauchy_davenport_minOrder_add hc hd
  rw [min_le_iff] at h ⊢
  exact h.imp (fun h₁ ↦ Nat.cast_le.mp (hmin.trans h₁)) (fun h₂ ↦ Nat.cast_le.mp h₂)

end Restricted
