module

public import Restricted.SpectrumRecurrence

@[expose] public section
/-!
# Nonzero minors on the exterior power

The table is checked twice. One calculation uses integer determinants.
The second replays the actions on both columns from the lowest wedge.
-/

namespace Restricted.Spectrum
open Wedge Recovery Sparse

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
theorem minors_replayed : Certificates.minors.all replay = true := by decide +kernel

/-- Actual two-coordinate witnesses for the residual tests. -/
theorem minor_test (K : Type*) [Field K] {q : ℕ} [CharP K q] (hq : q.Prime)
    (w : Certificates.Witness) (hw : w ∈ Certificates.minors)
    (hchar : w.k*w.l+1 < q)
    (h11 : ¬(q = 11 ∧ w.k = 3 ∧ w.l = 3))
    (h17 : ¬(q = 17 ∧ w.k = 3 ∧ w.l = 5)) :
    let A := rho w.k (J K (w.k+w.l))
    let D := rho w.k (wrap K (w.k+w.l) (w.s+1))
    let v := botV K (w.k+w.l) w.k
    ∃ r t : ExtSpace K (w.k+w.l) w.k →ₗ[K] K,
      r ((A^(w.k*w.l-w.s)) v) * t (variation A D v (w.k*w.l)) ≠
      t ((A^(w.k*w.l-w.s)) v) * r (variation A D v (w.k*w.l)) := by
  have hdet : ¬q ∣ w.det.natAbs := by
    rw [Certificates.exceptional_primes w hw hq hchar]
    simp only [Prod.mk.injEq]
    rintro (⟨⟨h₁,h₂,_⟩,h₃⟩ | ⟨⟨h₁,h₂,_⟩,h₃⟩)
    · exact h11 ⟨h₃,h₁,h₂⟩
    · exact h17 ⟨h₃,h₁,h₂⟩
  have hnz : (w.det : K) ≠ 0 := fun he =>
    hdet (Int.natCast_dvd_natCast.mp
      (Int.dvd_natAbs.mpr ((CharP.intCast_eq_zero_iff K q w.det).mp he)))
  have hc := List.all_eq_true.mp Certificates.verify_minors w hw
  unfold Certificates.Witness.test at hc
  obtain ⟨_,_,_,_,hd,_⟩ := of_decide_eq_true hc
  rw [← hd, Int.cast_sub, Int.cast_mul, Int.cast_mul] at hnz
  have hh := List.all_eq_true.mp minors_replayed w hw
  unfold replay at hh
  obtain ⟨hX,hY,hI,hJ⟩ := of_decide_eq_true hh
  obtain ⟨r,rx,ry⟩ := match_value K _ _ _ _ _ hX hY hI
  obtain ⟨t,tx,ty⟩ := match_value K _ _ _ _ _ hX hY hJ
  rw [← rx, ← ry, ← tx, ← ty, (value_states K _ _ _ _).1,
    (value_states K _ _ _ _).2] at hnz
  exact ⟨r,t,sub_ne_zero.mp hnz⟩

end Restricted.Spectrum
