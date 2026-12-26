module

public import Restricted.Endpoint
public import Restricted.UniformBridge

@[expose] public section
/-! Turn the alternating tuple tests into actual linear functionals. -/
namespace Restricted.Wedge
open Finset Function Module exteriorPower Recovery Uniform
noncomputable section
variable {K : Type*} [Field K] {k l s : ℕ}

def fromDual (D : FullDual K k l s) : ExtSpace K (k+l) k →ₗ[K] K :=
  (eb K (k+l) k).constr K (fun r => D.eval (row (k+l) r))

theorem fromDual_pure (D : FullDual K k l s) (f : Fin k → ℕ) :
    fromDual D (pureV K (k+l) f) = D.eval f := by
  by_cases hi : Injective f
  · by_cases hb : ∀ i, f i < k+l
    · obtain ⟨σ,hs⟩ := sorted hi
      obtain ⟨r,he⟩ := row_exists (k+l) hs (fun i => hb (σ i))
      have h : fromDual D (eb K (k+l) k r) = D.eval (row (k+l) r) :=
        (eb K (k+l) k).constr_basis K (fun t => D.eval (row (k+l) t)) r
      rw [eb_apply, he, pure_perm, map_smul, D.perm, smul_eq_mul] at h
      have hu : ((σ.sign : ℤ) : K) ≠ 0 := by
        exact (Int.isUnit_iff.mp σ.sign.isUnit).elim (fun e => by simp [e])
          (fun e => by simp [e])
      exact mul_left_cancel₀ hu h
    have h : D.eval f = 0 := by_contra fun he => hb (D.support f he).2
    push Not at hb
    obtain ⟨i,hb⟩ := hb
    rw [pure_out K (k+l) hb,map_zero,h]
  have h : D.eval f = 0 := by_contra fun he => hi (D.support f he).1
  rw [pure_collision K (k+l) hi,map_zero,h]

theorem fromDual_kill (D : FullDual K k l s) (x : ExtSpace K (k+l) k) :
    fromDual D (rho k (J K (k+l)) x) = 0 := by
  suffices h : (fromDual D).comp (rho k (J K (k+l))) = 0 from DFunLike.congr_fun h x
  apply pure_ext
  intro f hm hb
  rw [LinearMap.comp_apply, shift_pure, map_sum, LinearMap.zero_apply]
  simp_rw [fromDual_pure]
  exact D.ann f hm hb

theorem J_pow_vec (K : Type*) [Field K] (n i s : ℕ) :
    (J K n ^ s) (vec K n i) = vec K n (i+s) := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ', mul_apply_eq_comp, ih, J_vec, Nat.add_assoc]

theorem fromDual_detect (D : FullDual K k l s) :
    fromDual D (rho k (J K (k+l) ^ s) (botV K (k+l) k)) ≠ 0 := by
  rw [botV,pureV,rho_apply,map_sum]
  apply ne_of_eq_of_ne _ D.detects
  apply sum_congr rfl
  intro i _
  rw [comp_apply,J_pow_vec,pure_update,fromDual_pure]

/-- The functional in the original monomial basis. -/
def functional (D : FullDual K k l s) : ExtSpace K (k+l) k →ₗ[K] K :=
  (fromDual D).comp (exteriorPower.map k (revEnd K (k+l)))

theorem functional_vanishes (D : FullDual K k l s) (x : ExtSpace K (k+l) k) :
    functional D (rho k (F K (k+l)) x) = 0 := by
  rw [functional, LinearMap.comp_apply, intertwine K k _ _ _ (rev_F K (k+l))]
  exact fromDual_kill D _

theorem functional_detects (D : FullDual K k l s) (hn : k+l ≤ k*l+1) (hg : Good K (k*l)) :
    functional D (rho k (F K (k+l) ^ s)
      ((rho k (J K (k+l)) ^ (k*l)) (botV K (k+l) k))) ≠ 0 := by
  obtain ⟨c,hc,he⟩ := rev_top K k l hn hg
  rw [functional, LinearMap.comp_apply, intertwine K k _ _ _ (rev_F_pow K (k+l) s), he,
    map_smul,map_smul,smul_eq_mul]
  exact mul_ne_zero hc (fromDual_detect D)

end
end Restricted.Wedge
