module

public import Restricted.Tuples

@[expose] public section
/-! Homogeneous projections and the decomposition of the companion derivative. -/
namespace Restricted.Wedge
open Finset Function Module exteriorPower
noncomputable section

variable {k : ℕ}

theorem sorted {f : Fin k → ℕ} (h : Injective f) :
    ∃ σ : Equiv.Perm (Fin k), StrictMono (f ∘ σ) := by
  have hc : (univ.image f).card = k :=
    (card_image_of_injective univ h).trans (card_fin k)
  let e := (univ.image f).orderIsoOfFin hc
  let σ : Equiv.Perm (Fin k) := e.toEquiv.trans
    ((Set.equivOfEq Fintype.coe_image_univ).trans (Equiv.ofInjective f h).symm)
  have eq : f ∘ σ = fun i => (e i).val := by
    funext i
    simp [σ, Equiv.apply_ofInjective_symm]
    rfl
  exact ⟨σ,by rw [eq]; exact fun _ _ lt => e.strictMono lt⟩

theorem degree_perm (f : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    degree (f ∘ σ) = degree f := by
  rw [degree, degree, ← Equiv.sum_comp σ (fun j => (f j : ℤ))]
  rfl

variable (K : Type*) [Field K] (n : ℕ)

def P (k : ℕ) (t : ℤ) : End K (ExtSpace K n k) :=
  (eb K n k).constr K fun s =>
    if degree (row n s) = t then eb K n k s else 0

theorem P_pure (t : ℤ) (f : Fin k → ℕ) :
    P K n k t (pureV K n f) = if degree f = t then pureV K n f else 0 := by
  by_cases h : Injective f
  · by_cases hb : ∀ i, f i < n
    · obtain ⟨σ,hs⟩ := sorted h
      obtain ⟨s,he⟩ := row_exists n hs (fun i => hb (σ i))
      have a := (eb K n k).constr_basis K
        (fun r => if degree (row n r) = t then eb K n k r else 0) s
      change P K n k t (eb K n k s) = _ at a
      rw [eb_apply,he,degree_perm,pure_perm,map_smul] at a
      have hu : ((σ.sign : ℤ) : K) ≠ 0 := by
        exact (Int.isUnit_iff.mp σ.sign.isUnit).elim (fun e => by simp [e])
          (fun e => by simp [e])
      split_ifs at a ⊢ with ht
      · exact smul_right_injective _ hu a
      · exact (smul_eq_zero.mp a).resolve_left hu
    push Not at hb
    obtain ⟨i,hi⟩ := hb
    simp [pure_out K n hi]
  simp [pure_collision K n h]

theorem P_bot (k : ℕ) (t : ℤ) :
    P K n k t (botV K n k) = if (0 : ℤ) = t then botV K n k else 0 := by
  simp [botV, P_pure, degree]

theorem shift_proj (k : ℕ) (t : ℤ) (x : ExtSpace K n k) :
    P K n k t (rho k (J K n) x) = rho k (J K n) (P K n k (t-1) x) := by
  suffices h : P K n k t * rho k (J K n) = rho k (J K n) * P K n k (t-1) from
    DFunLike.congr_fun h x
  apply pure_ext
  intro f _ _
  rw [mul_apply_eq_comp, mul_apply_eq_comp, shift_pure, map_sum, P_pure]
  by_cases h : degree f = t - 1
  · rw [ite_eq_left h,shift_pure]
    exact sum_congr rfl fun i _ => by rw [P_pure, degree_update, ite_eq_left (by omega)]
  rw [ite_eq_right h, map_zero]
  exact sum_eq_zero fun i _ => by rw [P_pure, degree_update, ite_eq_right (by omega)]

theorem unit_proj (k : ℕ) (a b : ℕ) (t : ℤ) (x : ExtSpace K n k) :
    P K n k t (rho k (E K n a b) x) =
      rho k (E K n a b) (P K n k (t-a+b) x) := by
  suffices h : P K n k t * rho k (E K n a b) =
      rho k (E K n a b) * P K n k (t-a+b) from DFunLike.congr_fun h x
  apply pure_ext
  intro f _ hb
  rw [mul_apply_eq_comp, mul_apply_eq_comp, unit_pure _ _ f hb, map_sum, P_pure]
  by_cases h : degree f = t-a+b
  · rw [ite_eq_left h,unit_pure _ _ f hb]
    refine sum_congr rfl fun i _ => ?_
    split
    · rw [P_pure, degree_update, ite_eq_left (by omega)]
    · rw [map_zero]
  rw [ite_eq_right h, map_zero]
  refine sum_eq_zero fun i _ => ?_
  split
  · rw [P_pure, degree_update, ite_eq_right (by omega)]
  · rw [map_zero]

theorem lower_pure (f : Fin k → ℕ) (hb : ∀ i, f i < n) :
    rho k (F K n) (pureV K n f) =
      ∑ i, ((f i : K) * (n-(f i : K))) • pureV K n (update f i (f i - 1)) := by
  rw [pureV,rho_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [comp_apply, F_vec K n (hb i), AlternatingMap.map_update_smul, pure_update]

theorem lower_proj (k : ℕ) (t : ℤ) (x : ExtSpace K n k) :
    P K n k t (rho k (F K n) x) = rho k (F K n) (P K n k (t+1) x) := by
  suffices h : P K n k t * rho k (F K n) = rho k (F K n) * P K n k (t+1) from
    DFunLike.congr_fun h x
  apply pure_ext
  intro f _ hb
  rw [mul_apply_eq_comp, mul_apply_eq_comp, lower_pure K n _ hb, map_sum, P_pure]
  by_cases h : degree f = t + 1
  · rw [ite_eq_left h,lower_pure K n f hb]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : f i = 0
    · simp [hi]
    rw [map_smul, P_pure, degree_update, ite_eq_left (by omega)]
  rw [ite_eq_right h, map_zero]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : f i = 0
  · simp [hi]
  rw [map_smul, P_pure, degree_update, ite_eq_right (by omega), smul_zero]

theorem graded (k : ℕ) (c : ℕ → K) :
    Recovery.Graded (P K n k) (rho k (J K n)) (fun d => rho k (wrap K n d)) n c
      (rho k (companion K n c)) := by
  apply Recovery.graded_of_shift (shift_proj K n k)
  · intro d hd t x
    have := mem_Icc.mp hd
    rw [wrap,unit_proj, show t - ((n-d : ℕ) : ℤ) + ((n-1 : ℕ) : ℤ) = t-1+d by omega]
  · intro x
    simp only [companion, map_add, map_sum, map_smul, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.smul_apply]

end
end Restricted.Wedge
