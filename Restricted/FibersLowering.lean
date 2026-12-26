module

public import Restricted.FibersRows
public import Restricted.StringData

@[expose] public section
/-!
# Lowering a two-position test

A row of degree four detects the fourth power on the lowest vector.
Applying the lowering operator m times extends this to degree 4+m.
The same lowered row vanishes on every one-position action because
the lowering operator kills the lowest vector and its commutator
with such an action is again a one-position action.
-/

namespace Restricted.Projection.Tests
open Finset Function Module exteriorPower Wedge
noncomputable section

variable (K : Type*) [Field K] (n : ℕ) {k : ℕ}

/-- Coordinate selection automatically projects to the indicated degree. -/
theorem coord_project (f : Fin k → ℕ) (x : ExtSpace K n k) :
    coord K n f (P K n k (degree f) x) = coord K n f x := by
  suffices h : (coord K n f).comp (P K n k (degree f)) = coord K n f from
    DFunLike.congr_fun h x
  apply pure_ext
  intro g hg _
  rw [LinearMap.comp_apply,P_pure]
  split
  · rfl
  rename_i hne
  rw [map_zero]
  symm
  by_cases h : ∀ i, ∃ j, f j = g i
  · choose s hs using h
    have hi : Injective s := fun i j he =>
      hg.injective ((hs i).symm.trans ((congrArg f he).trans (hs j)))
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective s (Finite.injective_iff_bijective.mp hi)
    have he : f ∘ σ = g := funext hs
    exact (hne (by rw [← he,degree_perm])).elim
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact coord_missing K n hi

theorem lower_power_project (m : ℕ) (t : ℤ) (x : ExtSpace K n k) :
    P K n k t ((rho k (F K n)^m) x) =
    (rho k (F K n)^m) (P K n k (t+m) x) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, lower_proj, ih, mul_apply_eq_comp]
    rw [show t+1+(m : ℤ) = t + (↑(m+1 : ℕ) : ℤ) by omega]

theorem lower_power_zero (hk : 3 ≤ k) (hn : k ≤ n)
    (m : ℕ) (M : End K (Space K n)) :
    coord K n (wave k 2 2) ((rho k (F K n)^m) (rho k M (botV K n k))) = 0 := by
  induction m generalizing M with
  | zero => rw [pow_zero, one_apply_eq_self,row_square_zero K n hk]
  | succ m ih =>
    have he : rho k (F K n) (rho k M (botV K n k)) =
        rho k (F K n * M - M * F K n) (botV K n k) := by
      rw [rho_comm, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        lower_bot K n hn, map_zero, sub_zero]
    rw [pow_succ,mul_apply_eq_comp,he,ih]

theorem companion_low (hn : k < n) (c : ℕ → K) :
    rho k (companion K n c) (botV K n k) = rho k (J K n) (botV K n k) := by
  rw [companion,map_add,map_sum,LinearMap.add_apply,LinearMap.sum_apply]
  apply add_eq_left.mpr
  refine sum_eq_zero fun i _ => ?_
  rw [map_smul,LinearMap.smul_apply,wrap,botV,
    unit_pure K n _ (fun j => j.isLt.trans hn)]
  rw [sum_eq_zero (fun j _ => ite_eq_right (by omega : j.val ≠ n-1)),smul_zero]

section
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {A B H : End K V} {v : V} {W r m : ℕ}

theorem lower_power_ne (h : Recovery.StringData A B H v W) (hK : Recovery.Good K W)
    {L : V →ₗ[K] K} (hL : L ((A^r) v) ≠ 0) (hm : r+m ≤ W) :
    L ((B^m) ((A^(r+m)) v)) ≠ 0 := by
  induction m with
  | zero => simpa using hL
  | succ m ih =>
    have h1 : ((r+m : ℕ) : K) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact hK _ (by omega) (by omega)
    have h2 : (W : K) - ((r+m : ℕ) : K) ≠ 0 := by
      rw [← Nat.cast_sub (by omega : r+m ≤ W)]
      exact hK _ (by omega) (by omega)
    rw [← Nat.add_assoc r m 1, pow_succ B, mul_apply_eq_comp, Recovery.lower h, map_smul, map_smul]
    exact smul_ne_zero (mul_ne_zero h1 h2) (ih (by omega))

end

/-- Lower m steps before reading a fixed coordinate. -/
def probe (f : Fin k → ℕ) (x : ExtSpace K n k) (m : ℕ) :
    End K (ExtSpace K n k) →ₗ[K] K where
  toFun T := coord K n f ((rho k (F K n)^m) (T x))
  map_add' S T := by simp
  map_smul' c T := by simp

theorem probe_apply (f : Fin k → ℕ) (x : ExtSpace K n k) (m : ℕ)
    (T : End K (ExtSpace K n k)) :
    probe K n f x m T = coord K n f ((rho k (F K n)^m) (T x)) := rfl

theorem probe_graded (f : Fin k → ℕ) (x : ExtSpace K n k) (m : ℕ)
    (T : End K (ExtSpace K n k)) :
    probe K n f x m T =
      coord K n f ((rho k (F K n)^m) (P K n k (degree f + m) (T x))) := by
  rw [probe_apply, ← lower_power_project, coord_project]

theorem probe_earlier (f : Fin k → ℕ) (m : ℕ) (c : ℕ → K)
    {j : ℕ} (hj : (j : ℤ) < degree f + m) :
    probe K n f (botV K n k) m (rho k (companion K n c)^j) = 0 := by
  have h : ∀ t > 0, P K n k t (botV K n k) = 0 :=
    fun t ht => by rw [P_bot,ite_eq_right ht.ne]
  rw [probe_graded, (graded K n k c).above h hj, map_zero, map_zero]

theorem probe_top (f : Fin k → ℕ) (m : ℕ) (c : ℕ → K)
    {r : ℕ} (he : degree f + m = (r : ℤ)) :
    probe K n f (botV K n k) m (rho k (companion K n c)^r) =
    coord K n f ((rho k (F K n)^m) ((rho k (J K n)^r) (botV K n k))) := by
  have h : ∀ t > 0, P K n k t (botV K n k) = 0 :=
    fun t ht => by rw [P_bot,ite_eq_right ht.ne]
  have hz : P K n k 0 (botV K n k) = botV K n k := by rw [P_bot,ite_eq_left rfl]
  rw [probe_graded,he,(graded K n k c).top h hz]

theorem probe_step (f : Fin k → ℕ) (hn : k < n) (c : ℕ → K) (j : ℕ) :
    probe K n f (rho k (J K n) (botV K n k)) 0 (rho k (companion K n c)^j) =
    probe K n f (botV K n k) 0 (rho k (companion K n c)^(j+1)) := by
  rw [probe_apply,probe_apply,pow_succ,mul_apply_eq_comp,companion_low K n hn]

end
end Restricted.Projection.Tests
