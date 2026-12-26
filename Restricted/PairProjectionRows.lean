module

public import Restricted.FibersLowering

@[expose] public section
/-!
# The three small rows in the second exterior power

The two-slot form of the lowering argument also works when there is
no third slot. In this case the third power has just two terms,
and computing the fourth power needs only the two-slot product rule.
-/

namespace Restricted.Projection.Pairs
open Wedge Tests Finset Function Module
noncomputable section

def pair (a b : ℕ) (i : Fin 2) : ℕ := if i = 0 then a else b

theorem pair_bound {n a b : ℕ} (ha : a < n) (hb : b < n) :
    ∀ i, pair a b i < n := by
  intro i
  unfold pair
  split <;> assumption

theorem pair_degree (a b : ℕ) : degree (pair a b) = (a : ℤ)+b-1 := by
  simp [degree, Fin.sum_univ_two,pair]

variable (K : Type*) [Field K] (n : ℕ)

theorem bot_pair : botV K n 2 = pureV K n (pair 0 1) := by
  rw [botV,show (fun i : Fin 2 => i.val) = pair 0 1 from by decide]

theorem shift_pair (a b : ℕ) :
    rho 2 (J K n) (pureV K n (pair a b)) =
    pureV K n (pair (a+1) b) + pureV K n (pair a (b+1)) := by
  have h₀ : update (pair a b) 0 (pair a b 0 + 1) = pair (a+1) b := by
    funext i
    rcases (show i = 0 ∨ i = 1 by decide +revert) with rfl|rfl <;> simp [pair]
  have h₁ : update (pair a b) 1 (pair a b 1 + 1) = pair a (b+1) := by
    funext i
    rcases (show i = 0 ∨ i = 1 by decide +revert) with rfl|rfl <;> simp [pair]
  rw [shift_pure, Fin.sum_univ_two,h₀,h₁]

theorem first : rho 2 (J K n) (botV K n 2) = pureV K n (pair 0 2) := by
  rw [bot_pair, shift_pair, pure_collision K n (by decide : ¬Injective (pair 1 1)),zero_add]

theorem cube :
    (rho 2 (J K n)^3) (botV K n 2) = pureV K n (pair 1 3) +
      (pureV K n (pair 1 3) + pureV K n (pair 0 4)) := by
  rw [pow_succ',pow_two,mul_apply_eq_comp,mul_apply_eq_comp,first,shift_pair,map_add,
    shift_pair,shift_pair,pure_collision K n (by decide : ¬Injective (pair 2 2)),zero_add]

theorem triple (hn : 5 ≤ n) :
    coord K n (pair 1 3) ((rho 2 (J K n)^3) (botV K n 2)) = 2 := by
  have he := coord_missing K n (f := pair 1 3) (g := pair 0 4) (i := 0) (by decide)
  have hd := coord_diag K n (f := pair 1 3) (by decide) (pair_bound (by omega) (by omega))
  rw [cube,map_add,map_add,he,hd]
  ring

theorem fourth (hn : 5 ≤ n) :
    coord K n (pair 1 4) ((rho 2 (J K n)^4) (botV K n 2)) = 3 ∧
    coord K n (pair 2 3) ((rho 2 (J K n)^4) (botV K n 2)) = 2 := by
  have ha := coord_missing K n (f := pair 1 4) (g := pair 2 3) (i := 0) (by decide)
  have hb := coord_missing K n (f := pair 1 4) (g := pair 0 5) (i := 0) (by decide)
  have hc := coord_missing K n (f := pair 2 3) (g := pair 1 4) (i := 0) (by decide)
  have hd := coord_missing K n (f := pair 2 3) (g := pair 0 5) (i := 0) (by decide)
  have h₁ := coord_diag K n (f := pair 1 4) (by decide) (pair_bound (by omega) (by omega))
  have h₂ := coord_diag K n (f := pair 2 3) (by decide) (pair_bound (by omega) (by omega))
  rw [pow_succ',mul_apply_eq_comp,cube]
  simp only [map_add, shift_pair,ha,hb,hc,hd,h₁,h₂]
  constructor <;> ring

theorem hook_zero (r : ℕ) (hr : 2 ≤ r) (M : End K (Space K n)) :
    coord K n (pair 1 (r+1)) (rho 2 M (rho 2 (J K n) (botV K n 2))) = 0 := by
  rw [first]
  apply coord_rho K n (show (0 : Fin 2) ≠ 1 by decide)
  · intro j
    change (if j = 0 then 1 else r+1) ≠ 0
    split <;> omega
  · intro j
    simp only [pair, ite_eq_right (one_ne_zero : (1 : Fin 2) ≠ 0)]
    split <;> omega

theorem lower_zero (hn : 5 ≤ n) (m : ℕ) (M : End K (Space K n)) :
    coord K n (pair 2 3) ((rho 2 (F K n)^m) (rho 2 M (botV K n 2))) = 0 := by
  induction m generalizing M with
  | zero =>
    rw [pow_zero,one_apply_eq_self,bot_pair]
    exact coord_rho K n (i := 0) (j := 1) (by decide) (by decide) (by decide) M
  | succ m ih =>
    have he : rho 2 (F K n) (rho 2 M (botV K n 2)) =
        rho 2 (F K n * M - M * F K n) (botV K n 2) := by
      rw [rho_comm,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
        lower_bot K n (by omega),map_zero,sub_zero]
    rw [pow_succ,mul_apply_eq_comp,he,ih]

end
end Restricted.Projection.Pairs
