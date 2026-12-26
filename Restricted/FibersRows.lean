module

public import Restricted.FibersCoordinates
public import Restricted.FibersTails

@[expose] public section
/-!
# Three explicit rows

The coefficients on partitions (2,1), (3,1) and (2,2) are 2, 3 and 2.
At the first two rows a single-position operation on the first raised
vector has coefficient zero. At the last row the same is true starting
at the lowest vector.
-/

namespace Restricted.Projection.Tests
open Finset Function Module exteriorPower Wedge
noncomputable section

variable (K : Type*) [Field K] (n : ℕ) {k : ℕ}

theorem row_three (hk : 3 ≤ k) (hn : k+3 ≤ n) :
    coord K n (wave k 1 2) ((rho k (J K n)^3) (botV K n k)) = 2 := by
  have ha : coord K n (wave k 1 2) (pureV K n (wave k 0 3)) = 0 := by
    apply coord_missing K n (i := secondSlot hk)
    rw [wave_second]
    exact wave_miss _ _ _ (by omega) (by omega) (by omega)
  have hb : coord K n (wave k 1 2) (pureV K n (colThree hk)) = 0 := by
    apply coord_missing K n (i := thirdSlot hk)
    rw [colThree, update_self]
    exact wave_miss _ _ _ (by omega) (by omega) (by omega)
  rw [third_wave K n hk, map_add, map_add, map_add, ha, hb,
    coord_diag K n (wave_mono (by decide : 1 ≤ 2)).injective
      (wave_lt (by decide) (by omega))]
  ring

theorem row_four_hook (hk : 3 ≤ k) (hn : k+3 ≤ n) :
    coord K n (wave k 1 3) ((rho k (J K n)^4) (botV K n k)) = 3 := by
  have ha : coord K n (wave k 1 3) (rho k (J K n) (pureV K n (wave k 0 3))) = 1 := by
    apply coord_move K n _ (wave_shift_second hk 0 3)
      (wave_mono (by decide)).injective (wave_lt (by decide) hn)
    rw [wave_second]
    exact wave_miss _ _ _ (by omega) (by omega) (by omega)
  have hb : coord K n (wave k 1 3) (rho k (J K n) (pureV K n (wave k 1 2))) = 1 := by
    apply coord_move K n _ (wave_shift_last hk 1 2)
      (wave_mono (by decide)).injective (wave_lt (by decide) hn)
    rw [wave_last]
    exact wave_miss _ _ _ (by omega) (by omega) (by omega)
  have hc : coord K n (wave k 1 3) (rho k (J K n) (pureV K n (colThree hk))) = 0 := by
    apply coord_rho K n (ne_third_last hk)
    · rw [colThree, update_self]
      exact wave_miss _ _ _ (by omega) (by omega) (by omega)
    · rw [colThree, update_of_ne (ne_third_last hk).symm, wave_last]
      exact wave_miss _ _ _ (by omega) (by omega) (by omega)
  rw [pow_succ', mul_apply_eq_comp, third_wave K n hk]
  simp only [map_add, ha, hb, hc]
  ring

theorem row_four_square (hk : 3 ≤ k) (hn : k+3 ≤ n) :
    coord K n (wave k 2 2) ((rho k (J K n)^4) (botV K n k)) = 2 := by
  have ha : coord K n (wave k 2 2) (rho k (J K n) (pureV K n (wave k 0 3))) = 0 := by
    apply coord_rho K n (ne_last_second hk)
    · rw [wave_last]; exact wave_miss _ _ _ (by omega) (by omega) (by omega)
    · rw [wave_second]; exact wave_miss _ _ _ (by omega) (by omega) (by omega)
  have hb : coord K n (wave k 2 2) (rho k (J K n) (pureV K n (wave k 1 2))) = 1 := by
    apply coord_move K n _ (wave_shift_second hk 1 2)
      (wave_mono (by decide)).injective (wave_lt (by decide) (by omega))
    rw [wave_second]
    exact wave_miss _ _ _ (by omega) (by omega) (by omega)
  have hc : coord K n (wave k 2 2) (rho k (J K n) (pureV K n (colThree hk))) = 0 := by
    apply coord_rho K n (ne_third_second hk)
    · rw [colThree, update_self]
      exact wave_miss _ _ _ (by omega) (by omega) (by omega)
    · rw [colThree, update_of_ne (ne_third_second hk).symm, wave_second]
      exact wave_miss _ _ _ (by omega) (by omega) (by omega)
  rw [pow_succ', mul_apply_eq_comp, third_wave K n hk]
  simp only [map_add, ha, hb, hc]
  ring

theorem row_hook_zero (hk : 3 ≤ k) {b : ℕ} (hb : 2 ≤ b) (M : End K (Space K n)) :
    coord K n (wave k 1 b) (rho k M (rho k (J K n) (botV K n k))) = 0 := by
  rw [first_wave K n hk]
  apply coord_rho K n (ne_last_second hk)
  · rw [wave_last]; exact wave_miss _ _ _ (by omega) (by omega) (by omega)
  · rw [wave_second]; exact wave_miss _ _ _ (by omega) (by omega) (by omega)

theorem row_square_zero (hk : 3 ≤ k) (M : End K (Space K n)) :
    coord K n (wave k 2 2) (rho k M (botV K n k)) = 0 := by
  rw [botV, ← wave_base]
  apply coord_rho K n (ne_last_second hk)
  · rw [wave_last]; exact wave_miss _ _ _ (by omega) (by omega) (by omega)
  · rw [wave_second]; exact wave_miss _ _ _ (by omega) (by omega) (by omega)

end
end Restricted.Projection.Tests
