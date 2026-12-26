module

public import Restricted.FibersLowering
public import Restricted.Frobenius

@[expose] public section
/-!
# Linear witnesses for all powers below the restricted sumset threshold

At degrees two and three we start on the first raised vector. For every
degree r at least four we lower r−4 times and read the same square row.
No determinant formula for arbitrary shapes is needed.
-/

open Module
namespace Restricted.Projection
open Wedge Tests

theorem companion_entries {q k l : ℕ} [Fact q.Prime] (hk : 3 ≤ k) (hl : k ≤ l)
    (hp : k*l+1 < q) (c : ℕ → ZMod q) :
    Entries (ZMod q) (rho k (companion (ZMod q) (k+l) c)) (k*l+1) q := by
  have hn : k+3 ≤ k+l := by omega
  have hw : 3 ≤ k*l := by
    have := Nat.mul_le_mul_right l hk
    omega
  have hK : Recovery.Good (ZMod q) (k*l) := Recovery.good_of_char hp
  have h2 : (2 : ZMod q) ≠ 0 := by simpa using hK 2 (by decide) (by omega)
  have h3 : (3 : ZMod q) ≠ 0 := by simpa using hK 3 (by decide) (by omega)
  have hs := stringData (ZMod q) k l
  intro r hr
  by_cases hlo : r < 2
  · refine ⟨probe (ZMod q) (k+l) (wave k 0 0) (botV (ZMod q) (k+l) k) r, ?_, ?_, ?_⟩
    · intro j hj
      apply probe_earlier
      rw [wave_degree hk]
      omega
    · rw [probe_top _ _ _ _ _ (by rw [wave_degree hk]; omega)]
      have hbase : coord (ZMod q) (k+l) (wave k 0 0)
          ((rho k (J (ZMod q) (k+l))^0) (botV (ZMod q) (k+l) k)) ≠ 0 := by
        rw [pow_zero, one_apply_eq_self, botV, ← wave_base,
          coord_diag _ _ (wave_mono (by decide : 0 ≤ 0)).injective
            (wave_lt (by decide) (by omega))]
        exact one_ne_zero
      simpa only [Nat.zero_add] using lower_power_ne hs hK hbase
        (m := r) (by omega)
    · omega
  by_cases hhi : r < 4
  · refine ⟨probe (ZMod q) (k+l) (wave k 1 r)
      (rho k (J (ZMod q) (k+l)) (botV (ZMod q) (k+l) k)) 0, ?_, ?_, ?_⟩
    · intro j hj
      rw [probe_step _ _ _ (by omega)]
      apply probe_earlier
      rw [wave_degree hk]
      omega
    · rw [probe_step _ _ _ (by omega),
        probe_top _ _ _ _ _ (by rw [wave_degree hk]; omega),
        pow_zero,one_apply_eq_self]
      rcases (show r = 2 ∨ r = 3 by omega) with rfl|rfl
      · rw [row_three _ _ hk hn]
        exact h2
      · rw [row_four_hook _ _ hk hn]
        exact h3
    · intro h
      rw [probe_apply, pow_zero, one_apply_eq_self, rho_frob, row_hook_zero _ _ hk h]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ r by omega)
    refine ⟨probe (ZMod q) (k+l) (wave k 2 2) (botV (ZMod q) (k+l) k) m, ?_, ?_, ?_⟩
    · intro j hj
      apply probe_earlier
      rw [wave_degree hk]
      omega
    · rw [probe_top _ _ _ _ _ (by rw [wave_degree hk]; omega)]
      apply lower_power_ne hs hK _ (by omega)
      rw [row_four_square _ _ hk hn]
      exact h2
    · intro _
      rw [probe_apply, rho_frob, lower_power_zero _ _ hk (by omega)]

end Restricted.Projection
