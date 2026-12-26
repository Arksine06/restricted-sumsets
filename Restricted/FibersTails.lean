module

public import Restricted.Tuples

@[expose] public section
/-!
# The first three powers on the lowest vector

Only the last three positions of an increasing tuple can change during
the first three steps. We keep the lower indices arbitrary in number.
-/

namespace Restricted.Projection.Tests
open Finset Function Module exteriorPower Wedge
noncomputable section

variable {k : ℕ}

def lastSlot (hk : 3 ≤ k) : Fin k := ⟨k-1, by omega⟩
def secondSlot (hk : 3 ≤ k) : Fin k := ⟨k-2, by omega⟩
def thirdSlot (hk : 3 ≤ k) : Fin k := ⟨k-3, by omega⟩

/-- Increments a and b at the last two positions. -/
def wave (k a b : ℕ) (i : Fin k) : ℕ :=
  i.val + if i.val + 1 = k then b else if i.val + 2 = k then a else 0

def colThree (hk : 3 ≤ k) : Fin k → ℕ := update (wave k 1 1) (thirdSlot hk) (k-2)

theorem wave_last (hk : 3 ≤ k) (a b : ℕ) : wave k a b (lastSlot hk) = k-1+b := by
  simp [wave,lastSlot,show k-1+1 = k by omega]

theorem wave_second (hk : 3 ≤ k) (a b : ℕ) : wave k a b (secondSlot hk) = k-2+a := by
  simp [wave,secondSlot,show k-2+1 ≠ k by omega,show k-2+2 = k by omega]

theorem wave_mono {a b : ℕ} (hab : a ≤ b) : StrictMono (wave k a b) := by
  intro i j hij
  have h : i.val < j.val := hij
  unfold wave
  split_ifs <;> omega

theorem wave_lt {a b n : ℕ} (hab : a ≤ b) (hn : k+b ≤ n) (i : Fin k) :
    wave k a b i < n := by
  unfold wave
  split_ifs <;> omega

theorem wave_miss (a b m : ℕ) (h : k-2 ≤ m) (ha : k-2+a ≠ m) (hb : k-1+b ≠ m) :
    ∀ j, wave k a b j ≠ m := by
  intro j
  unfold wave
  split_ifs <;> omega

theorem wave_base (k : ℕ) : wave k 0 0 = fun i : Fin k => i.val := by
  funext i
  simp [wave]

theorem wave_shift_last (hk : 3 ≤ k) (a b : ℕ) :
    update (wave k a b) (lastSlot hk) (wave k a b (lastSlot hk) + 1) = wave k a (b+1) := by
  funext j
  by_cases h : j = lastSlot hk
  · subst j; rw [update_self,wave_last,wave_last]; omega
  · have hh : j.val + 1 ≠ k := by
      intro he
      exact h (Fin.ext (show j.val = k-1 by omega))
    simp [update_of_ne h, wave, hh]

theorem wave_shift_second (hk : 3 ≤ k) (a b : ℕ) :
    update (wave k a b) (secondSlot hk) (wave k a b (secondSlot hk) + 1) = wave k (a+1) b := by
  funext j
  by_cases h : j = secondSlot hk
  · subst j; rw [update_self,wave_second,wave_second]; omega
  · have hh : j.val + 2 ≠ k := by
      intro he
      exact h (Fin.ext (show j.val = k-2 by omega))
    simp [update_of_ne h, wave, hh]

theorem wave_degree (hk : 3 ≤ k) (a b : ℕ) : degree (wave k a b) = (a : ℤ)+b := by
  induction a with
  | zero =>
    induction b with
    | zero => simp [wave_base,degree]
    | succ b ih =>
      rw [← wave_shift_last hk,degree_update,ih]
      omega
  | succ a ih =>
    rw [← wave_shift_second hk,degree_update,ih]
    omega

theorem ne_last_second (hk : 3 ≤ k) : lastSlot hk ≠ secondSlot hk := by
  simp only [lastSlot,secondSlot,ne_eq,Fin.ext_iff]
  omega

theorem ne_third_second (hk : 3 ≤ k) : thirdSlot hk ≠ secondSlot hk := by
  simp only [thirdSlot,secondSlot,ne_eq,Fin.ext_iff]
  omega

theorem ne_third_last (hk : 3 ≤ k) : thirdSlot hk ≠ lastSlot hk := by
  simp only [thirdSlot,lastSlot,ne_eq,Fin.ext_iff]
  omega

theorem collision_step {f : Fin k → ℕ} {i j : Fin k} (hne : i ≠ j) (he : f i + 1 = f j) :
    ¬Injective (update f i (f i + 1)) := by
  intro hi
  exact hne (hi (by rw [update_self, update_of_ne hne.symm, he]))

variable (K : Type*) [Field K] (n : ℕ)

theorem shift_row (hk : 3 ≤ k) (b : ℕ) :
    rho k (J K n) (pureV K n (wave k 0 b)) =
      pureV K n (wave k 0 (b+1)) + pureV K n (wave k 1 b) := by
  rw [shift_pure, ← add_sum_erase _ _ (mem_univ (lastSlot hk)),
    sum_eq_single_of_mem (secondSlot hk)
      (mem_erase.mpr ⟨(ne_last_second hk).symm,mem_univ _⟩),
    wave_shift_last,wave_shift_second]
  intro i hi hi'
  have h₁ := (mem_erase.mp hi).1
  simp only [lastSlot,secondSlot,ne_eq,Fin.ext_iff] at h₁ hi'
  let j : Fin k := ⟨i.val+1,by omega⟩
  apply pure_collision
  apply collision_step (j := j) (by simp [Fin.ext_iff,j])
  unfold wave j
  simp only
  split_ifs <;> omega

theorem shift_column (hk : 3 ≤ k) :
    rho k (J K n) (pureV K n (wave k 1 1)) =
      pureV K n (wave k 1 2) + pureV K n (colThree hk) := by
  rw [shift_pure, ← add_sum_erase _ _ (mem_univ (lastSlot hk)),
    sum_eq_single_of_mem (thirdSlot hk)
      (mem_erase.mpr ⟨ne_third_last hk,mem_univ _⟩),wave_shift_last]
  · have h : wave k 1 1 (thirdSlot hk) + 1 = k-2 := by
      unfold wave thirdSlot
      simp only
      split_ifs <;> omega
    rw [h]; rfl
  intro i hi hi'
  have h₁ := (mem_erase.mp hi).1
  simp only [lastSlot,thirdSlot,ne_eq,Fin.ext_iff] at h₁ hi'
  let j : Fin k := ⟨i.val+1,by omega⟩
  apply pure_collision
  apply collision_step (j := j) (by simp [Fin.ext_iff,j])
  unfold wave j
  simp only
  split_ifs <;> omega

theorem first_wave (hk : 3 ≤ k) :
    rho k (J K n) (botV K n k) = pureV K n (wave k 0 1) := by
  have h : ¬Injective (wave k 1 0) := by
    intro hi
    exact ne_last_second hk (hi (by rw [wave_last,wave_second]; omega))
  rw [botV, ← wave_base, shift_row K n hk, pure_collision K n h, add_zero]

theorem third_wave (hk : 3 ≤ k) :
    (rho k (J K n) ^ 3) (botV K n k) =
      pureV K n (wave k 0 3) + pureV K n (wave k 1 2) +
        (pureV K n (wave k 1 2) + pureV K n (colThree hk)) := by
  rw [pow_succ', pow_two, mul_apply_eq_comp, mul_apply_eq_comp, first_wave K n hk,
    shift_row K n hk, map_add, shift_row K n hk, shift_column K n hk]

end
end Restricted.Projection.Tests
