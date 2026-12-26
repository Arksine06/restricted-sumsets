module

public import Restricted.Reverse
public import Restricted.ProjectionDegree

@[expose] public section
/-! The highest vector becomes a nonzero scalar multiple of the lowest one. -/
namespace Restricted.Wedge
open Finset Function Module exteriorPower Recovery
noncomputable section
variable {k l : ℕ}

theorem start_le {f : Fin k → ℕ} (h : StrictMono f) (i : Fin k) : i.val ≤ f i := by
  suffices hh : ∀ a : ℕ, ∀ ha : a < k, a ≤ f ⟨a,ha⟩ from hh _ i.isLt
  intro a
  induction a with
  | zero => exact fun _ => Nat.zero_le _
  | succ a ih =>
    intro ha
    have he : f ⟨a,by omega⟩ < f ⟨a+1,ha⟩ := h (show (⟨a,by omega⟩ : Fin k) < ⟨a+1,ha⟩ from Nat.lt_succ_self _)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) he)

theorem low_unique {f : Fin k → ℕ} (hm : StrictMono f) (hz : degree f = 0) :
    f = fun i => i.val := by
  have le : ∀ i, (i.val : ℤ) ≤ (f i : ℤ) := fun i => Int.ofNat_le.mpr (start_le hm i)
  funext i
  have h := start_le hm i
  by_contra ne
  have lt : (∑ j : Fin k, (j.val : ℤ)) < ∑ j, (f j : ℤ) :=
    sum_lt_sum (fun j _ => le j) ⟨i,mem_univ i,by omega⟩
  exact lt.ne (sub_eq_zero.mp hz).symm

theorem rev_degree {f : Fin k → ℕ} (hb : ∀ i, f i < k+l) :
    degree (fun i => k+l-1-f i) = (↑(k*l : ℕ) : ℤ) - degree f := by
  have ht : 2 * (∑ i : Fin k, (i.val : ℤ)) = (k : ℤ)*((k : ℤ)-1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℤ))]
    clear hb f
    induction k with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
      ring
  have he (i : Fin k) : ((↑(k+l-1-f i : ℕ) : ℤ)) = k + (l : ℤ) - 1 - f i := by
    have := hb i
    omega
  unfold degree
  simp_rw [he]
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  linear_combination -ht

variable (K : Type*) [Field K]

theorem proj_zero (n k : ℕ) (x : ExtSpace K n k) :
    ∃ c : K, P K n k 0 x = c • botV K n k := by
  let w := botV K n k
  let f : Set.powersetCard (Fin n) k → K := fun s => if degree (row n s) = 0 then 1 else 0
  let g := ((eb K n k).constr K) f
  have he : P K n k 0 = g.smulRight w := by
    apply (eb K n k).ext
    intro s
    rw [LinearMap.smulRight_apply]
    rw [show g (eb K n k s) = f s from (eb K n k).constr_basis K f s, eb_apply, P_pure]
    unfold f
    split
    next hz =>
      rw [one_smul, low_unique (row_mono n s) hz]
      rfl
    next => rw [zero_smul]
  exact ⟨g x, DFunLike.congr_fun he x⟩

theorem rev_proj (k l : ℕ) (x : ExtSpace K (k+l) k) :
    P K (k+l) k 0 (exteriorPower.map k (revEnd K (k+l)) x) =
    exteriorPower.map k (revEnd K (k+l)) (P K (k+l) k (k*l : ℕ) x) := by
  let R := exteriorPower.map k (revEnd K (k+l))
  suffices h : P K (k+l) k 0 * R = R * P K (k+l) k (k*l : ℕ) from
    DFunLike.congr_fun h x
  apply pure_ext
  intro f _ hb
  unfold R
  rw [mul_apply_eq_comp,mul_apply_eq_comp,mapped_pure _ _ _ hb,map_smul,
    P_pure,rev_degree hb,P_pure]
  split_ifs with h e
  · rw [mapped_pure _ _ _ hb]
  · omega
  · omega
  · simp

theorem rev_top (k l : ℕ) (hn : k+l ≤ k*l+1) (hg : Good K (k*l)) :
    ∃ c : K, c ≠ 0 ∧
      exteriorPower.map k (revEnd K (k+l))
        ((rho k (J K (k+l)) ^ (k*l)) (botV K (k+l) k)) = c • botV K (k+l) k := by
  let A := rho k (J K (k+l))
  let w := (A ^ (k*l)) (botV K (k+l) k)
  let R := exteriorPower.map k (revEnd K (k+l))
  have hp : P K (k+l) k (k*l : ℕ) w = w := by
    have h := (graded K (k+l) k (fun _ => 0)).top
      (bot_high K _ _) (bot_low K _ _) (k*l)
    simpa [companion, w, A] using h
  obtain ⟨c,hc⟩ := proj_zero K _ _ (R w)
  have eq := (rev_proj K k l w).symm.trans hc
  rw [hp] at eq
  refine ⟨c,?_,eq⟩
  intro hz
  rw [hz, zero_smul, ← map_zero R] at eq
  have hne : w ≠ 0 :=
    Recovery.pow_ne_zero (stringData K k l) hg (bot_ne_zero K _ (by omega)) le_rfl
  exact hne (rev_injective K _ hn hg k eq)

end
end Restricted.Wedge
