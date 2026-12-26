module

public import Restricted.Grading
public import Restricted.SpectrumWedge

@[expose] public section
/-! The full length string for the lowering and raising operators. -/
namespace Restricted.Wedge
open Finset Function Module exteriorPower
noncomputable section
variable (K : Type*) [Field K] (n : ℕ)

theorem J_nilpotent (k l : ℕ) : (rho k (J K (k+l)))^(k*l+1) = 0 := by
  apply Spectrum.shift_nilpotent k l (Pi.basisFun K (Fin (k+l)))
  intro i
  conv_lhs => rw [← vec_lt K _ i.isLt, J_vec]
  rfl

theorem collision {k : ℕ} (f : Fin k → ℕ) (i j : Fin k) (hne : i ≠ j) :
    pureV K n (update f i (f j)) = 0 := by
  apply pure_collision
  exact fun h => hne (h (by rw [update_self, update_of_ne hne.symm]))

theorem lower_bot {k : ℕ} (h : k ≤ n) :
    rho k (F K n) (botV K n k) = 0 := by
  rw [botV, lower_pure K n _ (fun i => i.isLt.trans_le h)]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i.val = 0
  · simp [hi]
  let j : Fin k := ⟨i.val-1, by omega⟩
  have ne : i ≠ j := fun e => by have : i.val = i.val-1 := congrArg Fin.val e; omega
  rw [collision K n Fin.val i j ne, smul_zero]

theorem weight_sum (k l : ℕ) :
    (∑ i : Fin k, (2*(i.val : K) - (↑(k+l : ℕ) : K) + 1)) = -(↑(k*l : ℕ) : K) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => 2*(j : K) - (↑(k+l : ℕ) : K) + 1)]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, Nat.cast_add, Nat.cast_mul]
  have htri : 2 * ∑ i ∈ range k, (i : K) = (k : K)*((k : K)-1) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
      ring
  rw [htri]
  ring

theorem stringData (k l : ℕ) :
    Recovery.StringData (rho k (J K (k+l))) (rho k (F K (k+l)))
      (rho k (H K (k+l))) (botV K (k+l) k) (k*l) := by
  constructor
  · intro x
    have h := rho_comm k (J K (k+l)) (F K (k+l))
    rw [JF] at h
    exact sub_eq_iff_eq_add'.mp (DFunLike.congr_fun h.symm x)
  · intro x
    have h := rho_comm k (H K (k+l)) (J K (k+l))
    rw [HJ, map_smul] at h
    exact sub_eq_iff_eq_add'.mp (DFunLike.congr_fun h.symm x)
  · exact lower_bot K (k+l) (Nat.le_add_right _ _)
  · unfold botV pureV
    rw [Spectrum.eigen_wedge (t := vec K (k+l) ∘ (fun i : Fin k => i.val)) (μ := fun i : Fin k =>
        (2*(i.val : K) - (↑(k+l : ℕ) : K) + 1)) (fun i => H_vec K (k+l) i.val),
      weight_sum]

end
end Restricted.Wedge
