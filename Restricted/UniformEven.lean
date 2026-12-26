module

public import Restricted.UniformPeak

@[expose] public section
noncomputable section
namespace Restricted.Uniform
open Finset Equiv

variable {n : ℕ} {K : Type*} [Field K]

/-! Two noncentral labels. Their coordinates occur in the order z₂,z₁,y. -/

def seed₂ (K : Type*) [Field K] : Coeff K 3 := prepend 3 (unitCoeff K 1)

def base₂ (K : Type*) [Field K] (s : ℕ) : Coeff K 3 :=
  edges 2 0 (s-4) (edges 2 1 4 (seed₂ K))

theorem seed₂_at (K : Type*) [Field K] (f : Fin 3 → ℕ) (hs : f 0 + f 1 = 3) :
    seed₂ K (Function.update f 2 0) = (-1 : K) ^ (f 1) := by
  have h₀ : (0 : Fin 3) ≠ 2 := by decide
  have h₁ : (1 : Fin 3) ≠ 2 := by decide
  have hz : ∀ i, tail₂ (Function.update f 2 0) i = 0 := by
    intro i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    exact Function.update_self (2 : Fin 3) 0 f
  unfold seed₂ prepend unitCoeff
  rw [Function.update_of_ne h₀,Function.update_of_ne h₁,ite_eq_left hs,ite_eq_left hz,mul_one]

theorem base₂_peak (K : Type*) [Field K] (s q : ℕ) [CharP K q] (hs : 8 ≤ s) (hq : s < q) :
    Peak (base₂ K s) (seed₂ K) 2 s := by
  have hb : Bound (seed₂ K) 2 0 := (unit_bound K 1 0).prepend 3
  have h₁ := (peak_zero hb).extend 1 (by decide) 4 q (by omega)
  have h₂ := h₁.extend 0 (by decide) (s-4) q (by omega)
  rw [show 0 + 4 + (s - 4) = s by omega] at h₂
  exact h₂

theorem base₂_bound (K : Type*) [Field K] (s : ℕ) (hs : 8 ≤ s) (i : Fin 3)
    (hi : i ≠ 2) (f : Fin 3 → ℕ) (hf : base₂ K s f ≠ 0) : f i < s := by
  fin_cases i
  · have ha : Bound (seed₂ K) 0 3 := prepend_fst _ _
    have hb := ha.keep (i := 2) (j := 1) (by decide) (by decide) 4
    have hc := hb.grow 2 0 (s-4) f hf
    exact lt_of_le_of_lt hc (by omega)
  · have ha : Bound (seed₂ K) 1 3 := prepend_snd _ _
    have hb := ha.grow 2 1 4
    have hc := hb.keep (i := 2) (j := 0) (by decide) (by decide) (s-4) f hf
    exact lt_of_le_of_lt hc (by omega)
  · exact (hi rfl).elim

theorem base₂_good (K : Type*) [Field K] (s q : ℕ) [CharP K q] (hs : 8 ≤ s)
    (hq : s < q) (h₂ : (2 : K) ≠ 0) : Good (base₂ K s) s := by
  have hp := base₂_peak K s q hs hq
  have hb := base₂_bound K s hs
  refine ⟨(((unit_ann K 1).prepend 3).edges 2 1 4).edges 2 0 (s-4),?_,?_,?_⟩
  · have hdeg := (((unit_degree K 1).prepend 3).edges 2 1 4).edges 2 0 (s-4)
    rw [show (∑ i : Fin 3,i.val) + s = 3+0+4+(s-4) by
      rw [show (∑ i : Fin 3,i.val) = 3 by decide]
      omega]
    exact hdeg
  · intro i
    by_cases hi : i = 2
    · subst i
      exact hp.bound
    exact fun f hf => (hb i hi f hf).le
  · obtain ⟨c,hc,he⟩ := hp.at_top
    have h₀ : target 2 s 0 = 2 := rfl
    have h₁ : target 2 s 1 = 1 := rfl
    have htop : target 2 s 2 = s := rfl
    have hswap : (target 2 s ∘ Equiv.swap 0 1) 2 = s := by
      rw [Function.comp_apply,swap_apply_of_ne_of_ne (by decide) (by decide),htop]
    have hx : base₂ K s (target 2 s) = -c := by
      rw [he _ htop,seed₂_at K _ (by rw [h₀,h₁]),h₁,pow_one,mul_neg_one]
    refine alt_two (fun σ h => perm₃ σ (center_fixed _ htop hb σ h))
      (by rw [hx]; exact neg_ne_zero.mpr hc) ?_ h₂
    rw [he _ hswap,seed₂_at K _ (by
      rw [Function.comp_apply,Function.comp_apply,swap_apply_left,swap_apply_right,h₀,h₁]),
      Function.comp_apply,swap_apply_right,h₀,hx,neg_neg,neg_one_sq,mul_one]

end Restricted.Uniform
