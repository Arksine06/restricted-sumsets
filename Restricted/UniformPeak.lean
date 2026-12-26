module

public import Restricted.UniformInduct
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Restricted.Uniform
open Finset Equiv

variable {n : ℕ} {K : Type*} [Field K]

/-- Upper bound and leading coefficient in one designated slot. -/
structure Peak (P Q : Coeff K n) (i : Fin n) (d : ℕ) : Prop where
  bound : Bound P i d
  lead : ∃ c : K, c ≠ 0 ∧ ∀ f, P (Function.update f i d) = c * Q (Function.update f i 0)

theorem peak_zero {P : Coeff K n} {i : Fin n} (h : Bound P i 0) : Peak P P i 0 :=
  ⟨h,1,one_ne_zero,fun _ => (one_mul _).symm⟩

theorem Peak.extend {P Q : Coeff K n} {i : Fin n} {d : ℕ} (h : Peak P Q i d)
    (j : Fin n) (hne : i ≠ j) (m q : ℕ) [CharP K q] (hq : d+m < q) :
    Peak (edges i j m P) Q i (d+m) := by
  obtain ⟨c,hc,hc'⟩ := h.lead
  obtain ⟨b,hb,hb'⟩ := h.bound.leading hne m q hq
  exact ⟨h.bound.grow i j m,b*c,mul_ne_zero hb hc,
    fun f => by rw [hb',hc',mul_assoc]⟩

theorem Peak.at_top {P Q : Coeff K n} {i : Fin n} {d : ℕ} (h : Peak P Q i d) :
    ∃ c : K, c ≠ 0 ∧ ∀ f, f i = d → P f = c * Q (Function.update f i 0) := by
  obtain ⟨c,hc,hc'⟩ := h.lead
  refine ⟨c,hc,fun f he => ?_⟩
  have hx := hc' f
  rw [← he,Function.update_eq_self] at hx
  exact hx

theorem center_fixed {P : Coeff K n} {s : ℕ} {i : Fin n} (f : Fin n → ℕ) (hf : f i = s)
    (hb : ∀ j, j ≠ i → ∀ g, P g ≠ 0 → g j < s) (σ : Perm (Fin n)) (he : P (f ∘ σ) ≠ 0) :
    σ i = i := by
  by_contra hn
  have hn' : σ.symm i ≠ i := fun h => hn ((congrArg σ h.symm).trans (σ.apply_symm_apply _))
  have hlt := hb _ hn' _ he
  simp only [Function.comp_apply,Equiv.apply_symm_apply,hf,lt_self_iff_false] at hlt

theorem alt_two {P : Coeff K (n+2)} {f : Fin (n+2) → ℕ}
    (h : ∀ σ : Perm (Fin (n+2)), P (f ∘ σ) ≠ 0 → σ = 1 ∨ σ = Equiv.swap 0 1)
    (hp : P f ≠ 0) (hm : P (f ∘ Equiv.swap 0 1) = -P f)
    (h₂ : (2 : K) ≠ 0) :
    alternating P f ≠ 0 := by
  unfold alternating
  have hs : ({1,Equiv.swap 0 1} : Finset (Perm (Fin (n+2)))) ⊆ univ := subset_univ _
  have hn : (1 : Perm (Fin (n+2))) ∉ ({Equiv.swap 0 1} : Finset (Perm (Fin (n+2)))) := by
    rw [mem_singleton]
    intro h₁
    have hh := DFunLike.congr_fun h₁ 0
    rw [Perm.one_apply,Equiv.swap_apply_left] at hh
    exact Fin.zero_ne_one hh
  rw [← sum_subset hs (f := fun σ => ((Perm.sign σ : ℤ) : K) * P (f ∘ σ)) (fun σ _ hh => ?_),
    sum_insert hn,sum_singleton,hm,Perm.sign_swap Fin.zero_ne_one,map_one]
  · change (↑((1 : ℤˣ) : ℤ) : K) * P f + (↑((-1 : ℤˣ) : ℤ) : K) * -P f ≠ 0
    rw [Units.val_neg,Units.val_one,Int.cast_one,Int.cast_neg,Int.cast_one,one_mul,
      neg_one_mul,neg_neg,← two_mul]
    exact mul_ne_zero h₂ hp
  · by_contra he
    exact hh (by simpa using h σ (mul_ne_zero_iff.mp he).2)

theorem perm₃ : ∀ σ : Perm (Fin 3), σ 2 = 2 → σ = 1 ∨ σ = Equiv.swap 0 1 := by
  decide +kernel

theorem perm₄ : ∀ σ : Perm (Fin 4), σ 3 = 3 → σ 2 = 2 → σ = 1 ∨ σ = Equiv.swap 0 1 := by
  decide +kernel

end Restricted.Uniform
