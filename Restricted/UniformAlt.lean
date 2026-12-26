module

public import Restricted.UniformCore

@[expose] public section
noncomputable section
namespace Restricted.Uniform
open Finset Equiv

variable {n : ℕ} {K : Type*} [Field K]

/-- Signed sum over the labels. -/
def alternating (P : Coeff K n) : Coeff K n :=
  fun f => ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : K) * P (f ∘ σ)

theorem alt_swap (P : Coeff K n) (f : Fin n → ℕ) (i j : Fin n) (h : i ≠ j) :
    alternating P (f ∘ Equiv.swap i j) = -alternating P f := by
  unfold alternating
  rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j)) (fun σ : Perm (Fin n) =>
    ((Perm.sign σ : ℤ) : K) * P (f ∘ σ)), ← sum_neg_distrib]
  refine sum_congr rfl (fun σ _ => ?_)
  change _ = -(((Perm.sign ((Equiv.swap i j) * σ) : ℤ) : K) * P (f ∘ ⇑(Equiv.swap i j * σ)))
  rw [Perm.sign_mul,Perm.sign_swap h]
  simp only [one_mul,Units.val_neg, Int.cast_neg, neg_mul,neg_neg]
  rfl

theorem alt_perm (P : Coeff K n) (f : Fin n → ℕ) (π : Perm (Fin n)) :
    alternating P f = ((Perm.sign π : ℤ) : K) * alternating P (f ∘ π) := by
  unfold alternating
  rw [← Equiv.sum_comp (Equiv.mulLeft π) (fun σ : Perm (Fin n) =>
    ((Perm.sign σ : ℤ) : K) * P (f ∘ σ)), mul_sum]
  refine sum_congr rfl (fun σ _ => ?_)
  change ((Perm.sign (π * σ) : ℤ) : K) * P (f ∘ ⇑(π * σ)) = _
  rw [Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_assoc]
  rfl

theorem Ann.alternating {P : Coeff K n} (h : Ann P) :
    Ann (alternating P) := by
  intro f
  unfold Restricted.Uniform.alternating
  rw [sum_comm]
  refine sum_eq_zero (fun σ _ => ?_)
  rw [← mul_sum]
  suffices (∑ i, P (inc f i ∘ σ)) = 0 by rw [this, mul_zero]
  rw [← Equiv.sum_comp σ (fun i => P (inc f i ∘ σ))]
  simp_rw [inc, Function.update_comp_eq_of_injective f σ.injective]
  exact h (f ∘ σ)

theorem alt_support {P : Coeff K n} {f : Fin n → ℕ} (h : alternating P f ≠ 0) :
    ∃ σ : Perm (Fin n), P (f ∘ σ) ≠ 0 := by
  obtain ⟨σ,_,hs⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ,(mul_ne_zero_iff.mp hs).2⟩

theorem Degree.alternating {P : Coeff K n} {m : ℕ} (h : Degree P m) :
    Degree (alternating P) m := by
  intro f hf
  obtain ⟨σ,he⟩ := alt_support hf
  rw [← Equiv.sum_comp σ f]
  exact h _ he

theorem Bound.alternating {P : Coeff K n} {m : ℕ} (h : ∀ i, Bound P i m) :
    ∀ i, Bound (alternating P) i m := by
  intro i f hf
  obtain ⟨σ,he⟩ := alt_support hf
  simpa using h (σ.symm i) _ he

theorem alt_injective {P : Coeff K n} {f : Fin n → ℕ} (h : alternating P f ≠ 0)
    (h₂ : (2 : K) ≠ 0) : Function.Injective f := by
  intro i j he
  by_contra hn
  have eq : f ∘ Equiv.swap i j = f := by
    funext a
    simp only [Function.comp_apply,Equiv.swap_apply_def]
    split
    · subst a
      exact he.symm
    · split
      · subst a
        exact he
      · rfl
  have e := alt_swap P f i j hn
  rw [eq] at e
  apply mul_ne_zero h₂ h
  rw [two_mul, ← eq_neg_iff_add_eq_zero]
  exact e

/-- The target exponent of each label, with the noncentral labels
listed in decreasing order. -/
def target (t s : ℕ) : Fin (t+1) → ℕ := fun i => if i.val = t then s else t - i.val

/-- A certificate before alternation. -/
structure Good (P : Coeff K (n+1)) (s : ℕ) : Prop where
  ann : Ann P
  degree : Degree P ((∑ i : Fin (n+1), i.val) + s)
  bound : ∀ i, Bound P i s
  hook : alternating P (target n s) ≠ 0

/-- A functional on a rectangle with a rows and s+1-a columns, extended by zero. -/
structure Dual (K : Type*) [Field K] (a s : ℕ) where
  eval : (Fin a → ℕ) → K
  ann : ∀ f : Fin a → ℕ, (∑ i, eval (Function.update f i (f i + 1))) = 0
  support : ∀ f, eval f ≠ 0 → Function.Injective f ∧ (∀ i, f i ≤ s) ∧
    ∑ i, f i = (∑ i : Fin a, i.val) + s
  swap : ∀ f (i j : Fin a), i ≠ j → eval (f ∘ Equiv.swap i j) = -eval f
  hook : eval (fun i => if i.val+1 = a then s else i.val+1) ≠ 0

/-- Reversal of the noncentral labels, keeping the last label fixed. -/
def reverseLabels (n : ℕ) : Perm (Fin (n+1)) :=
  let f := fun i : Fin (n+1) =>
    (⟨if i.val = n then n else n - 1 - i.val,by split <;> omega⟩ : Fin (n+1))
  have h : Function.Involutive f := by
    intro i
    apply Fin.ext
    simp only [f]
    split_ifs <;> omega
  ⟨f,f,h,h⟩

theorem Good.toDual {P : Coeff K (n+1)} {s : ℕ} (h : Good P s)
    (h₂ : (2 : K) ≠ 0) : Nonempty (Dual K (n+1) s) := by
  have hb := Bound.alternating h.bound
  refine ⟨⟨alternating P,h.ann.alternating,
    fun f hf => ⟨alt_injective hf h₂,fun i => hb i f hf,h.degree.alternating f hf⟩,
    alt_swap P,?_⟩⟩
  have hr : (target n s ∘ reverseLabels n) =
      (fun i : Fin (n+1) => if i.val+1 = n+1 then s else i.val+1) := by
    funext i
    have hval : (reverseLabels n i).val = if i.val = n then n else n - 1 - i.val := rfl
    simp only [Function.comp_apply,target,hval]
    split_ifs <;> omega
  rw [← hr]
  intro he
  have hx := h.hook
  rw [alt_perm P _ (reverseLabels n),he,mul_zero] at hx
  exact hx rfl

end Restricted.Uniform
