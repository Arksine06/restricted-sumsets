module

public import Restricted.UniformAlt

@[expose] public section
noncomputable section
namespace Restricted.Uniform
open Finset Equiv

variable {n : ℕ} {K : Type*} [Field K]

/-- Drop the first two labels. -/
def tail₂ (f : Fin (n+2) → ℕ) : Fin n → ℕ := fun i => f i.succ.succ

theorem succ₂_ne_one (i : Fin n) : i.succ.succ ≠ 1 := by
  rw [← Fin.succ_zero_eq_one]
  exact Fin.succ_injective _ |>.ne i.succ_ne_zero

/-- Adjoin the pair of labels (0,1) at the front. In weighted coordinates
the factor (x₀ − x₁)^m divided by m! has coefficient (−1)^v at (u,v)
for u+v=m. -/
def prepend (m : ℕ) (P : Coeff K n) : Coeff K (n+2) :=
  fun f => if f 0 + f 1 = m then (-1 : K)^(f 1) * P (tail₂ f) else 0

theorem prepend_support {P : Coeff K n} {m : ℕ} {f : Fin (n+2) → ℕ}
    (hf : prepend m P f ≠ 0) : f 0 + f 1 = m ∧ P (tail₂ f) ≠ 0 := by
  unfold prepend at hf
  split at hf
  next h => exact ⟨h,(mul_ne_zero_iff.mp hf).2⟩
  next => exact False.elim (hf rfl)

theorem Ann.prepend {P : Coeff K n} (h : Ann P) (m : ℕ) :
    Ann (prepend m P) := by
  intro f
  have h₀ : tail₂ (inc f 0) = tail₂ f := by
    funext i
    exact inc_of_ne _ (Fin.succ_ne_zero _)
  have h₁ : tail₂ (inc f 1) = tail₂ f := by
    funext i
    exact inc_of_ne _ (succ₂_ne_one _)
  have hx (i : Fin n) : tail₂ (inc f i.succ.succ) = inc (tail₂ f) i := by
    exact Function.update_comp_eq_of_injective f
      (show Function.Injective (fun j : Fin n => j.succ.succ) by
        intro u v he
        exact Fin.succ_injective _ (Fin.succ_injective _ he)) i _
  have hzero : (0 : Fin (n+2)) ≠ 1 := Fin.zero_ne_one
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.succ_zero_eq_one]
  simp only [Restricted.Uniform.prepend,inc_self,inc_of_ne f hzero,inc_of_ne f hzero.symm,
    inc_of_ne f (Ne.symm (Fin.succ_ne_zero _)),inc_of_ne f (Ne.symm (succ₂_ne_one _)),
    h₀,h₁,hx]
  rw [sum_ite_irrel, ← mul_sum, h, mul_zero, sum_const_zero,ite_self,add_zero]
  rw [show f 0 + 1 + f 1 = f 0 + (f 1 + 1) by omega]
  split
  · rw [pow_succ,mul_neg_one,neg_mul,add_neg_cancel]
  · exact zero_add _

theorem Degree.prepend {P : Coeff K n} {d : ℕ} (h : Degree P d) (m : ℕ) :
    Degree (prepend m P) (m+d) := by
  intro f hf
  obtain ⟨hp,ht⟩ := prepend_support hf
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.succ_zero_eq_one,← add_assoc,hp]
  exact congrArg (m + ·) (h _ ht)

theorem prepend_fst (P : Coeff K n) (m : ℕ) : Bound (prepend m P) 0 m := by
  intro f hf
  have := (prepend_support hf).1
  omega

theorem prepend_snd (P : Coeff K n) (m : ℕ) : Bound (prepend m P) 1 m := by
  intro f hf
  have := (prepend_support hf).1
  omega

theorem Bound.prepend {P : Coeff K n} {d : ℕ} {i : Fin n} (h : Bound P i d) (m : ℕ) :
    Bound (prepend m P) i.succ.succ d :=
  fun _ hf => h _ (prepend_support hf).2

theorem Bound.mono {P : Coeff K n} {d e : ℕ} {i : Fin n} (h : Bound P i d)
    (he : d ≤ e) : Bound P i e := fun _ hf => (h _ hf).trans he

/-- No labels with positive exponents. -/
def unitCoeff (K : Type*) [Field K] (n : ℕ) : Coeff K n :=
  fun f => if (∀ i, f i = 0) then 1 else 0

theorem unit_ann (K : Type*) [Field K] (n : ℕ) : Ann (unitCoeff K n) := by
  intro f
  refine sum_eq_zero fun i _ => ite_eq_right (fun h => ?_)
  have hi := h i
  rw [inc_self] at hi
  omega

theorem unit_degree (K : Type*) [Field K] (n : ℕ) : Degree (unitCoeff K n) 0 := by
  intro f hf
  unfold unitCoeff at hf
  split at hf
  next h => exact sum_eq_zero (fun i _ => h i)
  next => exact False.elim (hf rfl)

theorem unit_bound (K : Type*) [Field K] (n : ℕ) (i : Fin n) : Bound (unitCoeff K n) i 0 := by
  intro f hf
  unfold unitCoeff at hf
  split at hf
  next h => exact le_of_eq (h i)
  next => exact False.elim (hf rfl)

end Restricted.Uniform
