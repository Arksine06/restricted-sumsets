module

public import Restricted.Uniform

@[expose] public section
noncomputable section
namespace Restricted.Uniform
open Finset Equiv

variable {n k l s : ℕ} {K : Type*} [Field K]

/-- A functional on tuple coordinates, extended by zero outside the
rectangle. Its value on the sum of the s-step moves of the bottom tuple
is nonzero. -/
structure FullDual (K : Type*) [Field K] (k l s : ℕ) where
  eval : (Fin k → ℕ) → K
  swap : ∀ f (i j : Fin k), i ≠ j → eval (f ∘ Equiv.swap i j) = -eval f
  support : ∀ f, eval f ≠ 0 → Function.Injective f ∧ ∀ i, f i < k+l
  ann : ∀ f : Fin k → ℕ, StrictMono f → (∀ i, f i < k+l) →
    (∑ i, eval (Function.update f i (f i+1))) = 0
  detects : (∑ i : Fin k, eval (Function.update (fun j : Fin k => j.val) i (i.val+s))) ≠ 0

theorem sign_perm {P : Coeff K n}
    (h : ∀ f (i j : Fin n), i ≠ j → P (f ∘ Equiv.swap i j) = -P f)
    (f : Fin n → ℕ) (σ : Perm (Fin n)) :
    P (f ∘ σ) = ((Perm.sign σ : ℤ) : K) * P f := by
  induction σ using Perm.swap_induction_on' with
  | one => simp
  | mul_swap σ x y hne ih =>
    change P ((f ∘ σ) ∘ Equiv.swap x y) = _
    rw [h _ _ _ hne,ih,Perm.sign_mul,Perm.sign_swap hne]
    simp only [mul_neg,mul_one,Units.val_neg,Int.cast_neg,neg_mul]

theorem FullDual.perm (D : FullDual K k l s) (f : Fin k → ℕ) (σ : Perm (Fin k)) :
    D.eval (f ∘ σ) = ((Perm.sign σ : ℤ) : K) * D.eval f :=
  sign_perm D.swap f σ

/-- Moving one entry of the bottom tuple by s. -/
def move (s : ℕ) (i : Fin k) : Fin k → ℕ :=
  Function.update (fun j : Fin k => j.val) i (i.val+s)

theorem FullDual.widen (D : FullDual K k l s) {b : ℕ} (hb : l ≤ b) :
    Nonempty (FullDual K k b s) := by
  refine ⟨⟨D.eval,D.swap,?_,?_,D.detects⟩⟩
  · intro f h
    obtain ⟨hi,hl⟩ := D.support f h
    exact ⟨hi,fun i => (hl i).trans_le (Nat.add_le_add_left hb k)⟩
  · intro f hm _
    by_cases h : ∀ i, f i < k+l
    · exact D.ann f hm h
    refine sum_eq_zero (fun i _ => ?_)
    by_contra hn
    have hl := (D.support _ hn).2
    apply h
    intro j
    have he := hl j
    by_cases hx : j = i
    · subst i
      rw [Function.update_self] at he
      omega
    rw [Function.update_of_ne hx] at he
    exact he

end Restricted.Uniform
