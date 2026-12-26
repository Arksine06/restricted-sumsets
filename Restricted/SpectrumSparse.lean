module

public import Restricted.Tuples
public import Restricted.Recovery

@[expose] public section
/-!
# Signed sparse vectors for the residual rectangles

The coefficient ring for the data is the integers. Interpretation into any
field uses its canonical integer map. Normalization performs swaps with a
sign change, discards zero wedges, and adds like terms. Each operation
preserves the interpreted vector, even for inputs in arbitrary order.
-/

namespace Restricted.Spectrum.Sparse
open Finset Module Function Wedge exteriorPower

structure Term (k : ℕ) where
  c : ℤ
  f : Fin k → ℕ

abbrev State (k : ℕ) := List (Term k)
variable {k : ℕ}

/-- Exchange a descent at j with its left neighbor. -/
def exchange (j : Fin k) (t : Term k) : Term k :=
  let i : Fin k := ⟨j.val-1, by omega⟩
  if t.f j < t.f i then ⟨-t.c, t.f ∘ Equiv.swap i j⟩ else t

def moveLeft (t : Term k) : Term k := (List.finRange k).foldr exchange t

def keep (n : ℕ) (t : Term k) : Bool :=
  decide (t.c ≠ 0 ∧ (∀ i, t.f i < n) ∧ ∀ i j, t.f i = t.f j → i = j)

def gather (t : Term k) : State k → State k
  | [] => [t]
  | u :: us =>
    if ∀ i, t.f i = u.f i then ⟨t.c+u.c,u.f⟩ :: us else u :: gather t us

def clean (n : ℕ) (L : State k) : State k := (L.filter (keep n)).foldr gather []

variable (K : Type*) [Field K] (n : ℕ)
noncomputable section

def termValue (t : Term k) : ExtSpace K n k := (t.c : K) • pureV K n t.f

def value (L : State k) : ExtSpace K n k := (L.map (termValue K n)).sum

@[simp] theorem value_nil : value K n ([] : State k) = 0 := rfl

@[simp] theorem value_cons (t : Term k) (L : State k) :
    value K n (t::L) = termValue K n t + value K n L := by
  simp [value]

@[simp] theorem value_append (L R : State k) :
    value K n (L++R) = value K n L + value K n R := by
  simp [value]

theorem exchange_value (j : Fin k) (t : Term k) :
    termValue K n (exchange j t) = termValue K n t := by
  unfold exchange
  dsimp only
  split
  · rename_i h
    have hij : (⟨j.val-1,by omega⟩ : Fin k) ≠ j := by
      intro e
      rw [e] at h
      exact (lt_irrefl _ h)
    simp only [termValue, pureV, Int.cast_neg, ← Function.comp_assoc,
      (ιMulti K k).map_swap _ hij, neg_smul, smul_neg, neg_neg]
  · rfl

theorem moveLeft_value (t : Term k) :
    termValue K n (moveLeft t) = termValue K n t := by
  unfold moveLeft
  induction List.finRange k with
  | nil => rfl
  | cons j L ih => rw [List.foldr_cons, exchange_value, ih]

theorem dropped_zero (t : Term k) (h : keep n t = false) : termValue K n t = 0 := by
  unfold termValue
  by_cases hc : t.c = 0
  · rw [hc, Int.cast_zero, zero_smul]
  by_cases hb : ∀ i, t.f i < n
  · have hi : ¬Injective t.f := by
      intro hi
      have ht : keep n t = true := decide_eq_true ⟨hc,hb,fun _ _ e => hi e⟩
      exact Bool.false_ne_true (h.symm.trans ht)
    rw [pure_collision K n hi, smul_zero]
  · push Not at hb
    obtain ⟨i,hi⟩ := hb
    rw [pure_out K n hi, smul_zero]

theorem gather_value (t : Term k) (L : State k) :
    value K n (gather t L) = termValue K n t + value K n L := by
  induction L with
  | nil => exact value_cons K n t []
  | cons u L ih =>
    rw [gather, value_cons]
    split
    · rename_i h
      rw [value_cons]
      simp only [termValue, funext h, Int.cast_add, add_smul, add_assoc]
    · rw [value_cons, ih, add_left_comm]

theorem clean_value (L : State k) :
    value K n (clean n L) = value K n L := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    unfold clean at *
    rw [List.filter_cons, value_cons]
    split
    · rw [List.foldr_cons, gather_value, ih]
    · rename_i h
      rw [ih, dropped_zero K n t (Bool.eq_false_iff.mpr h), zero_add]

end
end Restricted.Spectrum.Sparse
