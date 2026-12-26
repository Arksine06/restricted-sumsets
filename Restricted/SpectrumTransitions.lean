module

public import Restricted.SpectrumSparse

@[expose] public section
/-!
# Sparse transitions for a shift and one wrap
-/

namespace Restricted.Spectrum.Sparse
open Finset Module Function Wedge Recovery
variable {k : ℕ}

def start (k : ℕ) : State k := [⟨1, fun i => i.val⟩]

def liftTerm (t : Term k) : State k :=
  List.ofFn (fun i => ⟨t.c, update t.f i (t.f i + 1)⟩)

/-- A wrap moves a single index down to n-d. Its sign is determined
    by the adjacent swaps bringing that index into position. -/
def wrapTerm (n d : ℕ) (t : Term k) : State k :=
  if ∀ i, t.f i < n then
    List.ofFn (fun i : Fin k =>
      if t.f i = n-1 then moveLeft ⟨t.c, update t.f i (n-d)⟩ else ⟨0,t.f⟩)
  else []

def raised (n : ℕ) (L : State k) : State k := clean n (L.flatMap liftTerm)
def wrapped (n d : ℕ) (L : State k) : State k := clean n (L.flatMap (wrapTerm n d))

/-- The two states are A^j v and the variation inserting one D in A^(j+1). -/
def states (k n d : ℕ) : ℕ → State k × State k
  | 0 => (start k, wrapped n d (start k))
  | j+1 =>
    let old := states k n d j
    let x := raised n old.1
    (x, clean n (raised n old.2 ++ wrapped n d x))

variable (K : Type*) [Field K] (n : ℕ)
noncomputable section

theorem value_start : value K n (start k) = botV K n k := by
  simp [start, termValue, botV]

theorem value_ofFn (f : Fin k → Term k) :
    value K n (List.ofFn f) = ∑ i, termValue K n (f i) := by
  rw [value, List.map_ofFn, List.sum_ofFn]
  rfl

theorem value_liftTerm (t : Term k) :
    value K n (liftTerm t) = rho k (J K n) (termValue K n t) := by
  rw [liftTerm, value_ofFn, termValue, map_smul, shift_pure, Finset.smul_sum]
  rfl

theorem value_wrapTerm (t : Term k) (d : ℕ) :
    value K n (wrapTerm n d t) = rho k (wrap K n d) (termValue K n t) := by
  rw [wrapTerm, termValue, map_smul]
  split
  · rename_i hb
    rw [value_ofFn, wrap, unit_pure K n t.f hb, Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    split
    · rw [moveLeft_value]
      rfl
    · rw [termValue, Int.cast_zero, zero_smul, smul_zero]
  · rename_i hb
    push Not at hb
    obtain ⟨i,hi⟩ := hb
    rw [pure_out K n hi, map_zero, smul_zero, value_nil]

theorem transition (L : State k) {f : Term k → State k} (A : End K (ExtSpace K n k))
    (hf : ∀ t, value K n (f t) = A (termValue K n t)) :
    value K n (L.flatMap f) = A (value K n L) := by
  induction L with
  | nil => rw [List.flatMap_nil, value_nil, map_zero]
  | cons t L ih =>
    rw [List.flatMap_cons, value_append, hf, ih, value_cons, map_add]

theorem value_raised (L : State k) :
    value K n (raised n L) = rho k (J K n) (value K n L) := by
  rw [raised, clean_value]
  exact transition K n L _ (value_liftTerm K n)

theorem value_wrapped (L : State k) (d : ℕ) :
    value K n (wrapped n d L) = rho k (wrap K n d) (value K n L) := by
  rw [wrapped, clean_value]
  exact transition K n L _ (fun t => value_wrapTerm K n t d)

theorem value_states (k d j : ℕ) :
    value K n (states k n d j).1 = ((rho k (J K n))^j) (botV K n k) ∧
    value K n (states k n d j).2 =
      variation (rho k (J K n)) (rho k (wrap K n d)) (botV K n k) j := by
  induction j with
  | zero =>
    simp [states, value_start, value_wrapped, variation]
  | succ j ih =>
    simp only [states, value_raised, clean_value, value_append, value_wrapped,
      ih.1, ih.2, variation_step, pow_succ', mul_apply_eq_comp, and_self]

end
end Restricted.Spectrum.Sparse
