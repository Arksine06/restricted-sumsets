module

public import Restricted.SpectrumTransitions
public import Restricted.Certificates

@[expose] public section
/-!
# Reading coordinates of the two states

A finite certificate checks sortedness and the exact integer coefficients
of both selected coordinates. The same calculation therefore works in
every characteristic, including those dividing a wrapped factorial.
-/

namespace Restricted.Spectrum.Sparse
open Finset Module Function Wedge Recovery
variable {k : ℕ}

def ordered (n : ℕ) (f : Fin k → ℕ) : Bool :=
  decide ((∀ i j : Fin k, i < j → f i < f j) ∧ ∀ i, f i < n)

def entry (f : Fin k → ℕ) (L : State k) : ℤ :=
  (L.map fun t => if ∀ i, t.f i = f i then t.c else 0).sum

def fromList (k : ℕ) (I : List ℕ) : Fin k → ℕ := fun i => I[i.val]!

def matchRow (n : ℕ) (X Y : State k) (I : List ℕ) (u : ℤ × ℤ) : Bool :=
  let f := fromList k I
  decide (ordered n f = true ∧ entry f X = u.1 ∧ entry f Y = u.2)

def replay (w : Certificates.Witness) : Bool :=
  let n := w.k+w.l
  let X := (states w.k n (w.s+1) (w.k*w.l-w.s)).1
  let Y := (states w.k n (w.s+1) (w.k*w.l)).2
  decide (X.all (fun t => ordered n t.f) = true ∧
          Y.all (fun t => ordered n t.f) = true ∧
          matchRow n X Y w.I w.u = true ∧ matchRow n X Y w.J w.v = true)

variable (K : Type*) [Field K] (n : ℕ)
noncomputable section

theorem row_injective :
    Injective (row n (k := k)) := by
  intro s t he
  apply (eb ℚ n k).injective
  rw [eb_apply, eb_apply, he]

theorem entry_value (s : Set.powersetCard (Fin n) k) (L : State k)
    (h : L.all (fun t => ordered n t.f) = true) :
    (eb K n k).coord s (value K n L) = (entry (row n s) L : K) := by
  induction L with
  | nil => simp [entry]
  | cons t L ih =>
    obtain ⟨ht,hl⟩ := by simpa only [List.all_cons, Bool.and_eq_true] using h
    obtain ⟨ho,hb⟩ := of_decide_eq_true ht
    obtain ⟨u,hu⟩ := row_exists n (f := t.f) (fun _ _ hlt => ho _ _ hlt) hb
    rw [value_cons, map_add, ih hl, termValue, map_smul, ← hu, ← eb_apply,
      Basis.coord_apply, Basis.repr_self_apply]
    unfold entry
    rw [List.map_cons, List.sum_cons, Int.cast_add]
    by_cases he : u = s
    · subst u
      rw [ite_eq_left rfl, ite_eq_left (fun i => congrFun hu.symm i), smul_eq_mul, mul_one]
    · have hne : ¬∀ i, t.f i = row n s i :=
        fun e => he (row_injective n (hu.trans (funext e)))
      rw [ite_eq_right he, ite_eq_right hne, Int.cast_zero, smul_zero]

theorem match_value (X Y : State k) (I : List ℕ) (u : ℤ × ℤ)
    (hX : X.all (fun t => ordered n t.f) = true)
    (hY : Y.all (fun t => ordered n t.f) = true)
    (h : matchRow n X Y I u = true) :
    ∃ r : ExtSpace K n k →ₗ[K] K,
      r (value K n X) = u.1 ∧ r (value K n Y) = u.2 := by
  obtain ⟨ho,hx,hy⟩ := of_decide_eq_true h
  obtain ⟨hs,hb⟩ := of_decide_eq_true ho
  obtain ⟨s,he⟩ := row_exists n (f := fromList k I) (fun _ _ hlt => hs _ _ hlt) hb
  refine ⟨(eb K n k).coord s, ?_, ?_⟩
  · rw [entry_value K n s X hX, he, hx]
  · rw [entry_value K n s Y hY, he, hy]

end
end Restricted.Spectrum.Sparse
