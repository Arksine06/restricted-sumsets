module

public import Restricted.Wedge
public import Restricted.Fibers
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section
/-!
Frobenius commutes with the exterior derivative. Pull back a function of an
ordered tuple in a single position. These pullbacks commute in distinct
positions, even on the full space of functions before alternation.
-/
namespace Restricted.Wedge
open Finset Function Module exteriorPower
noncomputable section

section
variable {K V N : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup N] [Module K N] {k : ℕ}

def pull (M : End K V) (i : Fin k) :
    End K ((Fin k → V) → N) where
  toFun f x := f (subAt M x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_commute (M : End K V) (i j : Fin k) :
    Commute (pull (N := N) M i) (pull M j) := by
  by_cases h : i = j
  · rw [h]
  apply LinearMap.ext
  intro f
  funext x
  change f (subAt M (subAt M x i) j) = f (subAt M (subAt M x j) i)
  rw [subAt_comm _ _ _ i j h]

theorem pull_pow (M : End K V) (i : Fin k) (m : ℕ) (f : (Fin k → V) → N)
    (x : Fin k → V) :
    (pull M i ^ m) f x = f (subAt (M^m) x i) := by
  induction m generalizing x with
  | zero => simp [subAt]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (pull M i ^ m) f (subAt M x i) = _
    rw [ih,subAt_same,pow_succ]

theorem exterior_pow (M : End K V) (m : ℕ) (x : Fin k → V) :
    (rho k M ^ m) (ιMulti K k x) =
    ((∑ i : Fin k, pull M i)^m) (fun t => ιMulti K k t) x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, rho_apply, map_sum, pow_succ', mul_apply_eq_comp,
      LinearMap.sum_apply, Finset.sum_apply]
    exact sum_congr rfl fun i _ => ih (subAt M x i)

end

theorem rho_frob {q : ℕ} [Fact q.Prime] (k : ℕ)
    {V : Type*} [AddCommGroup V] [Module (ZMod q) V] (M : End (ZMod q) V) :
    (rho k M)^q = rho k (M^q) := by
  let N := ⋀[ZMod q]^k V
  cases subsingleton_or_nontrivial N with
  | inl h =>
    apply LinearMap.ext
    exact fun _ => h.elim _ _
  | inr h =>
    let _ : Nontrivial N := h
    let _ : CharP (End (ZMod q) ((Fin k → V) → N)) q :=
      charP_of_injective_algebraMap (algebraMap (ZMod q) _).injective q
    apply lift_ext
    intro x
    rw [exterior_pow, Projection.commuting_Frobenius (q := q) (univ : Finset (Fin k)) (pull (N := N) M) (pull_commute M), rho_apply,
      LinearMap.sum_apply, Finset.sum_apply]
    exact sum_congr rfl fun i _ => pull_pow M i q (fun t => ιMulti (ZMod q) k t) x

end
end Restricted.Wedge
