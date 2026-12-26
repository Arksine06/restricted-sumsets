module

public import Restricted.FibersBlocks
public import Mathlib.LinearAlgebra.Alternating.Basic

@[expose] public section
/-!
# A projected annihilator on the alternating space

Subtracting the projected sum acts by raising one local Jordan index.
A tuple with a repeated vector is already zero. A tuple without repetition
has degree at most the upper endpoint of its occupation interval. Strong
bounds for every tuple therefore follow by direct induction on the power.
-/

open Finset Function Module Polynomial
namespace Restricted.Projection.Blocks
noncomputable section

variable {q n k : ℕ} [Fact q.Prime] {x : Fin n → ZMod q}
    {V N : Type*} [AddCommGroup V] [Module (ZMod q) V] [AddCommGroup N] [Module (ZMod q) N]
    {M : End (ZMod q) V} {Z : End (ZMod q) N}

def Chain (e : Block x → V) (M : End (ZMod q) V) : Prop :=
  ∀ (a : ZMod q) (j : Fin (caps x a)), M (e ⟨a,j⟩) = a • e ⟨a,j⟩ +
    if h : j.val + 1 < caps x a then e ⟨a,⟨j.val+1,h⟩⟩ else 0

variable {e : Block x → V} (A : V [⋀^Fin k]→ₗ[ZMod q] N)

theorem raised_entry (hM : Chain e M) (v : Fin k → Block x) (i : Fin k) :
    A (update (e ∘ v) i (M ((e ∘ v) i))) =
      label v i • A (e ∘ v) +
        if h : level v i + 1 < caps x (label v i) then A (e ∘ raiseAt v i h) else 0 := by
  have hu : M ((e ∘ v) i) = label v i • (e ∘ v) i +
      if h : level v i + 1 < caps x (label v i) then e ⟨label v i,⟨level v i+1,h⟩⟩ else 0 :=
    hM (v i).1 (v i).2
  rw [hu, A.map_update_add, A.map_update_smul, update_eq_self]
  by_cases h : level v i + 1 < caps x (label v i)
  · rw [dite_eq_left h, dite_eq_left h]
    congr 2
    funext j
    by_cases hji : j = i
    · subst j; simp [raiseAt]
    · simp [raiseAt,hji]
  · rw [dite_eq_right h, dite_eq_right h, A.map_update_zero]

theorem raise_action (hM : Chain e M)
    (hZ : ∀ u : Fin k → V, Z (A u) = ∑ i, A (update u i (M (u i)))) (v : Fin k → Block x) :
    (Z - algebraMap (ZMod q) (End (ZMod q) N) (residue v)) (A (e ∘ v)) =
      ∑ i : Fin k, if h : level v i + 1 < caps x (label v i) then
        A (e ∘ raiseAt v i h) else 0 := by
  rw [LinearMap.sub_apply, hZ]
  change _ - residue v • A (e ∘ v) = _
  simp_rw [raised_entry A hM v]
  rw [sum_add_distrib, ← sum_smul, residue, add_sub_cancel_left]

theorem chain_kill (hM : Chain e M)
    (hZ : ∀ u : Fin k → V, Z (A u) = ∑ i, A (update u i (M (u i)))) (s : ℕ)
    (v : Fin k → Block x) (hs : ceilingLevel v < degree v + s) :
    ((Z - algebraMap (ZMod q) (End (ZMod q) N) (residue v)) ^ s) (A (e ∘ v)) = 0 := by
  induction s generalizing v with
  | zero =>
    by_cases hi : Function.Injective v
    · exact ((not_lt_of_ge (interval hi).2) (by simpa using hs)).elim
    · rw [A.map_eq_zero_of_not_injective _ (fun h => hi (Injective.of_comp h)), map_zero]
  | succ s ih =>
    rw [pow_succ, mul_apply_eq_comp, raise_action A hM hZ, map_sum]
    refine sum_eq_zero (fun i _ => ?_)
    split
    · rename_i h
      have ht := ih (raiseAt v i h) (by rw [ceiling_raise, degree_raise]; omega)
      rwa [residue_raise] at ht
    · exact map_zero _

theorem annihilates_vector (hM : Chain e M)
    (hZ : ∀ u : Fin k → V, Z (A u) = ∑ i, A (update u i (M (u i)))) (v : Fin k → Block x) :
    aeval Z (exponentPolynomial x k) (A (e ∘ v)) = 0 := by
  by_cases hi : Function.Injective v
  · have h := chain_kill A hM hZ _ v (ceiling_lt hi)
    unfold exponentPolynomial
    rw [← prod_erase_mul _ _ (mem_univ (residue v)), map_mul, mul_apply_eq_comp,
      map_pow, map_sub, aeval_X, aeval_C, h, map_zero]
  · rw [A.map_eq_zero_of_not_injective _ (fun h => hi (Injective.of_comp h)), map_zero]

/-- The chain calculation on tuples from a spanning family yields an
annihilating polynomial on the whole space. -/
theorem annihilates_of_span (hM : Chain e M)
    (hZ : ∀ u : Fin k → V, Z (A u) = ∑ i, A (update u i (M (u i))))
    (hspan : Submodule.span (ZMod q) (A '' {u | Set.range u ⊆ Set.range e}) = ⊤) :
    aeval Z (exponentPolynomial x k) = 0 := by
  apply LinearMap.ext_on hspan
  rintro _ ⟨u,hu,rfl⟩
  have hex (i : Fin k) : ∃ b, e b = u i := hu ⟨i,rfl⟩
  choose v hv using hex
  have he : e ∘ v = u := funext hv
  rw [← he, annihilates_vector A hM hZ, LinearMap.zero_apply]

end
end Restricted.Projection.Blocks
