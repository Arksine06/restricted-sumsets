module

public import Restricted.Strict
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section
/-!
# Rigidity of a projection from power entries

The annihilating polynomial may have repeated roots. The power tests are
constructed in FibersEntries.
-/

open Finset Polynomial
namespace Restricted.Projection

variable {K : Type*} [Field K] {E : Type*} [Ring E] {N q : ℕ}

/-- At every distance below N choose an entry which first occurs at
that distance. At distance at least two choose an entry changing at least
two indices, invisible to the single-index action of the qth power. -/
def Entries (K : Type*) [Field K] [Algebra K E] (Z : E) (N q : ℕ) : Prop :=
  ∀ r < N, ∃ L : E →ₗ[K] K, (∀ j < r, L (Z^j) = 0) ∧ L (Z^r) ≠ 0 ∧
    (2 ≤ r → L (Z^q) = 0)

section
variable [Algebra K E] {Z : E}

theorem leading_entry {g : K[X]} {L : E →ₗ[K] K} (hg : g ≠ 0)
    (hprev : ∀ j < g.natDegree, L (Z^j) = 0)
    (htop : L (Z^g.natDegree) ≠ 0) : L (aeval Z g) ≠ 0 := by
  rw [aeval_eq_sum_range, sum_range_succ, map_add, map_sum,
      sum_eq_zero (fun j hj => by rw [map_smul, hprev j (mem_range.mp hj), smul_zero]),
      zero_add, map_smul, smul_eq_mul, coeff_natDegree]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hg) htop

theorem degree_lower (h : Entries K Z N q) {f : K[X]} (hf : f ≠ 0)
    (ha : aeval Z f = 0) : N ≤ f.natDegree := by
  by_contra! ht
  obtain ⟨L, hprev, htop, _⟩ := h f.natDegree ht
  apply leading_entry hf hprev htop
  rw [ha, map_zero]

theorem linear_remainder (h : Entries K Z N q) {g : K[X]}
    (hd : g.natDegree < N) (he : aeval Z g = Z^q) : g.natDegree < 2 := by
  by_contra! ht
  have hg : g ≠ 0 := by rintro rfl; simp at ht
  obtain ⟨L, hprev, htop, hsingle⟩ := h g.natDegree hd
  apply leading_entry hg hprev htop
  rw [he, hsingle ht]

end

variable [hq : Fact q.Prime] [Algebra (ZMod q) E] {Z : E}

/-- Two distinct roots pin down the linear remainder. Divisibility by
the finite-field polynomial then controls the multiplicities. -/
theorem annihilator (h : Entries (ZMod q) Z N q) {f : (ZMod q)[X]}
    (ha : aeval Z f = 0) (hdeg : f.natDegree ≤ N)
    (hs : 1 < f.roots.toFinset.card) :
    f ∣ X^q-X ∧ f.roots.toFinset.card = N := by
  have hn : f ≠ 0 := by rintro rfl; simp at hs
  have hdn := le_antisymm hdeg (degree_lower h hn ha)
  have hpos : f.natDegree ≠ 0 := by
    have hle := (Multiset.toFinset_card_le f.roots).trans (Polynomial.card_roots' f)
    omega
  let g := (X^q : (ZMod q)[X]) % f
  have hdvd : f ∣ X^q - g := by
    refine ⟨X^q / f, ?_⟩
    have hh : g + f * (X ^ q / f) = X ^ q := EuclideanDomain.mod_add_div _ _
    exact sub_eq_iff_eq_add'.mpr hh.symm
  have heval : aeval Z g = Z^q := by
    have he : aeval Z (X^q - g) = 0 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd ha
    rw [map_sub, map_pow, aeval_X, sub_eq_zero] at he
    exact he.symm
  have hd : g.natDegree < N := (Polynomial.natDegree_mod_lt _ hpos).trans_eq hdn
  have hgl := linear_remainder h hd heval
  have hX : g = X := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq' g X f.roots.toFinset
    · intro a ha'
      have hr : f.eval a = 0 := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha')
      have he : f.eval a ∣ (X^q - g).eval a := Polynomial.eval_dvd hdvd
      rw [hr, zero_dvd_iff, eval_sub, eval_pow, eval_X, ZMod.pow_card, sub_eq_zero] at he
      rw [eval_X]
      exact he.symm
    · rw [natDegree_X]; omega
  rw [hX] at hdvd
  refine ⟨hdvd, ?_⟩
  have hnz : (X^q-X : (ZMod q)[X]) ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq.out.one_lt
  have hroots : (X^q-X : (ZMod q)[X]).roots = (Finset.univ : Finset (ZMod q)).val := by
    simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod q)
  have hsplit : Splits (X^q-X : (ZMod q)[X]) := by
    rw [splits_iff_card_roots, hroots, ← Finset.card_def, Finset.card_univ, ZMod.card,
      Polynomial.natDegree_X_pow_sub_X hq.out.one_lt]
  have hle := Polynomial.roots.le_of_dvd hnz hdvd
  rw [hroots] at hle
  have hnodup : f.roots.Nodup := Multiset.nodup_of_le hle Finset.univ.nodup
  rw [Multiset.toFinset_card_of_nodup hnodup, ← (hsplit.of_dvd hnz hdvd).natDegree_eq_card_roots, hdn]

/-- The polynomial takes one factor per sum upstairs, including repeats of
the projected value. No assumption is made on the projected fiber sizes. -/
noncomputable def fiberPolynomial {G : Type*} [AddCommGroup G] (φ : G →+ ZMod q)
    (Y : Finset G) : (ZMod q)[X] := ∏ y ∈ Y, (X - C (φ y))

variable {G : Type*} [AddCommGroup G]

theorem roots_fiberPolynomial (φ : G →+ ZMod q) (Y : Finset G) :
    (fiberPolynomial φ Y).roots.toFinset = Y.image φ := by
  unfold fiberPolynomial
  rw [Polynomial.roots_prod _ _ (prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (φ i)))]
  ext a
  simp [eq_comm]

theorem degree_fiberPolynomial (φ : G →+ ZMod q) (Y : Finset G) :
    (fiberPolynomial φ Y).natDegree ≤ Y.card := by
  unfold fiberPolynomial
  apply (Polynomial.natDegree_prod_le _ _).trans
  simp

theorem injectivity [DecidableEq G] {A : Finset G} {k : ℕ} {φ : G →+ ZMod q}
    (hk : 1 ≤ k) (hA : k < A.card) (hφ : 1 < (A.image φ).card)
    (h : Entries (ZMod q) Z (sums k A).card q)
    (ha : aeval Z (fiberPolynomial φ (sums k A)) = 0) :
    Set.InjOn φ (sums k A) ∧ Set.InjOn φ A := by
  have hh := projection_sums_nonconstant hφ hk hA
  rw [← roots_fiberPolynomial] at hh
  have ht := (annihilator h ha (degree_fiberPolynomial _ _) hh).2
  rw [roots_fiberPolynomial] at ht
  have hi := card_image_iff.mp ht
  exact ⟨hi, reflect_points hi hk hA⟩

/-- A fiber bound truncated at the least prime factor already suffices
when every projected fiber has strictly fewer elements. -/
theorem fiber_dvd {φ : G →+ ZMod q} {Y : Finset G} {p : ℕ}
    {d : ZMod q → ℕ} (hsmall : Y.card < p)
    (hb : ∀ r, min p (d r) ≤ (Y.filter fun y => φ y = r).card) :
    (∏ r : ZMod q, (X - C r) ^ d r) ∣ fiberPolynomial φ Y := by
  have hle (r : ZMod q) : d r ≤ (Y.filter fun y => φ y = r).card :=
    (min_le_iff.mp (hb r)).resolve_left
      (not_le.mpr ((card_filter_le _ _).trans_lt hsmall))
  refine ⟨∏ r : ZMod q, (X - C r) ^ ((Y.filter fun y => φ y = r).card - d r), ?_⟩
  unfold fiberPolynomial
  rw [← prod_fiberwise' Y φ (fun r => X - C r), ← prod_mul_distrib]
  apply prod_congr rfl
  intro r _
  rw [prod_const, ← pow_add, Nat.add_sub_of_le (hle r)]

end Restricted.Projection
