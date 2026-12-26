module

public import Restricted.RecoveryRoots
public import Restricted.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
/-!
How an eigenspace decomposition indexed by the sumset gives the monic
annihilator equation. Also, the leading degree argument furnishing the
cardinality lower bound in the operator setting.
-/
namespace Restricted.Recovery
open Module Polynomial Finset
variable {K F V : Type*} [Field K] [Field F] [AddCommGroup V] [Module K V]
    {Z A B H : End K V} {P : ℤ → End K V} {D : ℕ → End K V} {v : V}
    {W n : ℕ} {c : ℕ → K}

/-- Evaluate at an endomorphism and act on a vector. -/
noncomputable def act (p : K[X]) (Z : End K V) (v : V) : V :=
  ∑ i ∈ range (p.natDegree+1), p.coeff i • ((Z^i) v)

theorem act_eigen (p : K[X]) {t : K} (h : Z v = t • v) :
    act p Z v = eval t p • v := by
  have e (i : ℕ) : (Z^i) v = t^i • v := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]
  unfold act
  rw [eval_eq_sum_range, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [e, smul_smul]

theorem act_monic (p : K[X]) (hp : p.Monic) (W : ℕ) (hd : p.natDegree = W+1)
    (Z : End K V) (v : V) :
    act p Z v = evalMonic Z (fun i ↦ p.coeff (W+1-i)) v W := by
  have e := hp.coeff_natDegree
  rw [hd] at e
  unfold act evalMonic
  rw [hd, sum_range_succ, e, one_smul, add_comm]
  congr 1
  refine sum_bij' (fun i _ ↦ W+1-i) (fun i _ ↦ W+1-i) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range, mem_Icc] at *
    omega
  · intro i hi
    simp only [mem_range, mem_Icc] at *
    omega
  · intro i hi
    simp only [mem_range] at hi
    omega
  · intro i hi
    simp only [mem_Icc] at hi
    omega
  · intro i hi
    simp only [mem_range] at hi
    simp only [show W+1-(W+1-i) = i by omega]

theorem degree_bound (h : Graded P A D n c Z) (hv : ∀ t > 0, P t v = 0)
    (h0 : P 0 v = v)
    (data : StringData A B H v W) (hK : Good K W) (hv' : v ≠ 0)
    {p : K[X]} (hp : p ≠ 0) (hz : act p Z v = 0) :
    W+1 ≤ p.natDegree := by
  by_contra! small
  have e := congrArg (P p.natDegree) hz
  unfold act at e
  rw [sum_range_succ, map_add, map_sum, map_smul, h.top hv h0, map_zero] at e
  have low : (∑ i ∈ range p.natDegree, P p.natDegree (p.coeff i • ((Z^i) v))) = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    rw [map_smul, h.above hv (by have := mem_range.mp hi; omega), smul_zero]
  rw [low, zero_add] at e
  exact smul_ne_zero (leadingCoeff_ne_zero.mpr hp)
    (pow_ne_zero data hK hv' (by omega)) e

/-- The spectral data needed for the vector v alone. Eigenvalues are
    indexed by the distinct sums, so repeated sums are counted only once. -/
def Spectral (ι : F →+* K) (Y : Finset F) (Z : End K V) (v : V) : Prop :=
  ∃ u : F → V, v = ∑ y ∈ Y, u y ∧ ∀ y ∈ Y, Z (u y) = ι y • u y

theorem Spectral.vanishes {ι : F →+* K} {Y : Finset F}
    (h : Spectral ι Y Z v) :
    act (∏ y ∈ Y, (X - C (ι y))) Z v = 0 := by
  obtain ⟨u, rfl, hu⟩ := h
  unfold act
  simp only [map_sum, Finset.smul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun y hy ↦ ?_
  change act (∏ y ∈ Y, (X - C (ι y))) Z (u y) = 0
  rw [act_eigen _ (hu y hy), eval_prod, prod_eq_zero hy (by simp), zero_smul]

theorem card_bound {ι : F →+* K} {Y : Finset F}
    (h : Graded P A D n c Z) (hv : ∀ t > 0, P t v = 0) (h0 : P 0 v = v)
    (data : StringData A B H v W) (hK : Good K W) (hv' : v ≠ 0)
    (he : Spectral ι Y Z v) :
    W+1 ≤ Y.card := by
  have deg := degree_bound h hv h0 data hK hv' (monic_prod_X_sub_C ι Y).ne_zero he.vanishes
  simpa using deg

theorem realizes_of_card {ι : F →+* K} {Y : Finset F} {x : ℕ → K}
    (h : Graded P A D n (coefs x n) Z)
    (he : Spectral ι Y Z v) (hcard : Y.card = W+1) :
    Realizes P A D v W n x := by
  have e := he.vanishes
  rw [act_monic _ (monic_prod_X_sub_C ι Y) W (by simpa)] at e
  exact ⟨Z, _, h, e⟩

/-- Implication from the equality of restricted sumset size for a field
    with the indicated spectral and geometric data. The exterior-algebra
    construction of those data remains an input. -/
theorem progression_of_card [IsAlgClosed K] [DecidableEq F]
    (ι : F →+* K) (x : ℕ → F) (hne : x 0 ≠ x 1)
    (k : ℕ) (hW : W = k*(n-k))
    (hn : 2 ≤ n) (hnW : n ≤ W) (hK : Good K W)
    (hp : ∀ t > 0, P t v = 0) (hp0 : P 0 v = v)
    (data : StringData A B H v W) (hv : v ≠ 0) (hA : A^(W+1) = 0)
    (hz : Graded P A D n (coefs (fun i ↦ ι (x i)) n) Z)
    (he : Spectral ι (sums k ((range n).image x)) Z v)
    (hmodel : ∀ a d : K, Realizes P A D v W n (fun i ↦ a + i*d))
    (tests : ∀ i : ℕ, 3 ≤ i → i ≤ n →
      Nonempty (Witness A B H (D i) v W (i-1)) ∨
      ∃ l m : V →ₗ[K] K, l ((A^(W+1-i)) v) * m (variation A (D i) v W) ≠
        m ((A^(W+1-i)) v) * l (variation A (D i) v W))
    (hcard : (sums k ((range n).image x)).card = k*(n-k)+1) :
    ∃ u w : F, w ≠ 0 ∧ (range n).image x = (range n).image (fun i ↦ u + i • w) := by
  have bound : (sums k ((range n).image x)).card = W+1 := by rw [hcard, hW]
  exact progression_of_tests ι x hne hn hnW hK hp hp0 data hv hA
    (realizes_of_card hz he bound) hmodel tests

end Restricted.Recovery
