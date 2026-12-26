module

public import Restricted.Recovery
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
/-!
Matching the first two coefficients with an arithmetic-progression model,
recovering the entire root polynomial, and descending the progression.
Use the model a + i*d; a is its first term. No division is made by d.
-/
namespace Restricted.Recovery
open Polynomial Finset Module
variable {K F : Type*} [Field K] [Field F] {n W : ℕ}

/-- The unordered root polynomial of the n listed terms. -/
noncomputable def rootsPoly (x : ℕ → K) (n : ℕ) : K[X] :=
  ∏ i ∈ range n, (X - C (x i))

/-- Sign convention P(X) = X^n - ∑ cᵢ X^(n-i). -/
noncomputable def coefs (x : ℕ → K) (n i : ℕ) : K :=
  - (rootsPoly x n).coeff (n-i)

theorem coef_one (x : ℕ → K) (hn : 1 ≤ n) :
    coefs x n 1 = ∑ i ∈ range n, x i := by
  have h := prod_X_sub_C_coeff_card_pred (range n) x (by simpa)
  simpa [coefs, rootsPoly] using congrArg Neg.neg h

theorem coef_two (x : ℕ → K) (hn : 2 ≤ n) :
    2 * coefs x n 2 = (∑ i ∈ range n, (x i)^2) - (∑ i ∈ range n, x i)^2 := by
  induction n, hn using Nat.le_induction with
  | base => simp [coefs, rootsPoly, Finset.sum_range_succ, Finset.prod_range_succ]; ring
  | succ n hn ih =>
    have e : coefs x (n+1) 2 = coefs x n 2 - coefs x n 1 * x n := by
      unfold coefs rootsPoly
      rw [prod_range_succ, mul_sub, coeff_sub, coeff_mul_C]
      rw [show n + 1 - 2 = n - 1 by omega]
      have step (p : K[X]) : (p * X).coeff (n-1) = p.coeff (n-2) := by
        rw [show n-1 = n-2+1 by omega, coeff_mul_X]
      rw [step]
      ring
    rw [sum_range_succ, sum_range_succ, e, coef_one x (by omega)]
    linear_combination ih

theorem sum_ap (a d : K) (n : ℕ) :
    2 * (∑ i ∈ range n, (a + i * d)) = 2*n*a + n*((n : K)-1)*d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linear_combination ih

theorem sum_sq_ap (a d : K) (n : ℕ) :
    6 * (∑ i ∈ range n, (a + i * d)^2) =
      6*n*a^2 + 6*n*((n : K)-1)*a*d + n*((n : K)-1)*(2*n-1)*d^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linear_combination ih

theorem variance_ap (a d : K) (n : ℕ) :
    12 * (n * (∑ i ∈ range n, (a+i*d)^2) - (∑ i ∈ range n, (a+i*d))^2) =
      (n : K)^2 * (n^2-1 : K) * d^2 := by
  linear_combination 2 * (n : K) * sum_sq_ap a d n -
    3 * (2 * (∑ i ∈ range n, (a+i*d)) + 2*n*a + n*((n : K)-1)*d) * sum_ap a d n

/-- Choose a model over the algebraic closure even when the variance vanishes. -/
theorem model [IsAlgClosed K] (x : ℕ → K)
    (hn : 2 ≤ n) (hnW : n ≤ W) (hK : Good K W) :
    ∃ a d : K, ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
      coefs x n i = coefs (fun j ↦ a + j*d) n i := by
  have two : (2 : K) ≠ 0 := by simpa using hK 2 (by omega) (by omega)
  have three : (3 : K) ≠ 0 := by simpa using hK 3 (by omega) (by omega)
  have tw : (12 : K) ≠ 0 := by
    rw [show (12 : K) = 2*2*3 by ring]
    exact mul_ne_zero (mul_ne_zero two two) three
  have cn := hK n (by omega) (by omega)
  have cp : (n : K)+1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact hK _ (by omega) (by omega)
  have cm : (n : K)-1 ≠ 0 := by
    rw [← Nat.cast_one (R:=K), ← Nat.cast_sub (by omega : 1 ≤ n)]
    exact hK _ (by omega) (by omega)
  have cd : (n : K)^2 * (n^2-1 : K) ≠ 0 := by
    rw [show (n^2-1 : K) = ((n : K)+1)*(n-1 : K) by ring]
    exact mul_ne_zero (_root_.pow_ne_zero _ cn) (mul_ne_zero cp cm)
  let S := ∑ i ∈ range n, x i
  let T := ∑ i ∈ range n, (x i)^2
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq
    (12 * (n*T - S^2) / ((n : K)^2 * (n^2-1 : K))) (n := 2) (by decide)
  let a := (2*S - n*((n : K)-1)*d) / (2*n)
  have ha : a * (2*n) = 2*S - n*((n : K)-1)*d := div_mul_cancel₀ _ (mul_ne_zero two cn)
  have sm : (∑ i ∈ range n, (a+i*d)) = S := by
    apply mul_left_cancel₀ two
    linear_combination sum_ap a d n + ha
  have sq : (∑ i ∈ range n, (a+i*d)^2) = T := by
    have ve := variance_ap a d n
    rw [sm, hd, mul_div_cancel₀ _ cd] at ve
    apply mul_left_cancel₀ (mul_ne_zero tw cn)
    linear_combination ve
  refine ⟨a,d,?_⟩
  intro i lo hi
  rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
  · rw [coef_one x (by omega), coef_one _ (by omega), sm]
  · apply mul_left_cancel₀ two
    rw [coef_two x hn, coef_two _ hn, sm, sq]

theorem same_poly {x y : ℕ → K}
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ n → coefs x n i = coefs y n i) :
    rootsPoly x n = rootsPoly y n := by
  have deg (z : ℕ → K) : (rootsPoly z n).natDegree = n := by simp [rootsPoly]
  have top (z : ℕ → K) : (rootsPoly z n).coeff n = 1 := by
    have e := (monic_prod_X_sub_C z (range n)).coeff_natDegree
    simpa [rootsPoly] using e
  ext i
  rcases lt_trichotomy i n with lt | rfl | gt
  · have e := neg_injective (h (n-i) (by omega) (by omega))
    rw [show n - (n-i) = i by omega] at e
    exact e
  · rw [top, top]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [deg]; exact gt),
        coeff_eq_zero_of_natDegree_lt (by rw [deg]; exact gt)]

theorem vanishes_iff (x : ℕ → K) (t : K) :
    eval t (rootsPoly x n) = 0 ↔ ∃ i < n, t = x i := by
  unfold rootsPoly
  rw [eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- Descend a progression over an extension to one in the original field. -/
theorem descend [DecidableEq F] (ι : F →+* K) (x : ℕ → F) (hn : 2 ≤ n)
    (hne : x 0 ≠ x 1) (a d : K)
    (h : rootsPoly (fun i ↦ ι (x i)) n = rootsPoly (fun i ↦ a + i*d) n) :
    ∃ u w : F, w ≠ 0 ∧ (range n).image x = (range n).image (fun i ↦ u + i • w) := by
  have roots (t : K) :
      (∃ i < n, t = ι (x i)) ↔ (∃ i < n, t = a+i*d) := by
    rw [← vanishes_iff (fun i ↦ ι (x i)), ← vanishes_iff (fun i ↦ a+i*d), h]
  obtain ⟨j, _, hj⟩ := (roots a).mpr ⟨0, by omega, by simp⟩
  obtain ⟨k, _, hk⟩ := (roots (a+d)).mpr ⟨1, by omega, by simp⟩
  let w := x k - x j
  have hw : ι w = d := by rw [show w = x k - x j from rfl, map_sub, ← hj, ← hk]; ring
  have clean (i : ℕ) : ι (x j + i • w) = a+i*d := by
    rw [map_add, map_nsmul, hw, ← hj, nsmul_eq_mul]
  refine ⟨x j, w, ?_, ?_⟩
  · intro hw0
    rw [hw0, map_zero] at hw
    obtain ⟨i, _, hi⟩ := (roots (ι (x 0))).mp ⟨0, by omega, rfl⟩
    obtain ⟨l, _, hl⟩ := (roots (ι (x 1))).mp ⟨1, by omega, rfl⟩
    apply hne
    apply ι.injective
    rw [hi, hl, ← hw, mul_zero, mul_zero]
  · ext z
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨l, hl, el⟩ := (roots (ι (x i))).mp ⟨i, hi, rfl⟩
      exact ⟨l, hl, ι.injective ((clean l).trans el.symm)⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨l, hl, el⟩ := (roots (ι (x j + i • w))).mpr ⟨i, hi, clean i⟩
      exact ⟨l, hl, ι.injective el.symm⟩

variable {V : Type*} [AddCommGroup V] [Module K V]
    {P : ℤ → End K V} {A B H : End K V} {D : ℕ → End K V} {v : V}

/-- The monic annihilator equation in a representation with fixed leading
    and wraparound operators. The coefficients of the set polynomial have
    already been fixed by x. -/
def Realizes (P : ℤ → End K V) (A : End K V) (D : ℕ → End K V)
    (v : V) (W n : ℕ) (x : ℕ → K) : Prop :=
  ∃ Z : End K V, ∃ b : ℕ → K,
    Graded P A D n (coefs x n) Z ∧ evalMonic Z b v W = 0

/-- Conditional inverse theorem for the operator method. One must supply
    the two representation-theoretic realizations, the shift relations,
    and the indicated geometric witnesses or nonzero minors. The model
    parameters, both leading coefficients, the coefficient induction,
    the root argument and descent are proved here. -/
theorem progression_of_tests [IsAlgClosed K] [DecidableEq F]
    (ι : F →+* K) (x : ℕ → F) (hne : x 0 ≠ x 1)
    (hn : 2 ≤ n) (hnW : n ≤ W) (hK : Good K W)
    (hp : ∀ t > 0, P t v = 0) (hp0 : P 0 v = v)
    (data : StringData A B H v W) (hv : v ≠ 0) (hA : A^(W+1) = 0)
    (hx : Realizes P A D v W n (fun i ↦ ι (x i)))
    (hmodel : ∀ a d : K, Realizes P A D v W n (fun i ↦ a + i*d))
    (tests : ∀ i : ℕ, 3 ≤ i → i ≤ n →
      Nonempty (Witness A B H (D i) v W (i-1)) ∨
      ∃ l m : V →ₗ[K] K, l ((A^(W+1-i)) v) * m (variation A (D i) v W) ≠
        m ((A^(W+1-i)) v) * l (variation A (D i) v W)) :
    ∃ u w : F, w ≠ 0 ∧ (range n).image x = (range n).image (fun i ↦ u + i • w) := by
  obtain ⟨a,d,hc⟩ := model (fun i ↦ ι (x i)) hn hnW hK
  obtain ⟨Z,b,hz,he⟩ := hx
  obtain ⟨Y,b',hy,he'⟩ := hmodel a d
  have h := recover_of_tests hz hy hp hp0 (by omega) he he' hc data hK hv hA tests
  exact descend ι x hn hne a d (same_poly (fun i hi hn' ↦ (h i hi hn').1))

end Restricted.Recovery
