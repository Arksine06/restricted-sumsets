module

public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
/-!
The two columns in a homogeneous component of the annihilator equation.
The operator calculations are abstract. In the paper A, B, U are the
derivation actions of J, F, and F^s, respectively. The functional L
annihilates the image of B. All powers below are powers of endomorphisms.
-/
namespace Restricted.Recovery
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- No small positive integer vanishes in the coefficient field. -/
def Good (K : Type*) [Field K] (W : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ W+1 → (j : K) ≠ 0

theorem good_of_char {p W : ℕ} [CharP K p] (hp : W+1 < p) : Good K W := by
  intro j pos le he
  have dvd := (CharP.cast_eq_zero_iff K p j).mp he
  exact (Nat.not_le_of_lt (lt_of_le_of_lt le hp)) (Nat.le_of_dvd pos dvd)

/-- The commutation law and the weight shift. -/
structure StringData (A B H : End K V) (v : V) (W : ℕ) : Prop where
  comm : ∀ x, A (B x) = B (A x) + H x
  raise : ∀ x, H (A x) = A (H x) + (2 : K) • A x
  low : B v = 0
  weight : H v = -(W : K) • v

variable {A B H U : End K V} {v : V} {W s : ℕ}

private theorem step (M : End K V) (j : ℕ) (x : V) :
    (M^(j+1)) x = M ((M^j) x) := by
  rw [pow_succ', mul_apply_eq_comp]

theorem weight_pow (h : StringData A B H v W) (j : ℕ) :
    H ((A^j) v) = (2 * (j : K) - W) • ((A^j) v) := by
  induction j with
  | zero => simpa using h.weight
  | succ j ih =>
    rw [step, h.raise, ih, map_smul, Nat.cast_succ]
    module

theorem comm_pow (h : StringData A B H v W) {x : V} {a : K}
    (hx : H x = a • x) (j : ℕ) :
    (A^(j+1)) (B x) = B ((A^(j+1)) x) +
      (((j : K)+1) * (a+j)) • ((A^j) x) := by
  induction j with
  | zero => simpa [hx] using h.comm x
  | succ j ih =>
    have e : ∀ n : ℕ, H ((A^n) x) = (a+2*(n : K)) • ((A^n) x) := by
      intro n
      induction n with
      | zero => simpa using hx
      | succ n h' =>
        rw [step, h.raise, h', map_smul, Nat.cast_succ]
        module
    rw [step A (j+1) (B x), ih, map_add, h.comm, e, map_smul,
        step A (j+1) x, step A j x, Nat.cast_succ]
    module

theorem lower (h : StringData A B H v W) (j : ℕ) :
    B ((A^(j+1)) v) = (((j : K)+1) * (W-j : K)) • ((A^j) v) := by
  have e := comm_pow h h.weight j
  rw [h.low, map_zero] at e
  rw [eq_neg_of_add_eq_zero_left e.symm]
  module

theorem pow_ne_zero (h : StringData A B H v W) (hK : Good K W)
    (hv : v ≠ 0) {j : ℕ} (hj : j ≤ W) : (A^j) v ≠ 0 := by
  induction j with
  | zero => simpa
  | succ j ih =>
    intro hz
    have e := lower h j
    rw [hz, map_zero] at e
    have cj : (j : K)+1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact hK _ (by omega) (by omega)
    have cW : (W : K)-j ≠ 0 := by
      rw [← Nat.cast_sub (by omega : j ≤ W)]
      exact hK _ (by omega) (by omega)
    exact (smul_ne_zero (mul_ne_zero cj cW) (ih (by omega))) e.symm

/-- First variation of (A + u U)^(W+1) in degree one in u, evaluated at v. -/
def variation (A U : End K V) (v : V) (W : ℕ) : V :=
  ∑ j ∈ Finset.range (W+1), (A^j) (U ((A^(W-j)) v))

variable {L : V →ₗ[K] K}

/-- Lower from the top using j as the distance from the top. This includes j=W. -/
theorem lower_rev (h : StringData A B H v W) {j : ℕ} (hj : j ≤ W) :
    B ((A^(W-j)) v) =
    (((j : K) + 1) * (W-j : K)) • ((A^(W-(j+1))) v) := by
  rcases hj.eq_or_lt with rfl | hj'
  · simpa using h.low
  · let i := W - (j+1)
    have e : W - j = i + 1 := by omega
    rw [e, lower h i]
    have ci : (i : K) = W - ((j : K) + 1) := by
      rw [← Nat.cast_succ, ← Nat.cast_sub (by omega : j+1 ≤ W)]
    rw [ci]
    change _ • ((A^i) v) = _ • ((A^i) v)
    congr 1
    ring

/-- The shift relation gives a telescoping identity without binomial division. -/
theorem recurrence (h : StringData A B H v W) (hK : Good K W)
    (hUB : ∀ x, U (B x) = B (U x))
    (hHU : ∀ x, H (U x) = U (H x) - (2 * (s : K)) • U x)
    (hL : ∀ x, L (B x) = 0) {j : ℕ} (hj : j ≤ W) :
    (W-j : K) * L ((A^(j+1)) (U ((A^(W-(j+1))) v))) =
    (W - 2*(s : K) - j) * L ((A^j) (U ((A^(W-j)) v))) := by
  have hw : H (U ((A^(W-j)) v)) =
      ((W : K) - 2*j - 2*s) • U ((A^(W-j)) v) := by
    rw [hHU, weight_pow h, Nat.cast_sub hj, map_smul]
    module
  have eq := congrArg L (comm_pow h hw j)
  rw [← hUB, lower_rev h hj, map_smul, map_smul, map_smul, smul_eq_mul,
      map_add, hL, zero_add, map_smul, smul_eq_mul] at eq
  have cj : (j : K)+1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact hK _ (by omega) (by omega)
  apply mul_left_cancel₀ cj
  linear_combination eq

theorem telescoping (h : StringData A B H v W) (hK : Good K W)
    (hUB : ∀ x, U (B x) = B (U x))
    (hHU : ∀ x, H (U x) = U (H x) - (2 * (s : K)) • U x)
    (hL : ∀ x, L (B x) = 0) :
    (2*(s : K)+1) * L (variation A U v W) = (W+1 : K) * L (U ((A^W) v)) := by
  let t := fun j : ℕ ↦ L ((A^j) (U ((A^(W-j)) v)))
  let f := fun j : ℕ ↦ ((W : K) + 1 - j) * t j
  unfold variation
  rw [map_sum, Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range (W+1), (f j - f (j+1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have le := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have eq := recurrence h hK hUB hHU hL le
      change (W-j : K) * t (j+1) = (W-2*(s : K)-j) * t j at eq
      change (2*(s : K)+1)*t j = f j - f (j+1)
      dsimp only [f]
      rw [Nat.cast_succ]
      linear_combination eq
    _ = _ := by rw [Finset.sum_range_sub']; simp [f, t]

/-- Variations on commutators telescope. -/
theorem variation_comm (A N : End K V) (v : V) (W : ℕ) :
    variation A (A*N - N*A) v W =
      (A^(W+1)) (N v) - N ((A^(W+1)) v) := by
  let f := fun j : ℕ ↦ (A^j) (N ((A^(W+1-j)) v))
  calc
    _ = ∑ j ∈ Finset.range (W+1), (f (j+1) - f j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have le := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      dsimp only [f]
      rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_sub,
        Nat.succ_sub_succ_eq_sub, Nat.succ_sub le, step A (W-j) v, pow_succ A j,
        mul_apply_eq_comp]
    _ = _ := by rw [Finset.sum_range_sub]; simp [f]

theorem variation_congr {C N : End K V} {r : K}
    (hu : U = r • C + (A*N - N*A)) (hA : A^(W+1) = 0) :
    variation A U v W = r • variation A C v W := by
  have e : variation A U v W =
      r • variation A C v W + variation A (A*N - N*A) v W := by
    unfold variation
    rw [hu, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  rw [e, variation_comm, hA]
  simp

/-- A functional separating the shifted top vector also separates the
    variation from every earlier member of the raising string. -/
theorem separates (h : StringData A B H v W) (hK : Good K W)
    (hUB : ∀ x, U (B x) = B (U x))
    (hHU : ∀ x, H (U x) = U (H x) - (2 * (s : K)) • U x)
    (hL : ∀ x, L (B x) = 0) (hTop : L (U ((A^W) v)) ≠ 0)
    {C N : End K V} {r : K}
    (hu : U = r • C + (A*N - N*A)) (hA : A^(W+1) = 0)
    {j : ℕ} (hj : j < W) :
    L ((A^j) v) = 0 ∧ L (variation A C v W) ≠ 0 := by
  constructor
  · have e := hL ((A^(j+1)) v)
    rw [lower h, map_smul, smul_eq_mul] at e
    have cj : (j : K)+1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact hK _ (by omega) (by omega)
    have cW : (W : K)-j ≠ 0 := by
      rw [← Nat.cast_sub hj.le]
      exact hK _ (by omega) (by omega)
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero cj cW)
  · intro hz
    have e := telescoping h hK hUB hHU hL
    rw [variation_congr hu hA, map_smul, hz, smul_zero, mul_zero] at e
    have cW : (W : K)+1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact hK _ (by omega) le_rfl
    exact (mul_ne_zero cW hTop) e.symm

/-- Concrete coefficient form of linear independence of the new columns. -/
def Independent (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (x y : V) : Prop :=
  ∀ b c : K, b • x + c • y = 0 → b = 0 ∧ c = 0

theorem columns (h : StringData A B H v W) (hK : Good K W) (hv : v ≠ 0)
    (hUB : ∀ x, U (B x) = B (U x))
    (hHU : ∀ x, H (U x) = U (H x) - (2 * (s : K)) • U x)
    (hL : ∀ x, L (B x) = 0) (hTop : L (U ((A^W) v)) ≠ 0)
    {C N : End K V} {r : K}
    (hu : U = r • C + (A*N - N*A)) (hA : A^(W+1) = 0)
    {j : ℕ} (hj : j < W) :
    Independent K ((A^j) v) (variation A C v W) := by
  obtain ⟨hx, hy⟩ := separates h hK hUB hHU hL hTop hu hA hj
  intro b c eq
  have e := congrArg L eq
  rw [map_add, map_smul, map_smul, hx, smul_zero, zero_add, smul_eq_mul, map_zero] at e
  have hc := (mul_eq_zero.mp e).resolve_right hy
  rw [hc, zero_smul, add_zero] at eq
  exact ⟨(smul_eq_zero.mp eq).resolve_right (pow_ne_zero h hK hv hj.le), hc⟩

/-! ## Degree projections and recovery from two annihilator equations -/

/-- Projected action of a shift A corrected by operators C i of degree
    1 - i. P t extracts degree t. In applications Z = A + ∑ c i • C i. -/
def Graded (P : ℤ → End K V) (A : End K V) (C : ℕ → End K V)
    (n : ℕ) (c : ℕ → K) (Z : End K V) : Prop :=
  ∀ t : ℤ, ∀ x, P t (Z x) = A (P (t-1) x) +
      ∑ i ∈ Finset.Icc 1 n, c i • C i (P (t-1+i) x)

variable {P : ℤ → End K V} {Z Z' : End K V} {C : ℕ → End K V}
    {n d : ℕ} {c c' b b' : ℕ → K}

theorem graded_of_shift
    (ha : ∀ t : ℤ, ∀ x, P t (A x) = A (P (t-1) x))
    (hc : ∀ i ∈ Finset.Icc 1 n, ∀ t : ℤ, ∀ x, P t (C i x) = C i (P (t-1+i) x))
    (hz : ∀ x, Z x = A x + ∑ i ∈ Finset.Icc 1 n, c i • C i x) :
    Graded P A C n c Z := by
  intro t x
  rw [hz, map_add, ha, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by rw [map_smul, hc i hi]

theorem Graded.above (h : Graded P A C n c Z) (hv : ∀ t > 0, P t v = 0)
    {j : ℕ} {t : ℤ} (ht : (j : ℤ) < t) :
    P t ((Z^j) v) = 0 := by
  induction j generalizing t with
  | zero => simpa using hv t (by omega)
  | succ j ih =>
    rw [step, h t, ih (by omega), map_zero, zero_add]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have := Finset.mem_Icc.mp hi
    rw [ih (by omega), map_zero, smul_zero]

theorem Graded.top (h : Graded P A C n c Z)
    (hv : ∀ t > 0, P t v = 0) (h0 : P 0 v = v) (j : ℕ) :
    P j ((Z^j) v) = (A^j) v := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [step, h, step, show (j.succ : ℤ)-1 = j by omega, ih]
    suffices (∑ i ∈ Finset.Icc 1 n, c i • C i (P (j+i : ℤ) ((Z^j) v))) = 0 by
      rw [this, add_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have := Finset.mem_Icc.mp hi
    rw [h.above hv (by omega), map_zero, smul_zero]

/-- At any loss strictly less than d, c d and the later coefficients
    have no effect on a power of the operator. -/
theorem Graded.agree (h : Graded P A C n c Z) (h' : Graded P A C n c' Z')
    (hv : ∀ t > 0, P t v = 0) (hc : ∀ i : ℕ, 1 ≤ i → i < d → c i = c' i)
    {j : ℕ} {t : ℤ} (ht : (j : ℤ) - d < t) :
    P t ((Z^j) v) = P t ((Z'^j) v) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [step, step Z', h t, h' t, ih (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    by_cases hl : i < d
    · rw [hc i hi'.1 hl, ih (by omega)]
    · rw [h.above hv (by omega), h'.above hv (by omega)]
      simp

theorem Graded.diff_step (h : Graded P A C n c Z) (h' : Graded P A C n c' Z')
    (hv : ∀ t > 0, P t v = 0) (h0 : P 0 v = v)
    (hd : 1 ≤ d) (hdn : d ≤ n) (hc : ∀ i : ℕ, 1 ≤ i → i < d → c i = c' i)
    (j : ℕ) :
    P (j.succ-d : ℤ) ((Z^(j+1)) v) - P (j.succ-d : ℤ) ((Z'^(j+1)) v) =
      A (P (j-d : ℤ) ((Z^j) v) - P (j-d : ℤ) ((Z'^j) v)) +
      (c d - c' d) • C d ((A^j) v) := by
  rw [step, step Z', h, h', show (j.succ : ℤ)-d-1 = j-d by omega,
      add_sub_add_comm, ← Finset.sum_sub_distrib, map_sub]
  congr 1
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_Icc.mpr ⟨hd, hdn⟩)]
  · rw [sub_add_cancel, h.top hv h0, h'.top hv h0, sub_smul]
  · intro i hi hneq
    have hi' := Finset.mem_Icc.mp hi
    rcases lt_or_gt_of_ne hneq with hl | hl
    · rw [hc i hi'.1 hl, h.agree h' hv hc (by omega), sub_self]
    · rw [h.above hv (by omega), h'.above hv (by omega)]
      simp

theorem variation_step (A D : End K V) (v : V) (j : ℕ) :
    variation A D v (j+1) =
      A (variation A D v j) + D ((A^(j+1)) v) := by
  unfold variation
  rw [Finset.sum_range_succ', map_sum]
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_zero, one_apply_eq_self,
    step A]

theorem Graded.diff (h : Graded P A C n c Z) (h' : Graded P A C n c' Z')
    (hv : ∀ t > 0, P t v = 0) (h0 : P 0 v = v)
    (hd : 1 ≤ d) (hdn : d ≤ n) (hc : ∀ i : ℕ, 1 ≤ i → i < d → c i = c' i)
    (j : ℕ) :
    P (j.succ-d : ℤ) ((Z^(j+1)) v) - P (j.succ-d : ℤ) ((Z'^(j+1)) v) =
      (c d - c' d) • variation A (C d) v j := by
  induction j with
  | zero =>
    rw [h.diff_step h' hv h0 hd hdn hc]
    simp [variation]
  | succ j ih =>
    rw [h.diff_step h' hv h0 hd hdn hc, ih, map_smul, variation_step, smul_add]

/-- Evaluate a monic polynomial of degree W+1 with coefficients b 1, ..., b (W+1). -/
def evalMonic (Z : End K V) (b : ℕ → K) (v : V) (W : ℕ) : V :=
  (Z^(W+1)) v + ∑ i ∈ Finset.Icc 1 (W+1), b i • ((Z^(W+1-i)) v)

/-- At the first potentially different index the two new coefficients
    appear linearly. No condition on later coefficients is needed. -/
theorem new_columns (h : Graded P A C n c Z) (h' : Graded P A C n c' Z')
    (hv : ∀ t > 0, P t v = 0) (h0 : P 0 v = v)
    (hd : 1 ≤ d) (hdn : d ≤ n) (hn : n ≤ W+1)
    (hc : ∀ i : ℕ, 1 ≤ i → i < d → c i = c' i)
    (hb : ∀ i : ℕ, 1 ≤ i → i < d → b i = b' i)
    (hz : evalMonic Z b v W = 0) (hz' : evalMonic Z' b' v W = 0) :
    (b d - b' d) • ((A^(W+1-d)) v) + (c d - c' d) • variation A (C d) v W = 0 := by
  let t : ℤ := (W.succ : ℤ) - d
  have e : P t (evalMonic Z b v W) - P t (evalMonic Z' b' v W) = 0 := by
    rw [hz, hz', sub_self]
  unfold evalMonic at e
  rw [map_add, map_add, map_sum, map_sum, add_sub_add_comm, ← Finset.sum_sub_distrib,
    h.diff h' hv h0 hd hdn hc W] at e
  have hdW := hdn.trans hn
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_Icc.mpr ⟨hd, hdW⟩)] at e
  · have et : t = (↑(W+1-d : ℕ) : ℤ) := by dsimp [t]; omega
    rw [map_smul, map_smul, et, h.top hv h0, h'.top hv h0, ← sub_smul, add_comm] at e
    exact e
  · intro i hi hneq
    have hi' := Finset.mem_Icc.mp hi
    rw [map_smul, map_smul]
    rcases lt_or_gt_of_ne hneq with hl | hl
    · rw [hb i hi'.1 hl, h.agree h' hv hc (by dsimp [t]; omega), sub_self]
    · rw [h.above hv (by dsimp [t]; omega), h'.above hv (by dsimp [t]; omega)]
      simp

/-- Equality of the first two set coefficients, together with two monic
    annihilator equations, determines all n set coefficients. The geometric
    input still required is independence of the displayed pairs for d ≥ 3. -/
theorem recover (h : Graded P A C n c Z) (h' : Graded P A C n c' Z')
    (hv : ∀ t > 0, P t v = 0) (h0 : P 0 v = v) (hn : n ≤ W+1)
    (hz : evalMonic Z b v W = 0) (hz' : evalMonic Z' b' v W = 0)
    (hc : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → c i = c' i)
    (ha : ∀ j : ℕ, j ≤ W → (A^j) v ≠ 0)
    (hi : ∀ i : ℕ, 3 ≤ i → i ≤ n →
      Independent K ((A^(W+1-i)) v) (variation A (C i) v W)) :
    ∀ i : ℕ, 1 ≤ i → i ≤ n → c i = c' i ∧ b i = b' i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro h1 h2
    have e := new_columns h h' hv h0 h1 h2 hn
      (fun j hj lt ↦ (ih j lt hj (by omega)).1)
      (fun j hj lt ↦ (ih j lt hj (by omega)).2) hz hz'
    by_cases hsmall : i ≤ 2
    · have eq := hc i h1 hsmall
      rw [eq, sub_self, zero_smul, add_zero] at e
      exact ⟨eq, sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right (ha _ (by omega)))⟩
    · obtain ⟨eb, ec⟩ := hi i (by omega) h2 _ _ e
      exact ⟨sub_eq_zero.mp ec, sub_eq_zero.mp eb⟩

/-! ## Adjacent matrix units and a combined recovery criterion -/

/-- Operators differing by a commutator with A. -/
def Related (A D E : End K V) : Prop := ∃ N, D = E + (A*N - N*A)

theorem Related.refl (A D : End K V) : Related A D D := by
  exact ⟨0, by simp⟩

theorem Related.trans {D E F : End K V} (h : Related A D E) (g : Related A E F) :
    Related A D F := by
  obtain ⟨N, e⟩ := h
  obtain ⟨M, f⟩ := g
  refine ⟨N+M, ?_⟩
  rw [e, f, mul_add, add_mul]
  abel

theorem Related.add {D E D' E' : End K V} (h : Related A D E) (g : Related A D' E') :
    Related A (D+D') (E+E') := by
  obtain ⟨N, e⟩ := h
  obtain ⟨M, f⟩ := g
  refine ⟨N+M, ?_⟩
  rw [e, f, mul_add, add_mul]
  abel

theorem Related.scale {D E : End K V} (h : Related A D E) (z : K) :
    Related A (z • D) (z • E) := by
  obtain ⟨N, e⟩ := h
  refine ⟨z • N, ?_⟩
  rw [e, smul_add, smul_sub, mul_smul_comm, smul_mul_assoc]

/-- List the matrix units from the last column toward the first.
    Adjacent differences being commutators suffices. -/
theorem diagonal {D : ℕ → End K V} {m : ℕ}
    (h : ∀ i : ℕ, i < m → Related A (D (i+1)) (D i)) (f : ℕ → K) :
    Related A (∑ i ∈ Finset.range (m+1), f i • D i)
      ((∑ i ∈ Finset.range (m+1), f i) • D 0) := by
  have all : ∀ i : ℕ, i ≤ m → Related A (D i) (D 0) := by
    intro i
    induction i with
    | zero => exact fun _ ↦ Related.refl _ _
    | succ i ih => intro hi; exact (h i hi).trans (ih (by omega))
  have aux (t : ℕ) (ht : t ≤ m+1) :
      Related A (∑ i ∈ Finset.range t, f i • D i)
        ((∑ i ∈ Finset.range t, f i) • D 0) := by
    induction t with
    | zero => simpa using Related.refl A (0 : End K V)
    | succ t ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_smul]
      exact (ih (by omega)).add ((all t (by omega)).scale (f t))
  exact aux _ le_rfl

/-- A witness for separation in the low-degree quotient. The functional
    only needs to annihilate im B and detect the shifted top vector.
    No nonvanishing condition on the sum of the diagonal weights is imposed. -/
structure Witness (A B H D : End K V) (v : V) (W s : ℕ) where
  U : End K V
  L : V →ₗ[K] K
  units : ℕ → End K V
  coeff : ℕ → K
  last : ℕ
  head : units 0 = D
  adjacent : ∀ i : ℕ, i < last → Related A (units (i+1)) (units i)
  decomp : U = ∑ i ∈ Finset.range (last+1), coeff i • units i
  commute : ∀ x, U (B x) = B (U x)
  shift : ∀ x, H (U x) = U (H x) - (2 * (s : K)) • U x
  vanishes : ∀ x, L (B x) = 0
  detects : L (U ((A^W) v)) ≠ 0

theorem Witness.independent {D : End K V}
    (w : Witness A B H D v W s)
    (data : StringData A B H v W) (hK : Good K W)
    (hv : v ≠ 0) (hA : A^(W+1) = 0) {j : ℕ} (hj : j < W) :
    Independent K ((A^j) v) (variation A D v W) := by
  obtain ⟨N, e⟩ := diagonal w.adjacent w.coeff
  rw [w.head, ← w.decomp] at e
  exact columns data hK hv w.commute w.shift w.vanishes w.detects e hA hj

/-- Combined recovery, using either the low-degree method or a separate
    two-column test for each degree (the paper's small rectangles). -/
theorem recover_of_tests (h : Graded P A C n c Z) (h' : Graded P A C n c' Z')
    (hv : ∀ t > 0, P t v = 0) (h0 : P 0 v = v) (hn : n ≤ W+1)
    (hz : evalMonic Z b v W = 0) (hz' : evalMonic Z' b' v W = 0)
    (hc : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → c i = c' i)
    (data : StringData A B H v W) (hK : Good K W)
    (hv' : v ≠ 0) (hA : A^(W+1) = 0)
    (tests : ∀ i : ℕ, 3 ≤ i → i ≤ n →
      Nonempty (Witness A B H (C i) v W (i-1)) ∨
      ∃ l m : V →ₗ[K] K, l ((A^(W+1-i)) v) * m (variation A (C i) v W) ≠
        m ((A^(W+1-i)) v) * l (variation A (C i) v W)) :
    ∀ i : ℕ, 1 ≤ i → i ≤ n → c i = c' i ∧ b i = b' i := by
  refine recover h h' hv h0 hn hz hz' hc (fun _ hj ↦ pow_ne_zero data hK hv' hj) ?_
  intro i hi hin
  rcases tests i hi hin with ⟨w⟩ | ⟨l, m, hm⟩
  · obtain ⟨D⟩ := w
    exact D.independent data hK hv' hA (by omega)
  · let x := (A^(W+1-i)) v
    let y := variation A (C i) v W
    intro b₁ c₁ e
    have le : b₁ * l x + c₁ * l y = 0 := by
      simpa only [map_add, map_smul, smul_eq_mul, map_zero] using congrArg l e
    have me : b₁ * m x + c₁ * m y = 0 := by
      simpa only [map_add, map_smul, smul_eq_mul, map_zero] using congrArg m e
    have hnz : l x * m y - m x * l y ≠ 0 := sub_ne_zero.mpr hm
    constructor
    · apply mul_left_cancel₀ hnz
      rw [mul_zero]
      linear_combination m y * le - l y * me
    · apply mul_left_cancel₀ hnz
      rw [mul_zero]
      linear_combination l x * me - m x * le

end Restricted.Recovery
