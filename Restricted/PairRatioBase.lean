module

public import Restricted.PairEntryPascal
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section
/-! Scalar comparisons for the two-summand inverse problem.
Coordinates may be reversed or diagonal. No division by the difference
of the two indices occurs. -/

namespace Restricted.PairEntry.Ratio
noncomputable section

variable {K : Type*} [Field K] {n d q : ℕ}

/-- Three rows suffice in each range. The recurrence is written without
denominators, so the same equations apply when a chosen row is zero. -/
structure System (K : Type*) [Field K] (n d : ℕ) where
  val : ℕ → K
  C : K
  nz : ∀ p, p+d ≤ 2*n-2 → val p ≠ 0
  step : ∀ i j : ℕ, i+1 = j → j+d ≤ 2*n-2 →
    (j : K) * val i = ((j : K)+d) * val j
  row : ∀ i j u : ℕ, i < n → j < n → i+d+1 = n+u → j+u+1 = n →
    ((d : K)-u) * val j - (u : K)*val i - ((d : K)-2*u)*C = 0

theorem char_bound (hq : q.Prime) (hn : 5 ≤ n) (hchar : 2*(n-2)+1 < q) :
    2*n-2 < q := by
  obtain ⟨a,ha⟩ := hq.odd_of_ne_two (by omega)
  omega

theorem nz (K : Type*) [Field K] (q : ℕ) [CharP K q] (p : ℕ) (hp : 0 < p)
    (hpq : p < q) : (p : K) ≠ 0 :=
  fun h => Nat.not_le.mpr hpq (Nat.le_of_dvd hp ((CharP.cast_eq_zero_iff K q p).mp h))

def value (Z : K) (d i : ℕ) : K :=
  Z * (i.factorial : K) / ((i+d).factorial : K)

theorem value_step {i j : ℕ} (Z : K) [CharP K q] (hij : i+1 = j) (hq : j+d < q) :
    (j : K) * value Z d i = ((j : K) + d) * value Z d j := by
  subst j
  have hfac := factorial_unit K (show i+d < q by omega)
  have hn : (i : K)+1 + d ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using nz K q (i+1+d) (by omega) hq
  unfold value
  rw [show i+1+d = i+d+1 by omega,Nat.factorial_succ,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_succ,Nat.cast_succ,Nat.cast_add,
    show (i : K)+d+1 = i+1+d by ring]
  field_simp

theorem row_eq [CharP K q] {i j t m u : ℕ} (a b : K)
    (hi : i+d < q) (hj : j+d < q) (hu : i+d+1 = n+u) (hv : j+u+1 = n)
    (he : a * H K t i j = b * (H K m (i+d) j + H K m i (j+d))) :
    ((d : K)-u) * value (b*2*(m.factorial : K)) d j -
    (u : K) * value (b*2*(m.factorial : K)) d i -
    ((d : K)-2*u) * (a*(t.factorial : K)) = 0 := by
  have hi₀ := factorial_unit K (show i < q by omega)
  have hj₀ := factorial_unit K (show j < q by omega)
  have hi₁ := factorial_unit K hi
  have hj₁ := factorial_unit K hj
  have hdiff : (j : K) - i = d - 2*(u : K) := by
    have hnat : j+2*u = d+i := by omega
    have hcast := congrArg (fun x : ℕ => (x : K)) hnat
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hcast
    linear_combination hcast
  have x := H_scale K t (show i < q by omega) (show j < q by omega)
  have y₁ : H K m (i+d) j * ((i.factorial : K) * (j.factorial : K)) =
      (m.factorial : K)*((j : K)-i-d) * (i.factorial : K) / ((i+d).factorial : K) := by
    unfold H
    rw [Nat.cast_add,← sub_sub]
    field_simp
  have y₂ : H K m i (j+d) * ((i.factorial : K) * (j.factorial : K)) =
      (m.factorial : K)*((j : K)-i+d) * (j.factorial : K) / ((j+d).factorial : K) := by
    unfold H
    rw [Nat.cast_add,add_sub_right_comm]
    field_simp
  have e := congrArg (fun z : K => z * ((i.factorial : K) * (j.factorial : K))) he
  rw [mul_assoc a,mul_assoc b,add_mul,x,y₁,y₂,hdiff] at e
  unfold value
  linear_combination -e

/-- Any proportionality with nonzero multiplier on the second column
would give a system of scalar equations. -/
def of_rows [CharP K q] (hn : 5 ≤ n) (hq : 2*n-2 < q) (hd : d ≤ n)
    (a b : K) (hb : b ≠ 0)
    (h : ∀ i j : ℕ, i < n → j < n → i+j+d = 2*n-2 →
      a * H K (2*(n-2)-(d-1)) i j =
        b * (H K (2*(n-2)+1) (i+d) j + H K (2*(n-2)+1) i (j+d))) :
    System K n d where
  val := value (b*2*((2*(n-2)+1).factorial : K)) d
  C := a * ((2*(n-2)-(d-1)).factorial : K)
  nz p hp := by
    have h₂ : (2 : K) ≠ 0 := by simpa using nz K q 2 (by decide) (by omega)
    unfold value
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb h₂)
      (factorial_unit K (q := q) (by omega))) (factorial_unit K (q := q) (by omega))) (factorial_unit K (q := q) (by omega))
  step i j he hj := value_step _ he (lt_of_le_of_lt hj hq)
  row i j u hi hj hu hv := row_eq (q := q) a b (by omega) (by omega) hu hv
    (h i j hi hj (by omega))

end
end Restricted.PairEntry.Ratio
