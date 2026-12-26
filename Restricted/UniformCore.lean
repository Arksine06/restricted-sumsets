module

public import Restricted.Duals
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
/-!
Factorial-weighted coefficients of translation-invariant alternating
polynomials. Coordinates increase one at a time. The coefficient identities
are proved directly on functions on tuples.
-/
noncomputable section
namespace Restricted.Uniform
open Finset Equiv

variable {n : ℕ} {K : Type*} [Field K]

/-- Factorial-weighted coefficients on ordered tuples. -/
abbrev Coeff (K : Type*) (n : ℕ) := (Fin n → ℕ) → K

def inc (f : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  Function.update f i (f i + 1)

def dec (f : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  Function.update f i (f i - 1)

def Ann (P : Coeff K n) : Prop := ∀ f, ∑ i, P (inc f i) = 0

def Degree (P : Coeff K n) (m : ℕ) : Prop := ∀ f, P f ≠ 0 → ∑ i, f i = m

def Bound (P : Coeff K n) (i : Fin n) (m : ℕ) : Prop := ∀ f, P f ≠ 0 → f i ≤ m

@[simp] theorem inc_self (f : Fin n → ℕ) (i : Fin n) : inc f i i = f i + 1 :=
  Function.update_self _ _ _

@[simp] theorem dec_self (f : Fin n → ℕ) (i : Fin n) : dec f i i = f i - 1 :=
  Function.update_self _ _ _

theorem inc_of_ne (f : Fin n → ℕ) {i j : Fin n} (h : i ≠ j) : inc f j i = f i :=
  Function.update_of_ne h _ _

theorem dec_of_ne (f : Fin n → ℕ) {i j : Fin n} (h : i ≠ j) : dec f j i = f i :=
  Function.update_of_ne h _ _

@[simp] theorem dec_inc (f : Fin n → ℕ) (i : Fin n) : dec (inc f i) i = f := by
  simp [dec,inc]

theorem inc_dec_of_pos (f : Fin n → ℕ) (i : Fin n) (h : f i ≠ 0) :
    inc (dec f i) i = f := by
  simp [dec,inc,Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]

theorem dec_inc_comm (f : Fin n → ℕ) {i j : Fin n} (h : i ≠ j) :
    dec (inc f i) j = inc (dec f j) i := by
  simp only [dec,inc,Function.update_of_ne h,Function.update_of_ne h.symm,
    Function.update_comm h]

theorem sum_dec (f : Fin n → ℕ) (i : Fin n) (h : f i ≠ 0) :
    (∑ k, dec f i k) + 1 = ∑ k, f k := by
  have he := sum_update_of_mem (mem_univ i) f (f i)
  rw [Function.update_eq_self] at he
  unfold dec
  rw [sum_update_of_mem (mem_univ i), he]
  omega

/-- Multiply by the variable in slot i. -/
def variableMul (i : Fin n) (P : Coeff K n) : Coeff K n :=
  fun f ↦ f i * P (dec f i)

theorem Ann.variableMul_sum {P : Coeff K n} (h : Ann P) (i : Fin n) (f : Fin n → ℕ) :
    ∑ j, variableMul i P (inc f j) = P f := by
  have he (j : Fin n) :
      variableMul i P (inc f j) = (f i : K) * P (inc (dec f i) j) +
        if i = j then P f else 0 := by
    unfold variableMul
    by_cases e : i = j
    · subst j
      rw [ite_eq_left rfl,inc_self,dec_inc]
      by_cases hh : f i = 0
      · simp [hh]
      rw [inc_dec_of_pos _ _ hh,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    · rw [ite_eq_right e,add_zero,inc_of_ne _ e,dec_inc_comm _ (Ne.symm e)]
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum,h, mul_zero, zero_add, Fintype.sum_ite_eq]

theorem Degree.variableMul {P : Coeff K n} {m : ℕ} (h : Degree P m) (i : Fin n) :
    Degree (variableMul i P) (m+1) := by
  intro f hf
  unfold Restricted.Uniform.variableMul at hf
  obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp hf
  have hi : f i ≠ 0 := fun e => hp (by rw [e,Nat.cast_zero])
  rw [← sum_dec f i hi, h _ hq]

/-- Multiplication by the difference of the variables in slots i and j. -/
def edge (i j : Fin n) (P : Coeff K n) : Coeff K n :=
  fun f ↦ variableMul i P f - variableMul j P f

theorem Ann.edge {P : Coeff K n} (h : Ann P) (i j : Fin n) :
    Ann (edge i j P) := by
  intro f
  unfold Restricted.Uniform.edge
  rw [sum_sub_distrib,h.variableMul_sum,h.variableMul_sum,sub_self]

theorem Degree.edge {P : Coeff K n} {m : ℕ} (h : Degree P m) (i j : Fin n) :
    Degree (edge i j P) (m+1) := by
  intro f hf
  by_cases hi : Restricted.Uniform.variableMul i P f = 0
  · exact h.variableMul j f (fun hj => hf (by simp [Restricted.Uniform.edge,hi,hj]))
  · exact h.variableMul i f hi

theorem edge_support {P : Coeff K n} {i j : Fin n} {f : Fin n → ℕ} (h : edge i j P f ≠ 0) :
    P (dec f i) ≠ 0 ∨ P (dec f j) ≠ 0 := by
  by_cases hi : P (dec f i) = 0
  · exact Or.inr (fun hj => h (by simp [edge,variableMul,hi,hj]))
  · exact Or.inl hi

/-- Repeated multiplication by the same difference. -/
def edges (i j : Fin n) : ℕ → Coeff K n → Coeff K n
  | 0, P => P
  | m+1, P => edge i j (edges i j m P)

theorem Ann.edges {P : Coeff K n} (h : Ann P) (i j : Fin n) (m : ℕ) :
    Ann (edges i j m P) := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih.edge i j

theorem Degree.edges {P : Coeff K n} {d : ℕ} (h : Degree P d) (i j : Fin n) (m : ℕ) :
    Degree (edges i j m P) (d+m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih.edge i j

theorem Bound.grow {P : Coeff K n} {k : Fin n} {d : ℕ} (h : Bound P k d)
    (i j : Fin n) (m : ℕ) : Bound (edges i j m P) k (d+m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro f hf
    have he (x : Fin n) (hx : edges i j m P (dec f x) ≠ 0) : f k ≤ d + m.succ := by
      have hb := ih _ hx
      by_cases e : k = x
      · subst x
        rw [dec_self] at hb
        omega
      rw [dec_of_ne _ e] at hb
      omega
    rcases edge_support (P := edges i j m P) (i := i) (j := j) hf with h₁|h₂
    · exact he i h₁
    · exact he j h₂

theorem Bound.keep {P : Coeff K n} {k i j : Fin n} {d : ℕ} (h : Bound P k d)
    (hi : k ≠ i) (hj : k ≠ j) (m : ℕ) : Bound (edges i j m P) k d := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro f hf
    rcases edge_support (P := edges i j m P) (i := i) (j := j) hf with h₁|h₂
    · exact (dec_of_ne f hi) ▸ ih _ h₁
    · exact (dec_of_ne f hj) ▸ ih _ h₂


/-- On the leading row of one variable only its own end of each edge
can contribute. The scalar does not depend on any other variable. -/
theorem Bound.leading {P : Coeff K n} {i j : Fin n} {d : ℕ}
    (h : Bound P i d) (hj : i ≠ j) (m q : ℕ) [CharP K q] (hq : d + m < q) :
    ∃ c : K, c ≠ 0 ∧ ∀ f, edges i j m P (Function.update f i (d+m)) =
      c * P (Function.update f i d) := by
  induction m with
  | zero => exact ⟨1,one_ne_zero,fun _ => (one_mul _).symm⟩
  | succ m ih =>
    obtain ⟨c,hc,he⟩ := ih (by omega)
    have hn : ((d+m.succ : ℕ) : K) ≠ 0 := fun hz =>
      Nat.not_le.mpr hq (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff K q _).mp hz))
    refine ⟨(d+m.succ : ℕ) * c,mul_ne_zero hn hc,?_⟩
    intro f
    let g := Function.update f i (d+m.succ)
    have htop : g i = d + m.succ := Function.update_self _ _ _
    have hz : edges i j m P (dec g j) = 0 := by
      by_contra hnz
      have hb := h.grow i j m _ hnz
      rw [dec_of_ne _ hj,htop] at hb
      omega
    have hd : dec g i = Function.update f i (d+m) := by
      unfold dec
      rw [htop, Nat.add_succ, Nat.succ_sub_one]
      exact Function.update_idem ..
    change edge i j (edges i j m P) g = _
    unfold Restricted.Uniform.edge Restricted.Uniform.variableMul
    rw [htop,hd,hz,mul_zero, sub_zero, he, mul_assoc]

end Restricted.Uniform
