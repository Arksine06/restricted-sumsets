module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section
/-!
Two row witnesses per small parameter. Each quotient is computed over
the integers with a separate exactness check before any reduction mod p.
-/
namespace Restricted.Certificates

def vandermonde : List ℕ → ℤ
  | [] => 1
  | x :: xs => (xs.map fun y : ℕ => (y : ℤ) - (x : ℤ)).prod * vandermonde xs

def numerator (t : ℕ) (I : List ℕ) : ℤ := (Nat.factorial t : ℤ) * vandermonde I
def denominator (I : List ℕ) : ℤ := ((I.map Nat.factorial).prod : ℕ)
def coeff (t : ℕ) (I : List ℕ) : ℤ := numerator t I / denominator I
def exactAt (t : ℕ) (I : List ℕ) : Bool :=
  decide (0 < denominator I ∧ coeff t I * denominator I = numerator t I)

def wraps (n d : ℕ) (I : List ℕ) : List (List ℕ) :=
  ((List.range I.length).filter fun i => n ≤ I[i]! + d).map
    fun i => I.set i (I[i]! + d)

def row (k l s : ℕ) (I : List ℕ) : ℤ × ℤ :=
  (coeff (k*l-s) I, ((wraps (k+l) (s+1) I).map (coeff (k*l+1))).sum)

def legal (k l s : ℕ) (I : List ℕ) : Bool :=
  decide (I.length = k ∧ I.Pairwise (· < ·) ∧ I.sum = k*l-s + k*(k-1)/2) &&
  I.all (· < k+l) && exactAt (k*l-s) I &&
  (wraps (k+l) (s+1) I).all (exactAt (k*l+1))

structure Witness where
  k : ℕ
  l : ℕ
  s : ℕ
  I : List ℕ
  J : List ℕ
  u : ℤ × ℤ
  v : ℤ × ℤ
  det : ℤ
  rest : ℕ

def minors : List Witness := [
  ⟨3,3,4,[1,2,5],[0,3,5],(6,0),(5,-55),-330,11⟩,
  ⟨3,3,5,[0,3,4],[0,2,5],(2,170),(3,171),-168,1⟩,
  ⟨3,4,5,[1,3,6],[0,4,6],(35,1001),(14,-364),-26754,1⟩,
  ⟨3,4,6,[2,3,4],[1,2,6],(5,1079),(10,2354),980,1⟩,
  ⟨3,5,7,[2,4,5],[2,3,6],(42,35700),(56,49232),68544,17⟩,
  ⟨3,6,7,[2,4,8],[1,5,8],(990,947682),(693,659889),-3453516,1⟩,
  ⟨4,4,5,[1,4,5,7],[1,3,6,7],(1188,141984),(1320,138720),-22619520,1⟩,
  ⟨4,4,6,[0,4,5,7],[0,3,6,7],(210,60452),(252,75208),559776,1⟩,
  ⟨4,4,7,[1,2,5,7],[0,2,6,7],(216,-421056),(84,-172992),-1997568,1⟩]

def Witness.test (w : Witness) : Bool :=
  decide (legal w.k w.l w.s w.I = true ∧ legal w.k w.l w.s w.J = true ∧
    row w.k w.l w.s w.I = w.u ∧ row w.k w.l w.s w.J = w.v ∧
    w.u.1*w.v.2 - w.v.1*w.u.2 = w.det ∧ w.det ≠ 0 ∧
    w.rest ∣ w.det.natAbs ∧ w.det.natAbs ∣ (Nat.factorial (w.k*w.l+1))^3*w.rest ∧
    w.rest = (if (w.k,w.l,w.s) = (3,3,4) then 11
              else if (w.k,w.l,w.s) = (3,5,7) then 17 else 1))

set_option maxRecDepth 3000 in
theorem verify_minors : minors.all Witness.test = true := by decide +kernel

private theorem not_factorial {p n : ℕ} (hp : p.Prime) (h : n < p) :
    ¬p ∣ Nat.factorial n := by
  induction n with
  | zero => rw [Nat.factorial_zero]; exact hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ, hp.dvd_mul]
    rintro (hd|hd)
    · exact (Nat.not_le.mpr h) (Nat.le_of_dvd (by omega) hd)
    · exact ih (by omega) hd

/-- The indicated exceptional primes are the only possible large divisors.
No modular division by a wrapped factorial is involved. -/
theorem exceptional_primes (w : Witness) (hw : w ∈ minors)
    {p : ℕ} (hp : p.Prime) (h : w.k*w.l + 1 < p) :
    p ∣ w.det.natAbs ↔
      (w.k,w.l,w.s) = (3,3,4) ∧ p = 11 ∨
      (w.k,w.l,w.s) = (3,5,7) ∧ p = 17 := by
  have ht := List.all_eq_true.mp verify_minors w hw
  unfold Witness.test at ht
  obtain ⟨_,_,_,_,_,_,ha,hb,hr⟩ := of_decide_eq_true ht
  have he : p ∣ w.det.natAbs ↔ p ∣ w.rest := by
    constructor
    · intro hd
      rcases hp.dvd_mul.mp (dvd_trans hd hb) with hpow|hrest
      · exact (not_factorial hp h (hp.dvd_of_dvd_pow hpow)).elim
      · exact hrest
    · exact fun hd => dvd_trans hd ha
  rw [he,hr]
  by_cases h1 : (w.k,w.l,w.s) = (3,3,4)
  · rw [ite_eq_left h1, Nat.dvd_prime_two_le (show Nat.Prime 11 by decide) hp.two_le]
    simp [h1]
  rw [ite_eq_right h1]
  by_cases h2 : (w.k,w.l,w.s) = (3,5,7)
  · rw [ite_eq_left h2, Nat.dvd_prime_two_le (show Nat.Prime 17 by decide) hp.two_le]
    simp [h2]
  rw [ite_eq_right h2]
  simp only [hp.not_dvd_one, h1, h2, false_and, or_self]

end Restricted.Certificates
