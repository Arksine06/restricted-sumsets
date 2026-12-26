module

public import Restricted.Certificates
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Ring.Int.Defs

@[expose] public section
/-!
The seven finite dual functionals and the case split for 2 ≤ s ≤ 7.
Partitions are stored with zeroes first in weakly increasing order.
The corresponding wedge indices are obtained by adding 0, 1, …, a-1.
-/
namespace Restricted.Certificates

/-- Increasingly ordered partitions of s into a entries between lo and b. -/
def partitions : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, s, _ => if s = 0 then [[]] else []
  | a+1, b, s, lo => (List.range (b+1)).flatMap fun i =>
      if lo ≤ i ∧ i ≤ s then
        (partitions a b (s-i) i).map (i :: ·)
      else []

structure Dual where
  a : ℕ
  b : ℕ
  s : ℕ
  values : List ℤ
  hook : ℤ

def duals : List Dual := [
  ⟨3,3,2,[-1,1],-2⟩,
  ⟨3,3,3,[1,-1,1],3⟩,
  ⟨3,4,4,[1,-1,1,0],2⟩,
  ⟨3,5,5,[-2,2,-1,-1,1],-5⟩,
  ⟨3,5,6,[0,-1,2,1,-1,1],1⟩,
  ⟨3,7,7,[3,-3,2,-1,1,-1,1,0],7⟩,
  ⟨4,5,7,[4,-5,-4,1,5,-3,3,-3,3],-7⟩]

def Dual.table (u : Dual) := (partitions u.a u.b u.s 0).zip u.values

/-- Extend a row by zero off the rectangle, including illegal box additions. -/
def Dual.eval (u : Dual) (shape : List ℕ) : ℤ :=
  ((u.table.filter fun cell => cell.1 == shape).map Prod.snd).sum

def Dual.onAdd (u : Dual) (shape : List ℕ) : ℤ :=
  ((List.range u.a).map fun i => u.eval (shape.modify i (· + 1))).sum

def Dual.onHooks (u : Dual) : ℤ :=
  ((List.range (min u.a u.s)).map fun j =>
    (-1 : ℤ)^j * u.eval (List.replicate (u.a-1-j) 0 ++
      List.replicate j 1 ++ [u.s-j])).sum

def Dual.test (u : Dual) : Bool :=
  decide (2*u.s ≤ u.a*u.b ∧ (partitions u.a u.b u.s 0).length = u.values.length ∧
    (partitions u.a u.b u.s 0).Nodup ∧
    u.onHooks = u.hook ∧ 0 < u.hook.natAbs ∧ u.hook.natAbs ≤ u.a*u.b+1) &&
  (partitions u.a u.b (u.s-1) 0).all (fun t => u.onAdd t == 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem verify_duals : duals.all Dual.test = true := by decide +kernel

/-- The generator contains all partitions, so verifying a table by
evaluation yields a statement for arbitrary admissible input tuples. -/
theorem partitions_complete {a b s lo : ℕ} {L : List ℕ}
    (hlen : L.length = a) (hsum : L.sum = s)
    (hmono : L.Pairwise (· ≤ ·)) (hb : ∀ i ∈ L, lo ≤ i ∧ i ≤ b) :
    L ∈ partitions a b s lo := by
  subst a s
  induction L generalizing lo with
  | nil => simp [partitions]
  | cons i L ih =>
    obtain ⟨hlo,hhi⟩ := hb i (List.mem_cons_self ..)
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hmono
    have hl := ih htail (lo := i) (fun j hj =>
      ⟨hhead j hj,(hb j (List.mem_cons_of_mem _ hj)).2⟩)
    rw [List.length_cons, List.sum_cons, partitions]
    refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hhi),?_⟩
    rw [ite_eq_left ⟨hlo, Nat.le_add_right _ _⟩, Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨L,hl,rfl⟩

theorem dual_separates (u : Dual) (hu : u ∈ duals) {q : ℕ}
    (hq : u.a*u.b+1 < q) :
    (∀ L : List ℕ, L.length = u.a → L.sum = u.s-1 →
      L.Pairwise (· ≤ ·) → (∀ i ∈ L, i ≤ u.b) → u.onAdd L = 0) ∧
    ¬q ∣ u.onHooks.natAbs := by
  have hv := List.all_eq_true.mp verify_duals u hu
  obtain ⟨hf,hz⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨_,_,_,hval,hpos,hle⟩ := of_decide_eq_true hf
  constructor
  · intro L hlen hsum hm hb
    have hin : L ∈ partitions u.a u.b (u.s-1) 0 :=
      partitions_complete hlen hsum hm (fun i hi => ⟨Nat.zero_le _,hb i hi⟩)
    exact eq_of_beq (List.all_eq_true.mp hz L hin)
  · rw [hval]
    exact fun hd => Nat.not_le.mpr (lt_of_le_of_lt hle hq) (Nat.le_of_dvd hpos hd)

def coveredBool (k l s : ℕ) : Bool :=
  duals.any (fun u => decide (u.a ≤ k ∧ u.b ≤ l ∧ u.s = s)) ||
  minors.any (fun w => decide (w.k = k ∧ w.l = l ∧ w.s = s))

private theorem bounded :
    ∀ k l : Fin 7, ∀ s : Fin 8,
      3 ≤ k.val → k.val ≤ l.val → 2 ≤ s.val → s.val < k.val+l.val →
      coveredBool k.val l.val s.val = true := by decide +kernel

private theorem wide : ∀ s : Fin 8, 2 ≤ s.val →
    duals.any (fun u => decide (u.a ≤ 3 ∧ u.b ≤ 7 ∧ u.s = s.val)) = true := by
  decide +kernel

theorem covered (k l s : ℕ) (hk : 3 ≤ k) (hl : k ≤ l)
    (hs : 2 ≤ s) (ht : s ≤ 7) (hn : s < k+l) :
    (∃ u ∈ duals, u.a ≤ k ∧ u.b ≤ l ∧ u.s = s) ∨
    (∃ w ∈ minors, w.k = k ∧ w.l = l ∧ w.s = s) := by
  by_cases h : l < 7
  · have hh := bounded ⟨k,lt_of_le_of_lt hl h⟩ ⟨l,h⟩ ⟨s,Nat.lt_succ_of_le ht⟩ hk hl hs hn
    simpa only [coveredBool, Bool.or_eq_true, List.any_eq_true,
      decide_eq_true_eq] using hh
  · have hh := wide ⟨s,Nat.lt_succ_of_le ht⟩ hs
    simp only [List.any_eq_true, decide_eq_true_eq] at hh
    obtain ⟨u,hu,ha,hb,he⟩ := hh
    exact Or.inl ⟨u,hu,ha.trans hk,hb.trans (Nat.le_of_not_lt h),he⟩

/-- For every admissible small parameter outside the two exceptional
triples, either a dual test or an explicit two-row determinant succeeds
over the coefficient field. The identification of these integer formulae
with entries of the exterior operators is the separate paper argument. -/
theorem small_tests (K : Type*) [Ring K] (k l s q : ℕ) [CharP K q]
    (hq : q.Prime) (hk : 3 ≤ k) (hl : k ≤ l)
    (hs : 2 ≤ s) (ht : s ≤ 7) (hn : s < k+l) (hchar : k*l+1 < q)
    (h11 : ¬(q = 11 ∧ k = 3 ∧ l = 3)) (h17 : ¬(q = 17 ∧ k = 3 ∧ l = 5)) :
    (∃ u ∈ duals, u.a ≤ k ∧ u.b ≤ l ∧ u.s = s ∧
      (∀ L : List ℕ, L.length = u.a → L.sum = s-1 →
        L.Pairwise (· ≤ ·) → (∀ i ∈ L, i ≤ u.b) → (u.onAdd L : K) = 0) ∧
      (u.onHooks : K) ≠ 0) ∨
    (∃ I J, legal k l s I = true ∧ legal k l s J = true ∧
      ((row k l s I).1 : K) * ((row k l s J).2 : K) ≠
      ((row k l s J).1 : K) * ((row k l s I).2 : K)) := by
  have nonzero (z : ℤ) (h : ¬q ∣ z.natAbs) : (z : K) ≠ 0 :=
    fun he => h (Int.natCast_dvd_natCast.mp
      (Int.dvd_natAbs.mpr ((CharP.intCast_eq_zero_iff K q z).mp he)))
  rcases covered k l s hk hl hs ht hn with ⟨u,hu,ha,hb,he⟩ | ⟨w,hw,hk',hl',hs'⟩
  · have hq' := lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul ha hb) 1) hchar
    obtain ⟨hA,hh⟩ := dual_separates u hu hq'
    refine Or.inl ⟨u,hu,ha,hb,he,?_,nonzero _ hh⟩
    intro L hL hsum hm hB
    rw [hA L hL (he.symm ▸ hsum) hm hB, Int.cast_zero]
  · subst k l s
    have hdet : ¬q ∣ w.det.natAbs := by
      rw [exceptional_primes w hw hq hchar]
      simp only [Prod.mk.injEq]
      rintro (⟨⟨h₁,h₂,_⟩,h₃⟩ | ⟨⟨h₁,h₂,_⟩,h₃⟩)
      · exact h11 ⟨h₃,h₁,h₂⟩
      · exact h17 ⟨h₃,h₁,h₂⟩
    have hx := List.all_eq_true.mp verify_minors w hw
    unfold Witness.test at hx
    obtain ⟨hI,hJ,hu,hv,hd,_⟩ := of_decide_eq_true hx
    refine Or.inr ⟨w.I,w.J,hI,hJ,?_⟩
    rw [hu,hv]
    have hd' := nonzero _ hdet
    rw [← hd, Int.cast_sub, Int.cast_mul, Int.cast_mul] at hd'
    exact sub_ne_zero.mp hd'

end Restricted.Certificates
