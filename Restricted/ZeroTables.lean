module

public import Restricted.OrbitsCounts

@[expose] public section
/-!
The maximum triple-zero-free sets in the two exceptional prime fields.
Every finite evaluation is made on the short lists or their dilates.
Coverage among all subsets comes from the search proof.
-/
namespace Restricted.Orbits
open Finset

/-- The two exceptional models in the square-set normalisation. -/
def B11 := insert (0 : ZMod 11) (squareSet 11)
def B17 := squareSet 17

def centered (p n : ℕ) : Finset (ZMod p) :=
  (range n).image fun i : ℕ => 2*(i : ZMod p) - ((n-1 : ℕ) : ZMod p)

def dilate {p : ℕ} (a : ZMod p) (B : Finset (ZMod p)) := B.image (fun x => a*x)
def dilates {p : ℕ} [NeZero p] (B : Finset (ZMod p)) :=
  (univ.erase (0 : ZMod p)).image (fun a => dilate a B)

theorem mem_dilates {p : ℕ} [NeZero p] (X B : Finset (ZMod p)) :
    X ∈ dilates B ↔ ∃ a : ZMod p, a ≠ 0 ∧ X = dilate a B := by
  simp [dilates, eq_comm]

set_option maxHeartbeats 10000000
set_option maxRecDepth 40000

theorem table11 :
    normalizedSets 11 zero11 = dilates (centered 11 6) ∪ dilates B11 ∧
    (dilates (centered 11 6)).card = 5 ∧ (dilates B11).card = 2 ∧
    dilates (centered 11 6) ∩ dilates B11 = ∅ := by decide +kernel

theorem nonAP11 : ¬inOrbit B11 (range 6) := by decide +kernel

theorem missingZero11 (X : Finset (ZMod 11)) :
    X.card = 6 ∧ 0 ∉ sums 3 X ↔
      (∃ a : ZMod 11, a ≠ 0 ∧ X = dilate a (centered 11 6)) ∨
      (∃ a : ZMod 11, a ≠ 0 ∧ X = dilate a B11) := by
  rw [← mem_normal search11 good11, table11.1, mem_union, mem_dilates, mem_dilates]

theorem sameSteps11 : ∀ a b : ZMod 11, a ≠ 0 → b ≠ 0 →
    (dilate a (centered 11 6) = dilate b (centered 11 6) ↔ a = b ∨ a = -b) := by
  decide +kernel

theorem sameSquares11 : ∀ a b : ZMod 11, a ≠ 0 → b ≠ 0 →
    (dilate a B11 = dilate b B11 ↔ (a ∈ squareSet 11 ↔ b ∈ squareSet 11)) := by
  decide +kernel

theorem table17 :
    normalizedSets 17 zero17 = dilates (centered 17 8) ∪ dilates B17 ∧
    (dilates (centered 17 8)).card = 8 ∧ (dilates B17).card = 2 ∧
    dilates (centered 17 8) ∩ dilates B17 = ∅ := by decide +kernel

theorem nonAP17 : ¬inOrbit B17 (range 8) := by decide +kernel

theorem missingZero17 (X : Finset (ZMod 17)) :
    X.card = 8 ∧ 0 ∉ sums 3 X ↔
      (∃ a : ZMod 17, a ≠ 0 ∧ X = dilate a (centered 17 8)) ∨
      (∃ a : ZMod 17, a ≠ 0 ∧ X = dilate a B17) := by
  rw [← mem_normal search17 good17, table17.1, mem_union, mem_dilates, mem_dilates]

theorem sameSteps17 : ∀ a b : ZMod 17, a ≠ 0 → b ≠ 0 →
    (dilate a (centered 17 8) = dilate b (centered 17 8) ↔ a = b ∨ a = -b) := by
  decide +kernel

theorem sameSquares17 : ∀ a b : ZMod 17, a ≠ 0 → b ≠ 0 →
    (dilate a B17 = dilate b B17 ↔ (a ∈ squareSet 17 ↔ b ∈ squareSet 17)) := by
  decide +kernel

end Restricted.Orbits
