module

public import Restricted.Orbits
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace Restricted.Orbits
open Finset

def squareSet (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  (univ.erase 0).image fun x => x*x

def normalizedSets (p : ℕ) (rows : List (List ℕ)) : Finset (Finset (ZMod p)) :=
  rows.toFinset.image (points p)

instance decideOrbit {p : ℕ} [NeZero p] (A : Finset (ZMod p)) (S : Finset ℕ) :
    Decidable (inOrbit A S) := by unfold inOrbit; infer_instance

set_option maxHeartbeats 10000000
set_option maxRecDepth 40000

theorem square11 :
    reduceMod 11 example11 = (insert 0 (squareSet 11)).image (fun x => 2*x + 5) ∧
    ¬inOrbit (reduceMod 11 example11) (range 6) := by decide +kernel

theorem square17 :
    reduceMod 17 example17 = (squareSet 17).image (fun x => 3*x + 7) ∧
    ¬inOrbit (reduceMod 17 example17) (range 8) := by decide +kernel

def good (p n : ℕ) (rows : List (List ℕ)) : Bool :=
  rows.all fun l => decide ((points p l).card = n ∧ 0 ∉ sums 3 (points p l))

theorem good11 : good 11 6 zero11 = true := by decide +kernel
theorem good17 : good 17 8 zero17 = true := by decide +kernel

theorem size11 :
    (normalizedSets 11 zero11).card = 7 ∧
    ((normalizedSets 11 zero11).filter (fun A => inOrbit A (range 6))).card = 5 := by
  decide +kernel

theorem size17 :
    (normalizedSets 17 zero17).card = 10 ∧
    ((normalizedSets 17 zero17).filter (fun A => inOrbit A (range 8))).card = 8 := by
  decide +kernel

end Restricted.Orbits
