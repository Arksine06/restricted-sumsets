module

public import Init

@[expose] public section
/-!
Kernel evaluation of the two small search trees, independent of Mathlib.
The coverage proof for this algorithm is in Orbits.lean.
-/
namespace Restricted.Orbits

/-- A selected point x blocks another point y if some previously chosen
point z gives a forbidden triple. The tests for repeated entries are redundant
on the actual search paths, but allow the coverage proof to use sets only. -/
def keep (p x : Nat) (chosen : List Nat) (y : Nat) : Bool :=
  chosen.all fun z =>
    (x + y + z) % p != 0 || x % p == y % p || x % p == z % p || y % p == z % p

/-- Search all k-element extensions. Dropping the head in either branch
gives a fuel bound equal to the initial pool length. -/
def search (p : Nat) : Nat → Nat → List Nat → List Nat → List (List Nat)
  | fuel, k, acc, pool =>
    if k = 0 then [acc.reverse]
    else if pool.length < k then []
    else match fuel, pool with
      | t + 1, x :: xs =>
        search p t (k-1) (x :: acc) (xs.filter (keep p x acc)) ++
        search p t k acc xs
      | _, _ => []
termination_by structural fuel => fuel

def zeroLists (p n : Nat) := search p p n [] (List.range p)

def zero11 : List (List Nat) :=
  [[0,1,3,4,5,9], [0,2,6,7,8,10], [1,2,4,7,9,10], [1,2,5,6,9,10],
   [1,3,5,6,8,10], [2,3,4,7,8,9], [3,4,5,6,7,8]]

def zero17 : List (List Nat) :=
  [[1,2,4,7,10,13,15,16], [1,2,4,8,9,13,15,16], [1,2,5,8,9,12,15,16],
   [1,3,5,7,10,12,14,16], [1,4,6,8,9,11,13,16], [2,3,4,8,9,13,14,15],
   [2,3,6,7,10,11,14,15], [3,4,5,6,11,12,13,14],
   [3,5,6,7,10,11,12,14], [5,6,7,8,9,10,11,12]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem search11 : zeroLists 11 6 = zero11 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem search17 : zeroLists 17 8 = zero17 := by decide +kernel

end Restricted.Orbits
