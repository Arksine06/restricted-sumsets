module

import all Restricted.Basic
import all Restricted.Certificates
import all Restricted.Classification
import all Restricted.Complete
import all Restricted.Derive
import all Restricted.Diagonal
import all Restricted.Duals
import all Restricted.Endpoint
import all Restricted.Enumeration
import all Restricted.Fibers
import all Restricted.FibersAction
import all Restricted.FibersBase
import all Restricted.FibersBlocks
import all Restricted.FibersCoordinates
import all Restricted.FibersEntries
import all Restricted.FibersJordan
import all Restricted.FibersLower
import all Restricted.FibersLowering
import all Restricted.FibersRows
import all Restricted.FibersTails
import all Restricted.FieldBridge
import all Restricted.FieldComplete
import all Restricted.Four
import all Restricted.FourCount
import all Restricted.Frobenius
import all Restricted.Functional
import all Restricted.Grading
import all Restricted.GroupCount
import all Restricted.GroupCountAP
import all Restricted.GroupCountCopies
import all Restricted.GroupCountEmbeddings
import all Restricted.GroupCountSteps
import all Restricted.Lifts
import all Restricted.LiftsProjection
import all Restricted.LiftsQuotient
import all Restricted.Orbits
import all Restricted.OrbitsCounts
import all Restricted.OrbitsCoverage
import all Restricted.OrbitsNormal
import all Restricted.OrbitsSearch
import all Restricted.OrbitsTables
import all Restricted.Ordinary
import all Restricted.PairClassification
import all Restricted.PairEntry
import all Restricted.PairEntryBase
import all Restricted.PairEntryColumns
import all Restricted.PairEntryDual
import all Restricted.PairEntryPascal
import all Restricted.PairProjection
import all Restricted.PairProjectionRows
import all Restricted.PairRatio
import all Restricted.PairRatioBase
import all Restricted.PairRatioCases
import all Restricted.PairRatioEliminate
import all Restricted.Progressions
import all Restricted.Projection
import all Restricted.ProjectionDegree
import all Restricted.Quotient
import all Restricted.Recovery
import all Restricted.RecoveryEigen
import all Restricted.RecoveryRoots
import all Restricted.Reverse
import all Restricted.Shapes
import all Restricted.Shift
import all Restricted.Spectrum
import all Restricted.SpectrumBlocks
import all Restricted.SpectrumCoordinates
import all Restricted.SpectrumIndependence
import all Restricted.SpectrumJordan
import all Restricted.SpectrumMinors
import all Restricted.SpectrumModel
import all Restricted.SpectrumRecurrence
import all Restricted.SpectrumSparse
import all Restricted.SpectrumTransitions
import all Restricted.SpectrumWedge
import all Restricted.SpectrumWindow
import all Restricted.Strict
import all Restricted.StringData
import all Restricted.Tuples
import all Restricted.Uniform
import all Restricted.UniformAlt
import all Restricted.UniformBridge
import all Restricted.UniformCore
import all Restricted.UniformEven
import all Restricted.UniformFull
import all Restricted.UniformInduct
import all Restricted.UniformLift
import all Restricted.UniformOdd
import all Restricted.UniformPair
import all Restricted.UniformPeak
import all Restricted.UniformSmall
import all Restricted.Wedge
import all Restricted.ZeroCount
import all Restricted.ZeroDivisors
import all Restricted.ZeroFamily
import all Restricted.ZeroMaximum
import all Restricted.ZeroReflection
import all Restricted.ZeroTables
import all Restricted
public import Lean.Elab.Command
public import Lean.Util.CollectAxioms

/-!
Traverse the declarations actually stored by the library modules, including
auxiliaries generated during elaboration. This file is a separate inspection
tool and is never imported by the mathematical proof.
-/

open Lean

set_option maxHeartbeats 2000000 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut used : NameSet := {}
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if (`Restricted).isPrefixOf modName then
      let mut nThm : Nat := 0
      for decl in data.constants do
        if let .axiomInfo _ := decl then
          throwError "Local axiom in {modName}: {decl.name}"
        if let .thmInfo _ := decl then
          nThm := nThm + 1
        for ax in (← collectAxioms decl.name) do
          unless allowed.contains ax do
            throwError "Unexpected dependency of {decl.name}: {ax}"
          used := used.insert ax
      IO.println s!"{modName} {data.constants.size} {nThm}"
      modules := modules + 1
      declarations := declarations + data.constants.size
      theorems := theorems + nThm
  unless modules == 99 && decide (0 < theorems) do
    throwError "Unexpected set of modules: {modules}, theorem entries: {theorems}"
  IO.println s!"Library modules: {modules}, declarations: {declarations}, theorem entries: {theorems}"
  IO.println s!"Axioms used: {used.toList}"
  IO.println "PASS: all library declarations checked"
