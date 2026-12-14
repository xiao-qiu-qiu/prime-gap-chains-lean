import PrimeGapChains
import Congruences
import Deletion
import WeightedError
import LocalFactors
import Dyadic
import Period
import SingularCRT
import CollisionTail
import ResidueCount
import Shift
import WeightedBV
import MainTerm
import ArithmeticReduction
import SingularAverage
import EulerExpansion
import FourierKernel
import LocalVariation
import ZetaPole
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let some root := (← IO.FS.realPath (← getFileName)).parent | throwError "Missing source path"
  let mut expected : Std.HashSet String := {}
  for entry in ← root.readDir do
    let file := entry.fileName
    if file.endsWith ".lean" && file != "Audit.lean" && file != "Interfaces.lean" then
      expected := expected.insert (file.dropEnd 5).toString
  let mut total : Nat := 0
  let modules := expected.size
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless expected.contains mod.toString do continue
    expected := expected.erase mod.toString
    let mut count : Nat := 0
    for decl in data.constants do
      if let .axiomInfo _ := decl then throwError "Local axiom {decl.name}"
      unless decl.isTheorem do continue
      for dep in ← collectAxioms decl.name do
        unless allowed.contains dep do throwError "{decl.name} depends on {dep}"
      count := count + 1
    logInfo m!"{mod}: {count} theorem declarations"
    total := total + count
  unless expected.isEmpty do throwError "Unaudited sources {expected.toList}"
  logInfo m!"Audit passed: {modules} modules, {total} theorem declarations"

#print axioms PrimeGapChains.conditional_boxes
#print axioms PrimeGapChains.conditional_chains
#print axioms AnalyticNumberTheory.PrimeDistribution.bombieriVinogradov_piAP
#print axioms PrimeGapChains.weighted_bv
#print axioms PrimeGapChains.plain_reduction
#print axioms PrimeGapChains.marked_reduction
#print axioms PrimeGapChains.tendsto_singular_average
#print axioms PrimeGapChains.mixed_moment
#print axioms PrimeGapChains.exists_tuned
#print axioms PrimeGapChains.weighted_counts
#print axioms PrimeGapChains.difference_boxes
#print axioms PrimeGapChains.difference_boxes_index_density
#print axioms PrimeGapChains.prime_gap_chains
#print axioms PrimeGapChains.prime_gap_chains_index_density

section
set_option pp.fullNames true
set_option pp.proofs false
#check PrimeGapChains.difference_boxes
#check PrimeGapChains.difference_boxes_index_density
#check PrimeGapChains.prime_gap_chains
#check PrimeGapChains.prime_gap_chains_index_density
end
