import PrimeGapChainsSharp
import Deletion
import SiftStandard
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let some plus := (← IO.FS.realPath (← getFileName)).parent | throwError "Missing source path"
  let some project := plus.parent | throwError "Missing project path"
  let mut expected : Std.HashSet String := {}
  for dir in #[project / "src", plus] do
    for entry in ← dir.readDir do
      let file := entry.fileName
      unless file.endsWith ".lean" do continue
      if #["Audit.lean", "Interfaces.lean", "AuditPlus.lean"].contains file then continue
      let name := (file.dropEnd 5).toString
      if expected.contains name then throwError "Duplicate module {name}"
      expected := expected.insert name
  let modules := expected.size
  let mut total : Nat := 0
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
  if total == 0 then throwError "No theorems checked"
  logInfo m!"Audit passed: {modules} modules, {total} theorem declarations"

#print axioms PrimeGapChains.sift_shift_estimate
#print axioms PrimeGapChains.chen_sifted_bounds
#print axioms PrimeGapChains.chen_score_bound
#print axioms PrimeGapChains.TripleSieve.restrictedSquare_bound
#print axioms PrimeGapChains.sharp_pair_bound
#print axioms PrimeGapChains.difference_boxes
#print axioms PrimeGapChains.difference_boxes_index_density
#print axioms PrimeGapChains.prime_gap_chains
#print axioms PrimeGapChains.prime_gap_chains_index_density
#print axioms PrimeGapChains.difference_boxes_sharp
#print axioms PrimeGapChains.difference_boxes_sharp_index_density
#print axioms PrimeGapChains.four_nodes
#print axioms PrimeGapChains.twenty_six_nodes

section
set_option pp.fullNames true
set_option pp.proofs false
#check PrimeGapChains.difference_boxes_sharp
#check PrimeGapChains.difference_boxes_sharp_index_density
#check PrimeGapChains.four_nodes
#check PrimeGapChains.twenty_six_nodes
end
