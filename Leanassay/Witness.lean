import Lean
import Leanassay.Refute

open Lean Elab Command

namespace Leanassay

/-- A specification accepts the implementation and rejects the mutant. -/
structure Witness {α : Sort u} (spec : α → Prop) (impl mutant : α) : Prop where
  holds : spec impl
  differs : ¬ spec mutant

/-- Declare a theorem distinguishing two implementations without running a sampler.
Supply a proof of both fields with `:= ⟨..., ...⟩`, or let Lean try reduction, then `assay_holds`
for the implementation and a search for a counterexample with `assay_refute` for the mutant. -/
syntax "#assay_witness " ident " : " term ", " term ", " term (" := " term)? : command

elab_rules : command
  | `(#assay_witness $id:ident : $spec, $impl, $mutant $[:= $proof]?) => do
    let proof ← match proof with
      | some p => pure p
      | none => `(by
          constructor <;> first
          | rfl
          | decide +kernel
          | (simp only [$spec:term] <;> decide +kernel)
          | (intros; rfl)
          | assay_refute
          | assay_holds
          | fail "could not synthesize witness field, supply a proof with :=")
    let ns ← getCurrNamespace
    let name := if (`_root_).isPrefixOf id.getId then id.getId.replacePrefix `_root_ .anonymous
      else ns ++ id.getId
    let before ← getEnv
    -- Wait for the proof before checking its transitive axiom dependencies.
    withScope (fun sc => { sc with opts := sc.opts.setBool `Elab.async false }) do
      elabCommand (← `(theorem $id : Leanassay.Witness $spec $impl $mutant := $proof))
    if (← get).messages.hasErrors then
      setEnv before
      return
    if before.contains name || !(← getEnv).contains name then
      setEnv before
      throwErrorAt id "could not resolve the generated witness theorem"
    else
      for ax in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          setEnv before
          throwErrorAt id "assay witness depends on disallowed axiom '{ax}'"

end Leanassay
