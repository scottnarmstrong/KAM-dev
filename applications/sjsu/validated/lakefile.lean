import Lake

open Lake DSL

/-- Validated integration for the Newtonian four-body problem, separate from KAMSJSU. -/
package «kam-sjsu-full» where

require kam from "../../.."

/-- Use the same elaboration options as the core project. -/
private def fullLeanOptions : Array LeanOption := #[
  ⟨`autoImplicit, false⟩,
  ⟨`relaxedAutoImplicit, false⟩,
  ⟨`linter.unusedVariables, true⟩,
  ⟨`linter.unusedSectionVars, true⟩,
  ⟨`linter.unusedSimpArgs, true⟩,
  ⟨`linter.unnecessarySimpa, true⟩,
  ⟨`linter.deprecated, true⟩
]

/-- The development is opt-in. The core library does not import it. -/
@[default_target]
lean_lib SJSUFull where
  leanOptions := fullLeanOptions
