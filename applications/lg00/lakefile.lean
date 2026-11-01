import Lake

open Lake DSL

/-- LG00 (decision D51): kernel-checked KAM tori of Locatelli–Giorgilli's secular Sun–Jupiter–Saturn
model, an application package on top of the core `kam`. Build it from this directory through the
capped driver; the core's builds and its Mathlib are reused through the path dependency. -/
package «kam-lg00» where

require kam from "../.."

/-- The core's Lean options (`lakefile.lean` of `kam`, `projectLeanOptions`), byte for byte. -/
def lg00LeanOptions : Array LeanOption := #[
  ⟨`autoImplicit, false⟩,
  ⟨`relaxedAutoImplicit, false⟩,
  ⟨`linter.unusedVariables, true⟩,
  ⟨`linter.unusedSectionVars, true⟩,
  ⟨`linter.unusedSimpArgs, true⟩,
  ⟨`linter.unnecessarySimpa, true⟩,
  ⟨`linter.deprecated, true⟩
]

/-- The LG00 tori: the root `LG00.lean` and its import closure (modules `LG00.*`). -/
@[default_target]
lean_lib «LG00» where
  leanOptions := lg00LeanOptions
