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

/-- The jet chains of both tori, grouped (`LG00Chains.*`: kamx-packed's `jet_prod_gen.py
--group=8`, Low with blocks 64 and 71 alone): several block theorems per module, checked one after
another. `Elab.async false` is this library's option (owner ruling, 2 Nov 2026: per library, never
a `set_option` line, never the core). -/
lean_lib «LG00Chains» where
  leanOptions := lg00LeanOptions.push ⟨`Elab.async, false⟩

/-- The audit of the release's certificates (opt-in: `lake build LG00Audit`): LG00's audited
certificates with their advice and witnesses, `rfl` on every field the release keeps, and the
release's theorems about them. -/
lean_lib «LG00Audit» where
  leanOptions := lg00LeanOptions
