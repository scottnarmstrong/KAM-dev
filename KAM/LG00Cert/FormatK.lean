/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Format

/-!
# LG00-CERT: integer Fourier data of the memoized real parts

`tk k₀ k₁ v` is the keyed integer `([k₀, k₁], v)` of a real part of a packed product (the decoded
target terms), with zigzag-coded entries (`Format.lean`).
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate

/-- A keyed integer `([dz k₀, dz k₁], dz v)`. -/
abbrev tk (k₀ k₁ v : ℕ) : CertKey × ℤ := ([dz k₀, dz k₁], dz v)

end KAM.LG00Cert
