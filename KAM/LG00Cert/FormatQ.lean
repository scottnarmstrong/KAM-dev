/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Format
public import Mathlib.Data.Rat.Defs

/-!
# LG00-CERT: rational literals of the generated checkpoints

`qe a e = dz a / 2^e` (the dyadic balls of the rounded disc pass), `qz a d = dz a / d`, and
`qb` for long rationals in base-`10^90` digits, with zigzag-coded numerators (`Format.lean`):
natural-number literals elaborate fast, and the kernel normalizes the quotient when it reads it.
-/

@[expose] public section

namespace KAM.LG00Cert

/-- A dyadic rational `dz a / 2^e`. -/
def qe (a e : ℕ) : ℚ := (dz a : ℚ) / ((2 ^ e : ℕ) : ℚ)

/-- A rational `dz a / d`. -/
def qz (a d : ℕ) : ℚ := (dz a : ℚ) / (d : ℚ)

/-- A natural number from its base-`10^90` digits, least significant first. -/
def nb : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 10 ^ 90 * nb ds

/-- A long rational `dz (nb a) / nb d` (both in base-`10^90` digits). -/
def qb (a d : List ℕ) : ℚ := (dz (nb a) : ℚ) / (nb d : ℚ)

end KAM.LG00Cert
