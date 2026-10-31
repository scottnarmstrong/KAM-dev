/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.Certificate.Defs
public import KAM.Certificate.Arith.Fixed

/-!
# LG00-CERT: the literal format of the generated data

The certificate's backend `LGF = CertFixed lgP` and the term constructors of the generated
literals (`scripts/sjs/lg00cert/lg00_emit_data.py`). Every generated integer is written as a
zigzag-coded natural number (`dz : 2m ↦ m, 2m + 1 ↦ -m - 1`): natural-number literals elaborate
about ten times faster than integer ones, and the kernel decodes them when it reads them.
`tm k₀ k₁ re im` is the term `([dz k₀, dz k₁], ⟨⟨dz re⟩, ⟨dz im⟩⟩)` (mantissas at `2^-lgP`),
`tr k₀ k₁ re` the real one, `dzs` an integer list.
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate

/-- The precision of the certificate's fixed-point backend. -/
abbrev lgP : ℕ := 128

/-- The certificate's backend. -/
abbrev LGF : Type := CertFixed lgP

/-- Zigzag decoding of an integer: `2m ↦ m`, `2m + 1 ↦ -m - 1`. -/
def dz (n : ℕ) : ℤ := if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)

/-- Zigzag decoding of an integer list. -/
def dzs (l : List ℕ) : List ℤ := l.map dz

/-- A term of a two-variable polynomial over `LGF` (zigzag-coded key and mantissas). -/
abbrev tm (k₀ k₁ re im : ℕ) : CertKey × CC LGF := ([dz k₀, dz k₁], ⟨⟨dz re⟩, ⟨dz im⟩⟩)

/-- A term with zero imaginary part. -/
abbrev tr (k₀ k₁ re : ℕ) : CertKey × CC LGF := ([dz k₀, dz k₁], ⟨⟨dz re⟩, ⟨0⟩⟩)

theorem dz_zigzag (m : ℕ) : dz (2 * m) = m ∧ dz (2 * m + 1) = -(m : ℤ) - 1 := by
  constructor
  · simp [dz]
  · simp only [dz]
    split
    · omega
    · rw [show (2 * m + 1) / 2 = m by omega, Int.negSucc_eq]
      ring

end KAM.LG00Cert
