/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Ham
public import LG00.Jet
public import KAM.Certificate.Expr.Diff
public import KAM.CertificateSharp.Kernel.SegDefs

/-!
# LG00-CERT pilot: the jet bridge

`lg00Ham.jet = lg00Jet`: the landed compiler's jet of the LG00 Hamiltonian equals the mirror's
literal (SO-CSPLIT mechanism M0, `HamJet.eq_of_segBeq`). Every later check rewrites `c.ham.jet` to
the literal. Shared by both tori (one chart).
-/

@[expose] public section

namespace LG00

open KAM KAM.Certificate

theorem lg00Ham_jet : lg00Ham.jet = lg00Jet := HamJet.eq_of_segBeq (by decide +kernel)

end LG00
