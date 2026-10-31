/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Low.Ckpt
public import KAM.LG00Cert.Kernel.ProductMemo
public import KAM.LG00Cert.Low.G213_0_0
public import Mathlib.Tactic.FinCases
public import KAM.LG00Cert.Kernel.Ranges

/-!
# LG00 cfgLow segment 213: the product at slot 2437 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegLow_213 :
    lg00CkptLow.segOk
      2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      213 = true :=
  segOk_of_prodSegOk (a := 1777) (b := 2418) (len := 2437)
    (G := fun q =>
      [[[0]], [[0]], [[0]], [[0]]].getD q.val [])
    (by decide +kernel)
    (fun q => by fin_cases q <;> decide +kernel)
    (fun q => by
      fin_cases q
      · exact AllP.mem ⟨lg00GLow_213_0_0, trivial⟩
      · exact AllP.mem ⟨by decide +kernel, trivial⟩
      · exact AllP.mem ⟨by decide +kernel, trivial⟩
      · exact AllP.mem ⟨by decide +kernel, trivial⟩
    (by decide +kernel)

end KAM.LG00Cert
