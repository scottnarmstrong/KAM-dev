/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Low.Ckpt
public import KAM.LG00Cert.Kernel.ProductMemo
public import KAM.LG00Cert.Low.G364_2_0
public import Mathlib.Tactic.FinCases
public import KAM.LG00Cert.Kernel.Ranges

/-!
# LG00 cfgLow segment 364: the product at slot 4491 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegLow_364 :
    lg00CkptLow.segOk
      2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      364 = true :=
  segOk_of_prodSegOk (a := 3677) (b := 4469) (len := 4491)
    (G := fun q =>
      [[[0]], [[0]], [[0]], [[0]]].getD q.val [])
    (by decide +kernel)
    (fun q => by fin_cases q <;> decide +kernel)
    (fun q => by
      fin_cases q
      · exact AllP.mem ⟨by decide +kernel, trivial⟩
      · exact AllP.mem ⟨by decide +kernel, trivial⟩
      · exact AllP.mem ⟨lg00GLow_364_2_0, trivial⟩
      · exact AllP.mem ⟨by decide +kernel, trivial⟩
    (by decide +kernel)

end KAM.LG00Cert
