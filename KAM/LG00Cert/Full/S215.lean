/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Full.Ckpt
public import KAM.LG00Cert.Kernel.ProductMemo
public import KAM.LG00Cert.Full.G215_0_0
public import Mathlib.Tactic.FinCases
public import KAM.LG00Cert.Kernel.Ranges

/-!
# LG00 cfgFull segment 215: the product at slot 4482 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegFull_215 :
    lg00CkptFull.segOk
      2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      215 = true :=
  segOk_of_prodSegOk (a := 3674) (b := 4467) (len := 4482)
    (G := fun q =>
      [[[0]], [[0]], [[0]], [[0]]].getD q.val [])
    (by decide +kernel)
    (fun q => by fin_cases q <;> decide +kernel)
    (fun q => by
      fin_cases q
      · exact AllP.mem ⟨lg00GFull_215_0_0, trivial⟩
      · exact AllP.mem ⟨by decide +kernel, trivial⟩
      · exact AllP.mem ⟨by decide +kernel, trivial⟩
      · exact AllP.mem ⟨by decide +kernel, trivial⟩
    (by decide +kernel)

end KAM.LG00Cert
