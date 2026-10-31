/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Full.Ckpt
public import KAM.LG00Cert.Kernel.ProductMemo
public import KAM.LG00Cert.Full.G305_0_0
public import KAM.LG00Cert.Kernel.Ranges
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 cfgFull segment 305: the product at slot 7235 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegFull_305 :
    lg00CkptFull.segOk
      2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      305 = true :=
  segOk_of_prodSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 305)
    (a := 2809) (b := 7197) (len := 7235)
    (G :=
      ![[[0, 1, 2]], [[0]], [[0]], [[0]]])
    (by decide +kernel)
    (forall_fin4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
    (forall_fin4
      (AllP.mem (AllP.cons lg00GFull_305_0_0 AllP.nil))
      (AllP.mem (AllP.cons (by decide +kernel) AllP.nil))
      (AllP.mem (AllP.cons (by decide +kernel) AllP.nil))
      (AllP.mem (AllP.cons (by decide +kernel) AllP.nil)))
    (by decide +kernel)

end KAM.LG00Cert
