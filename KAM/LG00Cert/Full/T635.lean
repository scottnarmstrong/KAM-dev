/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Data.Cert
public import KAM.LG00Cert.FormatK
public import KAM.LG00Cert.FormatQ
public import KAM.LG00Cert.Kernel.DecodeChunks
public import KAM.LG00Cert.Kernel.Ranges
public import KAM.LG00Cert.Full.Ckpt
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 635 (generated)

Pieces: S391 (segment), S392 (segment), Cvp393_0 (decide), Gp393_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegFull_391 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 391 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00SegFull_392 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 392 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00FullCv_p393_0 :
    coverOk lg00Cert.cfgFull [0, 3674] 0 [[0], [1], [2]] = true := by
  decide +kernel

theorem lg00FullPg_p393_0_0 :
    groupOk lg00Cert.cfgFull [0, 3674]
      ((lg00CkptFull.slotPair lg00Cert.weight 3672).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 3670).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
