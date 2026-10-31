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
# LG00 Full stage, module 65 (generated)

Pieces: S35 (segment), S36 (segment), Cvp37_0 (decide), Gp37_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegFull_35 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 35 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00SegFull_36 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 36 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00FullCv_p37_0 :
    coverOk lg00Cert.cfgFull [0, 186] 0 [[0], [1], [2]] = true := by
  decide +kernel

theorem lg00FullPg_p37_0_0 :
    groupOk lg00Cert.cfgFull [0, 186]
      ((lg00CkptFull.slotPair lg00Cert.weight 179).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 175).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
