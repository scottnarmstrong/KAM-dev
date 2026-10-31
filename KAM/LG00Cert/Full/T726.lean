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
# LG00 Full stage, module 726 (generated)

Pieces: Rp455_0 (part), Cvp455_1 (decide), Gp455_1_0 (group), Rp455_1 (part), Cvp455_2 (decide),
  Gp455_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPrt_p455_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 4484]
      ((lg00CkptFull.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 4469).1.poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p455_1 :
    coverOk lg00Cert.cfgFull [0, 4484] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p455_1_0 :
    groupOk lg00Cert.cfgFull [0, 4484]
      ((lg00CkptFull.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 4469).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p455_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 4484]
      ((lg00CkptFull.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 4469).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p455_2 :
    coverOk lg00Cert.cfgFull [0, 4484] 2 [[0], [1], [2]] = true := by
  decide +kernel

theorem lg00FullPg_p455_2_0 :
    groupOk lg00Cert.cfgFull [0, 4484]
      ((lg00CkptFull.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 4469).1.poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
