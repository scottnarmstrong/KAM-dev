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
# LG00 Full stage, module 798 (generated)

Pieces: Gp497_0_0 (group), Rp497_0 (part), Cvp497_1 (decide), Gp497_1_0 (group), Rp497_1 (part),
  Cvp497_2 (decide), Gp497_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_p497_0_0 :
    groupOk lg00Cert.cfgFull [0, 5090]
      ((lg00CkptFull.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5075).1.poly)
      0 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p497_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 5090]
      ((lg00CkptFull.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5075).1.poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p497_1 :
    coverOk lg00Cert.cfgFull [0, 5090] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p497_1_0 :
    groupOk lg00Cert.cfgFull [0, 5090]
      ((lg00CkptFull.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5075).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p497_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 5090]
      ((lg00CkptFull.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5075).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p497_2 :
    coverOk lg00Cert.cfgFull [0, 5090] 2 [[0], [1], [2]] = true := by
  decide +kernel

theorem lg00FullPg_p497_2_0 :
    groupOk lg00Cert.cfgFull [0, 5090]
      ((lg00CkptFull.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5075).1.poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
