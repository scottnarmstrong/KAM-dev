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
# LG00 Full stage, module 814 (generated)

Pieces: Rp503_1 (part), Cvp503_2 (decide), Gp503_2_0 (group), Rp503_2 (part), Cvp503_3 (decide),
  Gp503_3_0 (group), Rp503_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPrt_p503_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 5150]
      ((lg00CkptFull.slotPair lg00Cert.weight 5142).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5149).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p503_2 :
    coverOk lg00Cert.cfgFull [0, 5150] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p503_2_0 :
    groupOk lg00Cert.cfgFull [0, 5150]
      ((lg00CkptFull.slotPair lg00Cert.weight 5142).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5149).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p503_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 5150]
      ((lg00CkptFull.slotPair lg00Cert.weight 5142).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5149).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p503_3 :
    coverOk lg00Cert.cfgFull [0, 5150] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p503_3_0 :
    groupOk lg00Cert.cfgFull [0, 5150]
      ((lg00CkptFull.slotPair lg00Cert.weight 5142).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5149).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p503_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 5150]
      ((lg00CkptFull.slotPair lg00Cert.weight 5142).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5149).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
