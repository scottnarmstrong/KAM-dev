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
# LG00 Full stage, module 234 (generated)

Pieces: Rp78_1 (part), Cvp78_2 (decide), Gp78_2_0 (group), Rp78_2 (part), Cvp78_3 (decide),
  Gp78_3_0 (group), Rp78_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPrt_p78_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 405]
      ((lg00CkptFull.slotPair lg00Cert.weight 397).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 404).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p78_2 :
    coverOk lg00Cert.cfgFull [0, 405] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p78_2_0 :
    groupOk lg00Cert.cfgFull [0, 405]
      ((lg00CkptFull.slotPair lg00Cert.weight 397).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 404).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p78_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 405]
      ((lg00CkptFull.slotPair lg00Cert.weight 397).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 404).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p78_3 :
    coverOk lg00Cert.cfgFull [0, 405] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p78_3_0 :
    groupOk lg00Cert.cfgFull [0, 405]
      ((lg00CkptFull.slotPair lg00Cert.weight 397).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 404).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p78_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 405]
      ((lg00CkptFull.slotPair lg00Cert.weight 397).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 404).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
