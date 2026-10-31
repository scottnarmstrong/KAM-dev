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
# LG00 Full stage, module 1045 (generated)

Pieces: Rp654_0 (part), Cvp654_1 (decide), Gp654_1_0 (group), Rp654_1 (part), Cvp654_2 (decide),
  Gp654_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPrt_p654_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 7230]
      ((lg00CkptFull.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7198).1.poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p654_1 :
    coverOk lg00Cert.cfgFull [0, 7230] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p654_1_0 :
    groupOk lg00Cert.cfgFull [0, 7230]
      ((lg00CkptFull.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7198).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p654_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 7230]
      ((lg00CkptFull.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7198).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p654_2 :
    coverOk lg00Cert.cfgFull [0, 7230] 2 [[0], [1], [2]] = true := by
  decide +kernel

theorem lg00FullPg_p654_2_0 :
    groupOk lg00Cert.cfgFull [0, 7230]
      ((lg00CkptFull.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7198).1.poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
