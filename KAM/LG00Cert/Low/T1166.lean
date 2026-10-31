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
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import KAM.LG00Cert.Low.Ckpt
public import KAM.LG00Cert.Low.D17
public import KAM.LG00Cert.Low.T1165
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1166 (generated)

Pieces: Hp710_0 (head), Rp710_0 (part), Cvp710_1 (decide), Gp710_1_0 (group), Rp710_1 (part),
  Cvp710_2 (decide), Gp710_2_0 (group), Rp710_2 (part), Cvp710_3 (decide), Gp710_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowHd_p710_0 :
    partHeadOk lg00Cert.cfgLow [0, 4482]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4467).1.poly)
      0 128 63 0 (chunksLen [lg00LowCh_p710_0_0, lg00LowCh_p710_0_1, lg00LowCh_p710_0_2]) = true
    := by
  decide +kernel

theorem lg00LowPrt_p710_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 4482]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4467).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 63 [lg00LowCh_p710_0_0, lg00LowCh_p710_0_1,
        lg00LowCh_p710_0_2]) :=
  realPart_of_chunks lg00LowHd_p710_0 (ChunksOk.cons lg00LowCk_p710_0_0 (ChunksOk.cons
    lg00LowCk_p710_0_1 (ChunksOk.cons lg00LowCk_p710_0_2 ChunksOk.nil)))

theorem lg00LowCv_p710_1 :
    coverOk lg00Cert.cfgLow [0, 4482] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p710_1_0 :
    groupOk lg00Cert.cfgLow [0, 4482]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4467).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p710_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 4482]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4467).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p710_2 :
    coverOk lg00Cert.cfgLow [0, 4482] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p710_2_0 :
    groupOk lg00Cert.cfgLow [0, 4482]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4467).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p710_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 4482]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4467).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p710_3 :
    coverOk lg00Cert.cfgLow [0, 4482] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p710_3_0 :
    groupOk lg00Cert.cfgLow [0, 4482]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4467).1.poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert
