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
public import KAM.LG00Cert.Low.D2
public import KAM.LG00Cert.Low.T128
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 129 (generated)

Pieces: Hp72_0 (head), Rp72_0 (part), Cvp72_1 (decide), Gp72_1_0 (group), Rp72_1 (part), Cvp72_2
  (decide), Gp72_2_0 (group), Rp72_2 (part), Cvp72_3 (decide), Gp72_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowHd_p72_0 :
    partHeadOk lg00Cert.cfgLow [0, 312]
      ((lg00CkptLow.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 307).1.poly)
      0 128 54 0 (chunksLen [lg00LowCh_p72_0_0, lg00LowCh_p72_0_1, lg00LowCh_p72_0_2]) = true := by
  decide +kernel

theorem lg00LowPrt_p72_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 312]
      ((lg00CkptLow.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 307).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 54 [lg00LowCh_p72_0_0, lg00LowCh_p72_0_1,
        lg00LowCh_p72_0_2]) :=
  realPart_of_chunks lg00LowHd_p72_0 (ChunksOk.cons lg00LowCk_p72_0_0 (ChunksOk.cons
    lg00LowCk_p72_0_1 (ChunksOk.cons lg00LowCk_p72_0_2 ChunksOk.nil)))

theorem lg00LowCv_p72_1 :
    coverOk lg00Cert.cfgLow [0, 312] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p72_1_0 :
    groupOk lg00Cert.cfgLow [0, 312]
      ((lg00CkptLow.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 307).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p72_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 312]
      ((lg00CkptLow.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 307).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p72_2 :
    coverOk lg00Cert.cfgLow [0, 312] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p72_2_0 :
    groupOk lg00Cert.cfgLow [0, 312]
      ((lg00CkptLow.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 307).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p72_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 312]
      ((lg00CkptLow.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 307).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p72_3 :
    coverOk lg00Cert.cfgLow [0, 312] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p72_3_0 :
    groupOk lg00Cert.cfgLow [0, 312]
      ((lg00CkptLow.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 307).1.poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert
