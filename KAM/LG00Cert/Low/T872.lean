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
public import KAM.LG00Cert.Low.D14
public import KAM.LG00Cert.Low.T871
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 872 (generated)

Pieces: Cp484_0_2 (chunk), Cp484_0_3 (chunk), Hp484_0 (head), Rp484_0 (part), Cvp484_1 (decide),
  Gp484_1_0 (group), Rp484_1 (part), Cvp484_2 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p484_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2798] 0 75 3000 lg00LowCh_p484_0_2 = true := by
  decide +kernel

theorem lg00LowCk_p484_0_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2798] 0 75 4500 lg00LowCh_p484_0_3 = true := by
  decide +kernel

theorem lg00LowHd_p484_0 :
    partHeadOk lg00Cert.cfgLow [0, 2798]
      ((lg00CkptLow.slotPair lg00Cert.weight 2745).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2783).1.poly)
      0 128 75 0 (chunksLen [lg00LowCh_p484_0_0, lg00LowCh_p484_0_1, lg00LowCh_p484_0_2,
        lg00LowCh_p484_0_3]) = true := by
  decide +kernel

theorem lg00LowPrt_p484_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2798]
      ((lg00CkptLow.slotPair lg00Cert.weight 2745).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2783).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 75 [lg00LowCh_p484_0_0, lg00LowCh_p484_0_1,
        lg00LowCh_p484_0_2, lg00LowCh_p484_0_3]) :=
  realPart_of_chunks lg00LowHd_p484_0 (ChunksOk.cons lg00LowCk_p484_0_0 (ChunksOk.cons
    lg00LowCk_p484_0_1 (ChunksOk.cons lg00LowCk_p484_0_2 (ChunksOk.cons lg00LowCk_p484_0_3
    ChunksOk.nil))))

theorem lg00LowCv_p484_1 :
    coverOk lg00Cert.cfgLow [0, 2798] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p484_1_0 :
    groupOk lg00Cert.cfgLow [0, 2798]
      ((lg00CkptLow.slotPair lg00Cert.weight 2745).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2783).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p484_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2798]
      ((lg00CkptLow.slotPair lg00Cert.weight 2745).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2783).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p484_2 :
    coverOk lg00Cert.cfgLow [0, 2798] 2 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
