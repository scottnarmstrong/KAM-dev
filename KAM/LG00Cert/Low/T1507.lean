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
public import KAM.LG00Cert.Low.D21
public import KAM.LG00Cert.Low.T1506
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1507 (generated)

Pieces: Cp955_0_2 (chunk), Hp955_0 (head), Rp955_0 (part), Cvp955_1 (decide), Gp955_1_0 (group),
  Rp955_1 (part), Cvp955_2 (decide), Gp955_2_0 (group), Rp955_2 (part), Cvp955_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p955_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 6234] 0 64 3000 lg00LowCh_p955_0_2 = true := by
  decide +kernel

theorem lg00LowHd_p955_0 :
    partHeadOk lg00Cert.cfgLow [0, 6234]
      ((lg00CkptLow.slotPair lg00Cert.weight 5150).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 6217).1.poly)
      0 128 64 0 (chunksLen [lg00LowCh_p955_0_0, lg00LowCh_p955_0_1, lg00LowCh_p955_0_2]) = true
    := by
  decide +kernel

theorem lg00LowPrt_p955_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 6234]
      ((lg00CkptLow.slotPair lg00Cert.weight 5150).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 6217).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 64 [lg00LowCh_p955_0_0, lg00LowCh_p955_0_1,
        lg00LowCh_p955_0_2]) :=
  realPart_of_chunks lg00LowHd_p955_0 (ChunksOk.cons lg00LowCk_p955_0_0 (ChunksOk.cons
    lg00LowCk_p955_0_1 (ChunksOk.cons lg00LowCk_p955_0_2 ChunksOk.nil)))

theorem lg00LowCv_p955_1 :
    coverOk lg00Cert.cfgLow [0, 6234] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p955_1_0 :
    groupOk lg00Cert.cfgLow [0, 6234]
      ((lg00CkptLow.slotPair lg00Cert.weight 5150).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 6217).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p955_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 6234]
      ((lg00CkptLow.slotPair lg00Cert.weight 5150).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 6217).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p955_2 :
    coverOk lg00Cert.cfgLow [0, 6234] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p955_2_0 :
    groupOk lg00Cert.cfgLow [0, 6234]
      ((lg00CkptLow.slotPair lg00Cert.weight 5150).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 6217).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p955_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 6234]
      ((lg00CkptLow.slotPair lg00Cert.weight 5150).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 6217).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p955_3 :
    coverOk lg00Cert.cfgLow [0, 6234] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
