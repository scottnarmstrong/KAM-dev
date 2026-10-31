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
public import KAM.LG00Cert.Low.D10
public import KAM.LG00Cert.Low.T689
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 690 (generated)

Pieces: Cp415_0_2 (chunk), Hp415_0 (head), Rp415_0 (part), Cvp415_1 (decide), Gp415_1_0 (group),
  Rp415_1 (part), Cvp415_2 (decide), Gp415_2_0 (group), Rp415_2 (part), Cvp415_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p415_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2437] 0 59 3000 lg00LowCh_p415_0_2 = true := by
  decide +kernel

theorem lg00LowHd_p415_0 :
    partHeadOk lg00Cert.cfgLow [0, 2437]
      ((lg00CkptLow.slotPair lg00Cert.weight 1777).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2418).1.poly)
      0 128 59 0 (chunksLen [lg00LowCh_p415_0_0, lg00LowCh_p415_0_1, lg00LowCh_p415_0_2]) = true
    := by
  decide +kernel

theorem lg00LowPrt_p415_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2437]
      ((lg00CkptLow.slotPair lg00Cert.weight 1777).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2418).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 59 [lg00LowCh_p415_0_0, lg00LowCh_p415_0_1,
        lg00LowCh_p415_0_2]) :=
  realPart_of_chunks lg00LowHd_p415_0 (ChunksOk.cons lg00LowCk_p415_0_0 (ChunksOk.cons
    lg00LowCk_p415_0_1 (ChunksOk.cons lg00LowCk_p415_0_2 ChunksOk.nil)))

theorem lg00LowCv_p415_1 :
    coverOk lg00Cert.cfgLow [0, 2437] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p415_1_0 :
    groupOk lg00Cert.cfgLow [0, 2437]
      ((lg00CkptLow.slotPair lg00Cert.weight 1777).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2418).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p415_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2437]
      ((lg00CkptLow.slotPair lg00Cert.weight 1777).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2418).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p415_2 :
    coverOk lg00Cert.cfgLow [0, 2437] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p415_2_0 :
    groupOk lg00Cert.cfgLow [0, 2437]
      ((lg00CkptLow.slotPair lg00Cert.weight 1777).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2418).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p415_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2437]
      ((lg00CkptLow.slotPair lg00Cert.weight 1777).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2418).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p415_3 :
    coverOk lg00Cert.cfgLow [0, 2437] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
