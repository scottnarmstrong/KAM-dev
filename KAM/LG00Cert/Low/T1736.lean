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
public import KAM.LG00Cert.Low.D25
public import KAM.LG00Cert.Low.T1735
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1736 (generated)

Pieces: Cp1096_2_3 (chunk), Hp1096_2 (head), Rp1096_2 (part), Cvp1096_3 (decide), Gp1096_3_0
  (group), Rp1096_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p1096_2_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 7231] 2 75 4500 lg00LowCh_p1096_2_3 = true := by
  decide +kernel

theorem lg00LowHd_p1096_2 :
    partHeadOk lg00Cert.cfgLow [0, 7231]
      ((lg00CkptLow.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7199).1.poly)
      2 128 75 81 (chunksLen [lg00LowCh_p1096_2_0, lg00LowCh_p1096_2_1, lg00LowCh_p1096_2_2,
        lg00LowCh_p1096_2_3]) = true := by
  decide +kernel

theorem lg00LowPrt_p1096_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 7231]
      ((lg00CkptLow.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7199).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 75 [lg00LowCh_p1096_2_0, lg00LowCh_p1096_2_1,
        lg00LowCh_p1096_2_2, lg00LowCh_p1096_2_3]) :=
  realPart_of_chunks lg00LowHd_p1096_2 (ChunksOk.cons lg00LowCk_p1096_2_0 (ChunksOk.cons
    lg00LowCk_p1096_2_1 (ChunksOk.cons lg00LowCk_p1096_2_2 (ChunksOk.cons lg00LowCk_p1096_2_3
    ChunksOk.nil))))

theorem lg00LowCv_p1096_3 :
    coverOk lg00Cert.cfgLow [0, 7231] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p1096_3_0 :
    groupOk lg00Cert.cfgLow [0, 7231]
      ((lg00CkptLow.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7199).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p1096_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 7231]
      ((lg00CkptLow.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7199).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
