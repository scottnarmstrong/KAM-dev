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
public import KAM.LG00Cert.Low.D27
public import KAM.LG00Cert.Low.T1815
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1816 (generated)

Pieces: Cp1123_2_3 (chunk), Cp1123_2_4 (chunk), Hp1123_2 (head), Rp1123_2 (part), Cvp1123_3
  (decide), Gp1123_3_0 (group), Rp1123_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p1123_2_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 7258] 2 78 4500 lg00LowCh_p1123_2_3 = true := by
  decide +kernel

theorem lg00LowCk_p1123_2_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 7258] 2 78 6000 lg00LowCh_p1123_2_4 = true := by
  decide +kernel

theorem lg00LowHd_p1123_2 :
    partHeadOk lg00Cert.cfgLow [0, 7258]
      ((lg00CkptLow.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7208).1.poly)
      2 128 78 0 (chunksLen [lg00LowCh_p1123_2_0, lg00LowCh_p1123_2_1, lg00LowCh_p1123_2_2,
        lg00LowCh_p1123_2_3, lg00LowCh_p1123_2_4]) = true := by
  decide +kernel

theorem lg00LowPrt_p1123_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 7258]
      ((lg00CkptLow.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7208).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 78 [lg00LowCh_p1123_2_0, lg00LowCh_p1123_2_1,
        lg00LowCh_p1123_2_2, lg00LowCh_p1123_2_3, lg00LowCh_p1123_2_4]) :=
  realPart_of_chunks lg00LowHd_p1123_2 (ChunksOk.cons lg00LowCk_p1123_2_0 (ChunksOk.cons
    lg00LowCk_p1123_2_1 (ChunksOk.cons lg00LowCk_p1123_2_2 (ChunksOk.cons lg00LowCk_p1123_2_3
    (ChunksOk.cons lg00LowCk_p1123_2_4 ChunksOk.nil)))))

theorem lg00LowCv_p1123_3 :
    coverOk lg00Cert.cfgLow [0, 7258] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p1123_3_0 :
    groupOk lg00Cert.cfgLow [0, 7258]
      ((lg00CkptLow.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7208).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p1123_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 7258]
      ((lg00CkptLow.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7208).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
