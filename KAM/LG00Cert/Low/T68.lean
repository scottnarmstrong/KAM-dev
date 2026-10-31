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
public import KAM.LG00Cert.Low.D1
public import KAM.LG00Cert.Low.T67
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 68 (generated)

Pieces: Cp36_2_2 (chunk), Cp36_2_3 (chunk), Cp36_2_4 (chunk), Hp36_2 (head), Rp36_2 (part), Cvp36_3
  (decide), Gp36_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p36_2_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 149] 2 83 3000 lg00LowCh_p36_2_2 = true := by
  decide +kernel

theorem lg00LowCk_p36_2_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 149] 2 83 4500 lg00LowCh_p36_2_3 = true := by
  decide +kernel

theorem lg00LowCk_p36_2_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 149] 2 83 6000 lg00LowCh_p36_2_4 = true := by
  decide +kernel

theorem lg00LowHd_p36_2 :
    partHeadOk lg00Cert.cfgLow [0, 149]
      ((lg00CkptLow.slotPair lg00Cert.weight 69).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 142).1.poly)
      2 128 83 0 (chunksLen [lg00LowCh_p36_2_0, lg00LowCh_p36_2_1, lg00LowCh_p36_2_2,
        lg00LowCh_p36_2_3, lg00LowCh_p36_2_4]) = true := by
  decide +kernel

theorem lg00LowPrt_p36_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 149]
      ((lg00CkptLow.slotPair lg00Cert.weight 69).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 142).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 83 [lg00LowCh_p36_2_0, lg00LowCh_p36_2_1,
        lg00LowCh_p36_2_2, lg00LowCh_p36_2_3, lg00LowCh_p36_2_4]) :=
  realPart_of_chunks lg00LowHd_p36_2 (ChunksOk.cons lg00LowCk_p36_2_0 (ChunksOk.cons
    lg00LowCk_p36_2_1 (ChunksOk.cons lg00LowCk_p36_2_2 (ChunksOk.cons lg00LowCk_p36_2_3
    (ChunksOk.cons lg00LowCk_p36_2_4 ChunksOk.nil)))))

theorem lg00LowCv_p36_3 :
    coverOk lg00Cert.cfgLow [0, 149] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p36_3_0 :
    groupOk lg00Cert.cfgLow [0, 149]
      ((lg00CkptLow.slotPair lg00Cert.weight 69).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 142).1.poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert
