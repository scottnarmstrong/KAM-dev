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
public import KAM.LG00Cert.Low.D29
public import KAM.LG00Cert.Low.T1886
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1887 (generated)

Pieces: Cp1150_0_2 (chunk), Cp1150_0_3 (chunk), Cp1150_0_4 (chunk), Hp1150_0 (head), Rp1150_0
  (part), Cvp1150_1 (decide), Gp1150_1_0 (group), Rp1150_1 (part), Cvp1150_2 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p1150_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 7288] 0 79 3000 lg00LowCh_p1150_0_2 = true := by
  decide +kernel

theorem lg00LowCk_p1150_0_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 7288] 0 79 4500 lg00LowCh_p1150_0_3 = true := by
  decide +kernel

theorem lg00LowCk_p1150_0_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 7288] 0 79 6000 lg00LowCh_p1150_0_4 = true := by
  decide +kernel

theorem lg00LowHd_p1150_0 :
    partHeadOk lg00Cert.cfgLow [0, 7288]
      ((lg00CkptLow.slotPair lg00Cert.weight 2809).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 6295).1.poly)
      0 128 79 0 (chunksLen [lg00LowCh_p1150_0_0, lg00LowCh_p1150_0_1, lg00LowCh_p1150_0_2,
        lg00LowCh_p1150_0_3, lg00LowCh_p1150_0_4]) = true := by
  decide +kernel

theorem lg00LowPrt_p1150_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 7288]
      ((lg00CkptLow.slotPair lg00Cert.weight 2809).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 6295).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 79 [lg00LowCh_p1150_0_0, lg00LowCh_p1150_0_1,
        lg00LowCh_p1150_0_2, lg00LowCh_p1150_0_3, lg00LowCh_p1150_0_4]) :=
  realPart_of_chunks lg00LowHd_p1150_0 (ChunksOk.cons lg00LowCk_p1150_0_0 (ChunksOk.cons
    lg00LowCk_p1150_0_1 (ChunksOk.cons lg00LowCk_p1150_0_2 (ChunksOk.cons lg00LowCk_p1150_0_3
    (ChunksOk.cons lg00LowCk_p1150_0_4 ChunksOk.nil)))))

theorem lg00LowCv_p1150_1 :
    coverOk lg00Cert.cfgLow [0, 7288] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p1150_1_0 :
    groupOk lg00Cert.cfgLow [0, 7288]
      ((lg00CkptLow.slotPair lg00Cert.weight 2809).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 6295).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p1150_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 7288]
      ((lg00CkptLow.slotPair lg00Cert.weight 2809).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 6295).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p1150_2 :
    coverOk lg00Cert.cfgLow [0, 7288] 2 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
