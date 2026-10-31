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
public import KAM.LG00Cert.Low.D24
public import KAM.LG00Cert.Low.T1693
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1694 (generated)

Pieces: Cp1084_0_2 (chunk), Hp1084_0 (head), Rp1084_0 (part), Cvp1084_1 (decide), Gp1084_1_0
  (group), Rp1084_1 (part), Cvp1084_2 (decide), Gp1084_2_0 (group), Rp1084_2 (part), Cvp1084_3
  (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p1084_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 7162] 0 63 3000 lg00LowCh_p1084_0_2 = true := by
  decide +kernel

theorem lg00LowHd_p1084_0 :
    partHeadOk lg00Cert.cfgLow [0, 7162]
      ((lg00CkptLow.slotPair lg00Cert.weight 6350).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7146).1.poly)
      0 128 63 0 (chunksLen [lg00LowCh_p1084_0_0, lg00LowCh_p1084_0_1, lg00LowCh_p1084_0_2]) = true
    := by
  decide +kernel

theorem lg00LowPrt_p1084_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 7162]
      ((lg00CkptLow.slotPair lg00Cert.weight 6350).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7146).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 63 [lg00LowCh_p1084_0_0, lg00LowCh_p1084_0_1,
        lg00LowCh_p1084_0_2]) :=
  realPart_of_chunks lg00LowHd_p1084_0 (ChunksOk.cons lg00LowCk_p1084_0_0 (ChunksOk.cons
    lg00LowCk_p1084_0_1 (ChunksOk.cons lg00LowCk_p1084_0_2 ChunksOk.nil)))

theorem lg00LowCv_p1084_1 :
    coverOk lg00Cert.cfgLow [0, 7162] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p1084_1_0 :
    groupOk lg00Cert.cfgLow [0, 7162]
      ((lg00CkptLow.slotPair lg00Cert.weight 6350).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7146).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p1084_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 7162]
      ((lg00CkptLow.slotPair lg00Cert.weight 6350).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7146).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p1084_2 :
    coverOk lg00Cert.cfgLow [0, 7162] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p1084_2_0 :
    groupOk lg00Cert.cfgLow [0, 7162]
      ((lg00CkptLow.slotPair lg00Cert.weight 6350).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7146).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p1084_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 7162]
      ((lg00CkptLow.slotPair lg00Cert.weight 6350).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7146).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p1084_3 :
    coverOk lg00Cert.cfgLow [0, 7162] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
