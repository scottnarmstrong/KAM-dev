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
public import KAM.LG00Cert.Low.T62
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 63 (generated)

Pieces: Cp35_0_2 (chunk), Hp35_0 (head), Rp35_0 (part), Cvp35_1 (decide), Gp35_1_0 (group), Rp35_1
  (part), Cvp35_2 (decide), Gp35_2_0 (group), Rp35_2 (part), Cvp35_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p35_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 148] 0 60 3000 lg00LowCh_p35_0_2 = true := by
  decide +kernel

theorem lg00LowHd_p35_0 :
    partHeadOk lg00Cert.cfgLow [0, 148]
      ((lg00CkptLow.slotPair lg00Cert.weight 66).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 143).1.poly)
      0 128 60 0 (chunksLen [lg00LowCh_p35_0_0, lg00LowCh_p35_0_1, lg00LowCh_p35_0_2]) = true := by
  decide +kernel

theorem lg00LowPrt_p35_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 148]
      ((lg00CkptLow.slotPair lg00Cert.weight 66).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 143).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 60 [lg00LowCh_p35_0_0, lg00LowCh_p35_0_1,
        lg00LowCh_p35_0_2]) :=
  realPart_of_chunks lg00LowHd_p35_0 (ChunksOk.cons lg00LowCk_p35_0_0 (ChunksOk.cons
    lg00LowCk_p35_0_1 (ChunksOk.cons lg00LowCk_p35_0_2 ChunksOk.nil)))

theorem lg00LowCv_p35_1 :
    coverOk lg00Cert.cfgLow [0, 148] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p35_1_0 :
    groupOk lg00Cert.cfgLow [0, 148]
      ((lg00CkptLow.slotPair lg00Cert.weight 66).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 143).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p35_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 148]
      ((lg00CkptLow.slotPair lg00Cert.weight 66).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 143).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p35_2 :
    coverOk lg00Cert.cfgLow [0, 148] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p35_2_0 :
    groupOk lg00Cert.cfgLow [0, 148]
      ((lg00CkptLow.slotPair lg00Cert.weight 66).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 143).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p35_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 148]
      ((lg00CkptLow.slotPair lg00Cert.weight 66).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 143).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p35_3 :
    coverOk lg00Cert.cfgLow [0, 148] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
