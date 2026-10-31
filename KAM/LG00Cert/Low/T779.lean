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
public import KAM.LG00Cert.Low.D12
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 779 (generated)

Pieces: Cp458_2_0 (chunk), Cp458_2_1 (chunk), Cp458_2_2 (chunk), Hp458_2 (head), Rp458_2 (part),
  Cvp458_3 (decide), Gp458_3_0 (group), Rp458_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p458_2_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2709] 2 58 0 lg00LowCh_p458_2_0 = true := by
  decide +kernel

theorem lg00LowCk_p458_2_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2709] 2 58 1500 lg00LowCh_p458_2_1 = true := by
  decide +kernel

theorem lg00LowCk_p458_2_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2709] 2 58 3000 lg00LowCh_p458_2_2 = true := by
  decide +kernel

theorem lg00LowHd_p458_2 :
    partHeadOk lg00Cert.cfgLow [0, 2709]
      ((lg00CkptLow.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2705).1.poly)
      2 128 58 0 (chunksLen [lg00LowCh_p458_2_0, lg00LowCh_p458_2_1, lg00LowCh_p458_2_2]) = true
    := by
  decide +kernel

theorem lg00LowPrt_p458_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2709]
      ((lg00CkptLow.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2705).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 58 [lg00LowCh_p458_2_0, lg00LowCh_p458_2_1,
        lg00LowCh_p458_2_2]) :=
  realPart_of_chunks lg00LowHd_p458_2 (ChunksOk.cons lg00LowCk_p458_2_0 (ChunksOk.cons
    lg00LowCk_p458_2_1 (ChunksOk.cons lg00LowCk_p458_2_2 ChunksOk.nil)))

theorem lg00LowCv_p458_3 :
    coverOk lg00Cert.cfgLow [0, 2709] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p458_3_0 :
    groupOk lg00Cert.cfgLow [0, 2709]
      ((lg00CkptLow.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2705).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p458_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2709]
      ((lg00CkptLow.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2705).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
