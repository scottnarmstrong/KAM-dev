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
public import KAM.LG00Cert.Low.D4
public import KAM.LG00Cert.Low.T271
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 272 (generated)

Pieces: Cp151_0_2 (chunk), Hp151_0 (head), Rp151_0 (part), Cvp151_1 (decide), Gp151_1_0 (group),
  Rp151_1 (part), Cvp151_2 (decide), Gp151_2_0 (group), Rp151_2 (part), Cvp151_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p151_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 752] 0 63 3000 lg00LowCh_p151_0_2 = true := by
  decide +kernel

theorem lg00LowHd_p151_0 :
    partHeadOk lg00Cert.cfgLow [0, 752]
      ((lg00CkptLow.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 733).1.poly)
      0 128 63 0 (chunksLen [lg00LowCh_p151_0_0, lg00LowCh_p151_0_1, lg00LowCh_p151_0_2]) = true
    := by
  decide +kernel

theorem lg00LowPrt_p151_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 752]
      ((lg00CkptLow.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 733).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 63 [lg00LowCh_p151_0_0, lg00LowCh_p151_0_1,
        lg00LowCh_p151_0_2]) :=
  realPart_of_chunks lg00LowHd_p151_0 (ChunksOk.cons lg00LowCk_p151_0_0 (ChunksOk.cons
    lg00LowCk_p151_0_1 (ChunksOk.cons lg00LowCk_p151_0_2 ChunksOk.nil)))

theorem lg00LowCv_p151_1 :
    coverOk lg00Cert.cfgLow [0, 752] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p151_1_0 :
    groupOk lg00Cert.cfgLow [0, 752]
      ((lg00CkptLow.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 733).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p151_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 752]
      ((lg00CkptLow.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 733).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p151_2 :
    coverOk lg00Cert.cfgLow [0, 752] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p151_2_0 :
    groupOk lg00Cert.cfgLow [0, 752]
      ((lg00CkptLow.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 733).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p151_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 752]
      ((lg00CkptLow.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 733).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p151_3 :
    coverOk lg00Cert.cfgLow [0, 752] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
