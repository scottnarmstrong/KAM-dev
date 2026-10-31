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
public import KAM.LG00Cert.Low.D8
public import KAM.LG00Cert.Low.T522
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 523 (generated)

Pieces: Cp302_2_2 (chunk), Hp302_2 (head), Rp302_2 (part), Cvp302_3 (decide), Gp302_3_0 (group),
  Rp302_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p302_2_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 1730] 2 63 3000 lg00LowCh_p302_2_2 = true := by
  decide +kernel

theorem lg00LowHd_p302_2 :
    partHeadOk lg00Cert.cfgLow [0, 1730]
      ((lg00CkptLow.slotPair lg00Cert.weight 1650).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1726).1.poly)
      2 128 63 0 (chunksLen [lg00LowCh_p302_2_0, lg00LowCh_p302_2_1, lg00LowCh_p302_2_2]) = true
    := by
  decide +kernel

theorem lg00LowPrt_p302_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1730]
      ((lg00CkptLow.slotPair lg00Cert.weight 1650).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1726).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 63 [lg00LowCh_p302_2_0, lg00LowCh_p302_2_1,
        lg00LowCh_p302_2_2]) :=
  realPart_of_chunks lg00LowHd_p302_2 (ChunksOk.cons lg00LowCk_p302_2_0 (ChunksOk.cons
    lg00LowCk_p302_2_1 (ChunksOk.cons lg00LowCk_p302_2_2 ChunksOk.nil)))

theorem lg00LowCv_p302_3 :
    coverOk lg00Cert.cfgLow [0, 1730] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p302_3_0 :
    groupOk lg00Cert.cfgLow [0, 1730]
      ((lg00CkptLow.slotPair lg00Cert.weight 1650).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1726).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p302_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1730]
      ((lg00CkptLow.slotPair lg00Cert.weight 1650).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1726).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
