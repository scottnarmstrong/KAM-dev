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
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 662 (generated)

Pieces: Gp408_2_1 (group), Cp408_2_0 (chunk), Cp408_2_1 (chunk), Cp408_2_2 (chunk), Hp408_2 (head),
  Rp408_2 (part), Cvp408_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_p408_2_1 :
    groupOk lg00Cert.cfgLow [0, 2430]
      ((lg00CkptLow.slotPair lg00Cert.weight 1777).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2415).1.poly)
      2 [1] = true := by
  decide +kernel

theorem lg00LowCk_p408_2_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2430] 2 59 0 lg00LowCh_p408_2_0 = true := by
  decide +kernel

theorem lg00LowCk_p408_2_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2430] 2 59 1500 lg00LowCh_p408_2_1 = true := by
  decide +kernel

theorem lg00LowCk_p408_2_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2430] 2 59 3000 lg00LowCh_p408_2_2 = true := by
  decide +kernel

theorem lg00LowHd_p408_2 :
    partHeadOk lg00Cert.cfgLow [0, 2430]
      ((lg00CkptLow.slotPair lg00Cert.weight 1777).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2415).1.poly)
      2 128 59 0 (chunksLen [lg00LowCh_p408_2_0, lg00LowCh_p408_2_1, lg00LowCh_p408_2_2]) = true
    := by
  decide +kernel

theorem lg00LowPrt_p408_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2430]
      ((lg00CkptLow.slotPair lg00Cert.weight 1777).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2415).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 59 [lg00LowCh_p408_2_0, lg00LowCh_p408_2_1,
        lg00LowCh_p408_2_2]) :=
  realPart_of_chunks lg00LowHd_p408_2 (ChunksOk.cons lg00LowCk_p408_2_0 (ChunksOk.cons
    lg00LowCk_p408_2_1 (ChunksOk.cons lg00LowCk_p408_2_2 ChunksOk.nil)))

theorem lg00LowCv_p408_3 :
    coverOk lg00Cert.cfgLow [0, 2430] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
