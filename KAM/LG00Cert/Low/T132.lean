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
public import KAM.LG00Cert.Low.D2
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 132 (generated)

Pieces: Gp73_2_1 (group), Cp73_2_0 (chunk), Cp73_2_1 (chunk), Cp73_2_2 (chunk), Hp73_2 (head),
  Rp73_2 (part), Cvp73_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_p73_2_1 :
    groupOk lg00Cert.cfgLow [0, 313]
      ((lg00CkptLow.slotPair lg00Cert.weight 189).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 306).1.poly)
      2 [1] = true := by
  decide +kernel

theorem lg00LowCk_p73_2_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 313] 2 61 0 lg00LowCh_p73_2_0 = true := by
  decide +kernel

theorem lg00LowCk_p73_2_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 313] 2 61 1500 lg00LowCh_p73_2_1 = true := by
  decide +kernel

theorem lg00LowCk_p73_2_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 313] 2 61 3000 lg00LowCh_p73_2_2 = true := by
  decide +kernel

theorem lg00LowHd_p73_2 :
    partHeadOk lg00Cert.cfgLow [0, 313]
      ((lg00CkptLow.slotPair lg00Cert.weight 189).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 306).1.poly)
      2 128 61 0 (chunksLen [lg00LowCh_p73_2_0, lg00LowCh_p73_2_1, lg00LowCh_p73_2_2]) = true := by
  decide +kernel

theorem lg00LowPrt_p73_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 313]
      ((lg00CkptLow.slotPair lg00Cert.weight 189).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 306).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 61 [lg00LowCh_p73_2_0, lg00LowCh_p73_2_1,
        lg00LowCh_p73_2_2]) :=
  realPart_of_chunks lg00LowHd_p73_2 (ChunksOk.cons lg00LowCk_p73_2_0 (ChunksOk.cons
    lg00LowCk_p73_2_1 (ChunksOk.cons lg00LowCk_p73_2_2 ChunksOk.nil)))

theorem lg00LowCv_p73_3 :
    coverOk lg00Cert.cfgLow [0, 313] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
