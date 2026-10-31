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
public import KAM.LG00Cert.Low.D5
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 311 (generated)

Pieces: Gp167_0_1 (group), Cp167_0_0 (chunk), Cp167_0_1 (chunk), Cp167_0_2 (chunk), Hp167_0 (head),
  Rp167_0 (part), Cvp167_1 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_p167_0_1 :
    groupOk lg00Cert.cfgLow [0, 849]
      ((lg00CkptLow.slotPair lg00Cert.weight 831).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 842).1.poly)
      0 [1] = true := by
  decide +kernel

theorem lg00LowCk_p167_0_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 849] 0 55 0 lg00LowCh_p167_0_0 = true := by
  decide +kernel

theorem lg00LowCk_p167_0_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 849] 0 55 1500 lg00LowCh_p167_0_1 = true := by
  decide +kernel

theorem lg00LowCk_p167_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 849] 0 55 3000 lg00LowCh_p167_0_2 = true := by
  decide +kernel

theorem lg00LowHd_p167_0 :
    partHeadOk lg00Cert.cfgLow [0, 849]
      ((lg00CkptLow.slotPair lg00Cert.weight 831).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 842).1.poly)
      0 128 55 0 (chunksLen [lg00LowCh_p167_0_0, lg00LowCh_p167_0_1, lg00LowCh_p167_0_2]) = true
    := by
  decide +kernel

theorem lg00LowPrt_p167_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 849]
      ((lg00CkptLow.slotPair lg00Cert.weight 831).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 842).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 55 [lg00LowCh_p167_0_0, lg00LowCh_p167_0_1,
        lg00LowCh_p167_0_2]) :=
  realPart_of_chunks lg00LowHd_p167_0 (ChunksOk.cons lg00LowCk_p167_0_0 (ChunksOk.cons
    lg00LowCk_p167_0_1 (ChunksOk.cons lg00LowCk_p167_0_2 ChunksOk.nil)))

theorem lg00LowCv_p167_1 :
    coverOk lg00Cert.cfgLow [0, 849] 1 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
