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
public import KAM.LG00Cert.Low.D17
public import KAM.LG00Cert.Low.T1181
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1182 (generated)

Pieces: Cp714_0_2 (chunk), Hp714_0 (head), Rp714_0 (part), Cvp714_1 (decide), Gp714_1_0 (group),
  Rp714_1 (part), Cvp714_2 (decide), Gp714_2_0 (group), Rp714_2 (part), Cvp714_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p714_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 4486] 0 63 3000 lg00LowCh_p714_0_2 = true := by
  decide +kernel

theorem lg00LowHd_p714_0 :
    partHeadOk lg00Cert.cfgLow [0, 4486]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4470).1.poly)
      0 128 63 0 (chunksLen [lg00LowCh_p714_0_0, lg00LowCh_p714_0_1, lg00LowCh_p714_0_2]) = true
    := by
  decide +kernel

theorem lg00LowPrt_p714_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 4486]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4470).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 63 [lg00LowCh_p714_0_0, lg00LowCh_p714_0_1,
        lg00LowCh_p714_0_2]) :=
  realPart_of_chunks lg00LowHd_p714_0 (ChunksOk.cons lg00LowCk_p714_0_0 (ChunksOk.cons
    lg00LowCk_p714_0_1 (ChunksOk.cons lg00LowCk_p714_0_2 ChunksOk.nil)))

theorem lg00LowCv_p714_1 :
    coverOk lg00Cert.cfgLow [0, 4486] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p714_1_0 :
    groupOk lg00Cert.cfgLow [0, 4486]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4470).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p714_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 4486]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4470).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p714_2 :
    coverOk lg00Cert.cfgLow [0, 4486] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p714_2_0 :
    groupOk lg00Cert.cfgLow [0, 4486]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4470).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p714_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 4486]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4470).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p714_3 :
    coverOk lg00Cert.cfgLow [0, 4486] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
