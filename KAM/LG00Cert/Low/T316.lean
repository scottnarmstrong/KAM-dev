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
public import KAM.LG00Cert.Low.D6
public import KAM.LG00Cert.Low.T315
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 316 (generated)

Pieces: Cp169_0_3 (chunk), Cp169_0_4 (chunk), Hp169_0 (head), Rp169_0 (part), Cvp169_1 (decide),
  Gp169_1_0 (group), Rp169_1 (part), Cvp169_2 (decide), Gp169_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p169_0_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 851] 0 78 4500 lg00LowCh_p169_0_3 = true := by
  decide +kernel

theorem lg00LowCk_p169_0_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 851] 0 78 6000 lg00LowCh_p169_0_4 = true := by
  decide +kernel

theorem lg00LowHd_p169_0 :
    partHeadOk lg00Cert.cfgLow [0, 851]
      ((lg00CkptLow.slotPair lg00Cert.weight 831).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 845).1.poly)
      0 128 78 0 (chunksLen [lg00LowCh_p169_0_0, lg00LowCh_p169_0_1, lg00LowCh_p169_0_2,
        lg00LowCh_p169_0_3, lg00LowCh_p169_0_4]) = true := by
  decide +kernel

theorem lg00LowPrt_p169_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 851]
      ((lg00CkptLow.slotPair lg00Cert.weight 831).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 845).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 78 [lg00LowCh_p169_0_0, lg00LowCh_p169_0_1,
        lg00LowCh_p169_0_2, lg00LowCh_p169_0_3, lg00LowCh_p169_0_4]) :=
  realPart_of_chunks lg00LowHd_p169_0 (ChunksOk.cons lg00LowCk_p169_0_0 (ChunksOk.cons
    lg00LowCk_p169_0_1 (ChunksOk.cons lg00LowCk_p169_0_2 (ChunksOk.cons lg00LowCk_p169_0_3
    (ChunksOk.cons lg00LowCk_p169_0_4 ChunksOk.nil)))))

theorem lg00LowCv_p169_1 :
    coverOk lg00Cert.cfgLow [0, 851] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p169_1_0 :
    groupOk lg00Cert.cfgLow [0, 851]
      ((lg00CkptLow.slotPair lg00Cert.weight 831).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 845).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p169_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 851]
      ((lg00CkptLow.slotPair lg00Cert.weight 831).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 845).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p169_2 :
    coverOk lg00Cert.cfgLow [0, 851] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p169_2_0 :
    groupOk lg00Cert.cfgLow [0, 851]
      ((lg00CkptLow.slotPair lg00Cert.weight 831).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 845).1.poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
