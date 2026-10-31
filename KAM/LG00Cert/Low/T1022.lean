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
public import KAM.LG00Cert.Low.D16
public import KAM.LG00Cert.Low.T1021
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1022 (generated)

Pieces: Cp592_2_2 (chunk), Cp592_2_3 (chunk), Cp592_2_4 (chunk), Hp592_2 (head), Rp592_2 (part),
  Cvp592_3 (decide), Gp592_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p592_2_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 3619] 2 85 3000 lg00LowCh_p592_2_2 = true := by
  decide +kernel

theorem lg00LowCk_p592_2_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 3619] 2 85 4500 lg00LowCh_p592_2_3 = true := by
  decide +kernel

theorem lg00LowCk_p592_2_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 3619] 2 85 6000 lg00LowCh_p592_2_4 = true := by
  decide +kernel

theorem lg00LowHd_p592_2 :
    partHeadOk lg00Cert.cfgLow [0, 3619]
      ((lg00CkptLow.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 3604).1.poly)
      2 128 85 0 (chunksLen [lg00LowCh_p592_2_0, lg00LowCh_p592_2_1, lg00LowCh_p592_2_2,
        lg00LowCh_p592_2_3, lg00LowCh_p592_2_4]) = true := by
  decide +kernel

theorem lg00LowPrt_p592_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 3619]
      ((lg00CkptLow.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 3604).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 85 [lg00LowCh_p592_2_0, lg00LowCh_p592_2_1,
        lg00LowCh_p592_2_2, lg00LowCh_p592_2_3, lg00LowCh_p592_2_4]) :=
  realPart_of_chunks lg00LowHd_p592_2 (ChunksOk.cons lg00LowCk_p592_2_0 (ChunksOk.cons
    lg00LowCk_p592_2_1 (ChunksOk.cons lg00LowCk_p592_2_2 (ChunksOk.cons lg00LowCk_p592_2_3
    (ChunksOk.cons lg00LowCk_p592_2_4 ChunksOk.nil)))))

theorem lg00LowCv_p592_3 :
    coverOk lg00Cert.cfgLow [0, 3619] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p592_3_0 :
    groupOk lg00Cert.cfgLow [0, 3619]
      ((lg00CkptLow.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 3604).1.poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert
