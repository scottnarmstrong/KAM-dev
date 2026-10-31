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
public import KAM.LG00Cert.Torsion.D0
public import KAM.LG00Cert.Torsion.D1
public import KAM.LG00Cert.Torsion.D3
public import KAM.LG00Cert.Torsion.D5
public import KAM.LG00Cert.Torsion.D6
public import KAM.LG00Cert.Torsion.T234
public import KAM.LG00Cert.Torsion.T235
public import KAM.LG00Cert.Torsion.T236

/-!
# LG00 Torsion stage, module 237 (generated)

Pieces: Cs4_10_1_3_2 (chunk), Cs4_10_1_3_3 (chunk), Hs4_10_1_3 (head), Rs4_10_1_3 (part), Vs4_10_1
  (decide), Ms4_10_1 (product).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionCk_s4_10_1_3_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 4, 1, 0, 1] 3 72 3000 lg00TorsionCh_s4_10_1_3_2 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s4_10_1_3_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 4, 1, 0, 1] 3 72 4500 lg00TorsionCh_s4_10_1_3_3 =
      true := by
  decide +kernel

theorem lg00TorsionHd_s4_10_1_3 :
    partHeadOk lg00Cert.cfgLow [4, 4, 1, 0, 1]
      ((modelMatrixEntry (lg00TS3) 1 1).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 0).poly)
      3 128 72 0 (chunksLen [lg00TorsionCh_s4_10_1_3_0, lg00TorsionCh_s4_10_1_3_1,
        lg00TorsionCh_s4_10_1_3_2, lg00TorsionCh_s4_10_1_3_3]) = true := by
  decide +kernel

theorem lg00TorsionPrt_s4_10_1_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 4, 1, 0, 1]
      ((modelMatrixEntry (lg00TS3) 1 1).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 0).poly)
      3 = some (chunksPart lg00Cert.weight 128 72 [lg00TorsionCh_s4_10_1_3_0,
        lg00TorsionCh_s4_10_1_3_1, lg00TorsionCh_s4_10_1_3_2, lg00TorsionCh_s4_10_1_3_3]) :=
  realPart_of_chunks lg00TorsionHd_s4_10_1_3 (ChunksOk.cons lg00TorsionCk_s4_10_1_3_0
    (ChunksOk.cons lg00TorsionCk_s4_10_1_3_1 (ChunksOk.cons lg00TorsionCk_s4_10_1_3_2
    (ChunksOk.cons lg00TorsionCk_s4_10_1_3_3 ChunksOk.nil))))

theorem lg00TorsionPv_s4_10_1 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 4, 1, 0, 1] (modelMatrixEntry (lg00TS3) 1 1)
      (modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 0) ![([], 0), ([], 0), ([],
      0), (chunksPart lg00Cert.weight 128 72 [lg00TorsionCh_s4_10_1_3_0, lg00TorsionCh_s4_10_1_3_1,
      lg00TorsionCh_s4_10_1_3_2, lg00TorsionCh_s4_10_1_3_3])]).map fun x => x.segBeq
      lg00TorsionPm_s4_10_1) = some true := by
  decide +kernel

theorem lg00TorsionP_s4_10_1 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 4, 1, 0, 1]
      (modelMatrixEntry (lg00TS3) 1 1)
      (modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 1 0)
      = lg00TorsionPm_s4_10_1 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 72
      [lg00TorsionCh_s4_10_1_3_0, lg00TorsionCh_s4_10_1_3_1, lg00TorsionCh_s4_10_1_3_2,
      lg00TorsionCh_s4_10_1_3_3])])
    (forall_fin4 lg00TorsionCv_s4_10_1_0 lg00TorsionCv_s4_10_1_1 lg00TorsionCv_s4_10_1_2
      lg00TorsionCv_s4_10_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s4_10_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s4_10_1_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s4_10_1_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s4_10_1_3_0 (AllP.cons
      lg00TorsionPg_s4_10_1_3_1 AllP.nil))))
    (forall_fin4 lg00TorsionPrt_s4_10_1_0 lg00TorsionPrt_s4_10_1_1 lg00TorsionPrt_s4_10_1_2
      lg00TorsionPrt_s4_10_1_3)
    lg00TorsionPv_s4_10_1

end KAM.LG00Cert
