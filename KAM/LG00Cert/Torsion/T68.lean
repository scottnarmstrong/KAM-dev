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
public import KAM.LG00Cert.Torsion.D2
public import KAM.LG00Cert.Torsion.T65
public import KAM.LG00Cert.Torsion.T66
public import KAM.LG00Cert.Torsion.T67

/-!
# LG00 Torsion stage, module 68 (generated)

Pieces: Cs1_00_1_3_3 (chunk), Cs1_00_1_3_4 (chunk), Hs1_00_1_3 (head), Rs1_00_1_3 (part), Vs1_00_1
  (decide), Ms1_00_1 (product).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionCk_s1_00_1_3_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 1, 0, 0, 1] 3 84 4500 lg00TorsionCh_s1_00_1_3_3 =
      true := by
  decide +kernel

theorem lg00TorsionCk_s1_00_1_3_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [4, 1, 0, 0, 1] 3 84 6000 lg00TorsionCh_s1_00_1_3_4 =
      true := by
  decide +kernel

theorem lg00TorsionHd_s1_00_1_3 :
    partHeadOk lg00Cert.cfgLow [4, 1, 0, 0, 1]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkwModels 2 lg00Cert.emb lg00Cert.freqBox
        lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc)) 0 1).poly)
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 0).poly)
      3 128 84 0 (chunksLen [lg00TorsionCh_s1_00_1_3_0, lg00TorsionCh_s1_00_1_3_1,
        lg00TorsionCh_s1_00_1_3_2, lg00TorsionCh_s1_00_1_3_3, lg00TorsionCh_s1_00_1_3_4]) = true
    := by
  decide +kernel

theorem lg00TorsionPrt_s1_00_1_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 1, 0, 0, 1]
      ((modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkwModels 2 lg00Cert.emb lg00Cert.freqBox
        lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc)) 0 1).poly)
      ((modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 0).poly)
      3 = some (chunksPart lg00Cert.weight 128 84 [lg00TorsionCh_s1_00_1_3_0,
        lg00TorsionCh_s1_00_1_3_1, lg00TorsionCh_s1_00_1_3_2, lg00TorsionCh_s1_00_1_3_3,
        lg00TorsionCh_s1_00_1_3_4]) :=
  realPart_of_chunks lg00TorsionHd_s1_00_1_3 (ChunksOk.cons lg00TorsionCk_s1_00_1_3_0
    (ChunksOk.cons lg00TorsionCk_s1_00_1_3_1 (ChunksOk.cons lg00TorsionCk_s1_00_1_3_2
    (ChunksOk.cons lg00TorsionCk_s1_00_1_3_3 (ChunksOk.cons lg00TorsionCk_s1_00_1_3_4
    ChunksOk.nil)))))

theorem lg00TorsionPv_s1_00_1 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [4, 1, 0, 0, 1] (modelMatrixEntry (modelMatTranspose
      (2 + 2) 2 (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s lg00Cert.weight
      lg00Cert.cfgLow lg00Cert.piEnc)) 0 1) (modelMatrixEntry (dkModels 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc) 1 0) ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight
      128 84 [lg00TorsionCh_s1_00_1_3_0, lg00TorsionCh_s1_00_1_3_1, lg00TorsionCh_s1_00_1_3_2,
      lg00TorsionCh_s1_00_1_3_3, lg00TorsionCh_s1_00_1_3_4])]).map fun x => x.segBeq
      lg00TorsionPm_s1_00_1) = some true := by
  decide +kernel

theorem lg00TorsionP_s1_00_1 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [4, 1, 0, 0, 1]
      (modelMatrixEntry (modelMatTranspose (2 + 2) 2 (dkwModels 2 lg00Cert.emb lg00Cert.freqBox
        lg00Cert.params.s lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc)) 0 1)
      (modelMatrixEntry (dkModels 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc) 1 0)
      = lg00TorsionPm_s1_00_1 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0], [1], [2]]])
    (R := ![([], 0), ([], 0), ([], 0), (chunksPart lg00Cert.weight 128 84
      [lg00TorsionCh_s1_00_1_3_0, lg00TorsionCh_s1_00_1_3_1, lg00TorsionCh_s1_00_1_3_2,
      lg00TorsionCh_s1_00_1_3_3, lg00TorsionCh_s1_00_1_3_4])])
    (forall_fin4 lg00TorsionCv_s1_00_1_0 lg00TorsionCv_s1_00_1_1 lg00TorsionCv_s1_00_1_2
      lg00TorsionCv_s1_00_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00TorsionPg_s1_00_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00TorsionPg_s1_00_1_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s1_00_1_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00TorsionPg_s1_00_1_3_0 (AllP.cons
      lg00TorsionPg_s1_00_1_3_1 (AllP.cons lg00TorsionPg_s1_00_1_3_2 AllP.nil)))))
    (forall_fin4 lg00TorsionPrt_s1_00_1_0 lg00TorsionPrt_s1_00_1_1 lg00TorsionPrt_s1_00_1_2
      lg00TorsionPrt_s1_00_1_3)
    lg00TorsionPv_s1_00_1

end KAM.LG00Cert
