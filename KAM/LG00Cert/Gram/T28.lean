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
public import KAM.LG00Cert.Gram.D0
public import KAM.LG00Cert.Gram.T23
public import KAM.LG00Cert.Gram.T24
public import KAM.LG00Cert.Gram.T25
public import KAM.LG00Cert.Gram.T26
public import KAM.LG00Cert.Gram.T27

/-!
# LG00 Gram stage, module 28 (generated)

Pieces: Ve01_1 (decide), Me01_1 (product), Cve01_2_0 (decide), Ge01_2_0_0 (group), Re01_2_0 (part),
  Cve01_2_1 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramPv_e01_1 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [3, 0, 0, 1, 1] (dkAngleModel 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc 1 0) (dkAngleModel 2 lg00Cert.emb lg00Cert.weight
      lg00Cert.piEnc 1 1) ![(chunksPart lg00Cert.weight 128 90 [lg00GramCh_e01_1_0_0,
      lg00GramCh_e01_1_0_1, lg00GramCh_e01_1_0_2, lg00GramCh_e01_1_0_3, lg00GramCh_e01_1_0_4,
      lg00GramCh_e01_1_0_5]), ([], 0), ([], 0), ([], 0)]).map fun x => x.segBeq lg00GramPm_e01_1) =
      some true := by
  decide +kernel

theorem lg00GramP_e01_1 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [3, 0, 0, 1, 1]
      (dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 0)
      (dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1)
      = lg00GramPm_e01_1 :=
  mul_eq_of_parts
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 90 [lg00GramCh_e01_1_0_0, lg00GramCh_e01_1_0_1,
      lg00GramCh_e01_1_0_2, lg00GramCh_e01_1_0_3, lg00GramCh_e01_1_0_4, lg00GramCh_e01_1_0_5]),
      ([], 0), ([], 0), ([], 0)])
    (forall_fin4 lg00GramCv_e01_1_0 lg00GramCv_e01_1_1 lg00GramCv_e01_1_2 lg00GramCv_e01_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00GramPg_e01_1_0_0 (AllP.cons lg00GramPg_e01_1_0_1
      (AllP.cons lg00GramPg_e01_1_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00GramPg_e01_1_1_0
      AllP.nil)) (AllP.mem (AllP.cons lg00GramPg_e01_1_2_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00GramPg_e01_1_3_0 AllP.nil)))
    (forall_fin4 lg00GramPrt_e01_1_0 lg00GramPrt_e01_1_1 lg00GramPrt_e01_1_2 lg00GramPrt_e01_1_3)
    lg00GramPv_e01_1

theorem lg00GramCv_e01_2_0 :
    coverOk lg00Cert.cfgLow [3, 0, 0, 1, 2] 0 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_e01_2_0_0 :
    groupOk lg00Cert.cfgLow [3, 0, 0, 1, 2]
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 0).poly)
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00GramPrt_e01_2_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 0, 0, 1, 2]
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 0).poly)
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00GramCv_e01_2_1 :
    coverOk lg00Cert.cfgLow [3, 0, 0, 1, 2] 1 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
