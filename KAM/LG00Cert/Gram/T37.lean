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
public import KAM.LG00Cert.Gram.D1
public import KAM.LG00Cert.Gram.T23
public import KAM.LG00Cert.Gram.T28
public import KAM.LG00Cert.Gram.T32
public import KAM.LG00Cert.Gram.T33
public import KAM.LG00Cert.Gram.T34
public import KAM.LG00Cert.Gram.T35
public import KAM.LG00Cert.Gram.T36
public import KAM.LG00Cert.Kernel.GramTwo

/-!
# LG00 Gram stage, module 37 (generated)

Pieces: Ve01_3 (decide), Me01_3 (product), GE0_1 (entry), Cve11_0_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramPv_e01_3 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [3, 0, 0, 1, 3] (dkActionModel 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc 1 0) (dkActionModel 2 lg00Cert.emb lg00Cert.weight
      lg00Cert.piEnc 1 1) ![([], 0), (chunksPart lg00Cert.weight 128 90 [lg00GramCh_e01_3_1_0,
      lg00GramCh_e01_3_1_1, lg00GramCh_e01_3_1_2, lg00GramCh_e01_3_1_3, lg00GramCh_e01_3_1_4,
      lg00GramCh_e01_3_1_5]), ([], 0), ([], 0)]).map fun x => x.segBeq lg00GramPm_e01_3) = some
      true := by
  decide +kernel

theorem lg00GramP_e01_3 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [3, 0, 0, 1, 3]
      (dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 0)
      (dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 1)
      = lg00GramPm_e01_3 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0], [1], [2]], [[0]], [[0]]])
    (R := ![([], 0), (chunksPart lg00Cert.weight 128 90 [lg00GramCh_e01_3_1_0,
      lg00GramCh_e01_3_1_1, lg00GramCh_e01_3_1_2, lg00GramCh_e01_3_1_3, lg00GramCh_e01_3_1_4,
      lg00GramCh_e01_3_1_5]), ([], 0), ([], 0)])
    (forall_fin4 lg00GramCv_e01_3_0 lg00GramCv_e01_3_1 lg00GramCv_e01_3_2 lg00GramCv_e01_3_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00GramPg_e01_3_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00GramPg_e01_3_1_0 (AllP.cons lg00GramPg_e01_3_1_1 (AllP.cons lg00GramPg_e01_3_1_2
      AllP.nil)))) (AllP.mem (AllP.cons lg00GramPg_e01_3_2_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00GramPg_e01_3_3_0 AllP.nil)))
    (forall_fin4 lg00GramPrt_e01_3_0 lg00GramPrt_e01_3_1 lg00GramPrt_e01_3_2 lg00GramPrt_e01_3_3)
    lg00GramPv_e01_3

theorem lg00GramEq_0_1 :
    gramEntryModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc 0 1 =
      lg00GramE_0_1 :=
  gramEntryModel_two_eq lg00GramP_e01_0 lg00GramP_e01_1 lg00GramP_e01_2 lg00GramP_e01_3
    (by decide +kernel)

theorem lg00GramCv_e11_0_0 :
    coverOk lg00Cert.cfgLow [3, 0, 1, 1, 0] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
