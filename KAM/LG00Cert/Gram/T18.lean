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
public import KAM.LG00Cert.Gram.T13
public import KAM.LG00Cert.Gram.T14
public import KAM.LG00Cert.Gram.T15
public import KAM.LG00Cert.Gram.T16
public import KAM.LG00Cert.Gram.T17
public import KAM.LG00Cert.Gram.T4
public import KAM.LG00Cert.Gram.T9
public import KAM.LG00Cert.Kernel.GramTwo

/-!
# LG00 Gram stage, module 18 (generated)

Pieces: Ve00_3 (decide), Me00_3 (product), GE0_0 (entry), Cve01_0_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramPv_e00_3 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [3, 0, 0, 0, 3] (dkActionModel 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc 1 0) (dkActionModel 2 lg00Cert.emb lg00Cert.weight
      lg00Cert.piEnc 1 0) ![([], 0), (chunksPart lg00Cert.weight 128 90 [lg00GramCh_e00_3_1_0,
      lg00GramCh_e00_3_1_1, lg00GramCh_e00_3_1_2, lg00GramCh_e00_3_1_3, lg00GramCh_e00_3_1_4,
      lg00GramCh_e00_3_1_5]), ([], 0), ([], 0)]).map fun x => x.segBeq lg00GramPm_e00_3) = some
      true := by
  decide +kernel

theorem lg00GramP_e00_3 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [3, 0, 0, 0, 3]
      (dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 0)
      (dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 1 0)
      = lg00GramPm_e00_3 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0], [1], [2]], [[0]], [[0]]])
    (R := ![([], 0), (chunksPart lg00Cert.weight 128 90 [lg00GramCh_e00_3_1_0,
      lg00GramCh_e00_3_1_1, lg00GramCh_e00_3_1_2, lg00GramCh_e00_3_1_3, lg00GramCh_e00_3_1_4,
      lg00GramCh_e00_3_1_5]), ([], 0), ([], 0)])
    (forall_fin4 lg00GramCv_e00_3_0 lg00GramCv_e00_3_1 lg00GramCv_e00_3_2 lg00GramCv_e00_3_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00GramPg_e00_3_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00GramPg_e00_3_1_0 (AllP.cons lg00GramPg_e00_3_1_1 (AllP.cons lg00GramPg_e00_3_1_2
      AllP.nil)))) (AllP.mem (AllP.cons lg00GramPg_e00_3_2_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00GramPg_e00_3_3_0 AllP.nil)))
    (forall_fin4 lg00GramPrt_e00_3_0 lg00GramPrt_e00_3_1 lg00GramPrt_e00_3_2 lg00GramPrt_e00_3_3)
    lg00GramPv_e00_3

theorem lg00GramEq_0_0 :
    gramEntryModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc 0 0 =
      lg00GramE_0_0 :=
  gramEntryModel_two_eq lg00GramP_e00_0 lg00GramP_e00_1 lg00GramP_e00_2 lg00GramP_e00_3
    (by decide +kernel)

theorem lg00GramCv_e01_0_0 :
    coverOk lg00Cert.cfgLow [3, 0, 0, 1, 0] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
