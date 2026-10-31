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
public import KAM.LG00Cert.Gram.D1
public import KAM.LG00Cert.Gram.T47
public import KAM.LG00Cert.Gram.T48
public import KAM.LG00Cert.Gram.T49
public import KAM.LG00Cert.Gram.T50

/-!
# LG00 Gram stage, module 51 (generated)

Pieces: Re11_2_2 (part), Cve11_2_3 (decide), Ge11_2_3_0 (group), Re11_2_3 (part), Ve11_2 (decide),
  Me11_2 (product).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramPrt_e11_2_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 0, 1, 1, 2]
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00GramCv_e11_2_3 :
    coverOk lg00Cert.cfgLow [3, 0, 1, 1, 2] 3 [[0]] = true := by
  decide +kernel

theorem lg00GramPg_e11_2_3_0 :
    groupOk lg00Cert.cfgLow [3, 0, 1, 1, 2]
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00GramPrt_e11_2_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 0, 1, 1, 2]
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      ((dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00GramPv_e11_2 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [3, 0, 1, 1, 2] (dkActionModel 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc 0 1) (dkActionModel 2 lg00Cert.emb lg00Cert.weight
      lg00Cert.piEnc 0 1) ![([], 0), (chunksPart lg00Cert.weight 128 90 [lg00GramCh_e11_2_1_0,
      lg00GramCh_e11_2_1_1, lg00GramCh_e11_2_1_2, lg00GramCh_e11_2_1_3, lg00GramCh_e11_2_1_4,
      lg00GramCh_e11_2_1_5]), ([], 0), ([], 0)]).map fun x => x.segBeq lg00GramPm_e11_2) = some
      true := by
  decide +kernel

theorem lg00GramP_e11_2 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [3, 0, 1, 1, 2]
      (dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1)
      (dkActionModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 1)
      = lg00GramPm_e11_2 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0], [1], [2]], [[0]], [[0]]])
    (R := ![([], 0), (chunksPart lg00Cert.weight 128 90 [lg00GramCh_e11_2_1_0,
      lg00GramCh_e11_2_1_1, lg00GramCh_e11_2_1_2, lg00GramCh_e11_2_1_3, lg00GramCh_e11_2_1_4,
      lg00GramCh_e11_2_1_5]), ([], 0), ([], 0)])
    (forall_fin4 lg00GramCv_e11_2_0 lg00GramCv_e11_2_1 lg00GramCv_e11_2_2 lg00GramCv_e11_2_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00GramPg_e11_2_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00GramPg_e11_2_1_0 (AllP.cons lg00GramPg_e11_2_1_1 (AllP.cons lg00GramPg_e11_2_1_2
      AllP.nil)))) (AllP.mem (AllP.cons lg00GramPg_e11_2_2_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00GramPg_e11_2_3_0 AllP.nil)))
    (forall_fin4 lg00GramPrt_e11_2_0 lg00GramPrt_e11_2_1 lg00GramPrt_e11_2_2 lg00GramPrt_e11_2_3)
    lg00GramPv_e11_2

end KAM.LG00Cert
