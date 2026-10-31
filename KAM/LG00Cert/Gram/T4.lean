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
public import KAM.LG00Cert.Gram.T0
public import KAM.LG00Cert.Gram.T1
public import KAM.LG00Cert.Gram.T2
public import KAM.LG00Cert.Gram.T3

/-!
# LG00 Gram stage, module 4 (generated)

Pieces: Ve00_0 (decide), Me00_0 (product), Cve00_1_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramPv_e00_0 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [3, 0, 0, 0, 0] (dkAngleModel 2 lg00Cert.emb
      lg00Cert.weight lg00Cert.piEnc 0 0) (dkAngleModel 2 lg00Cert.emb lg00Cert.weight
      lg00Cert.piEnc 0 0) ![(chunksPart lg00Cert.weight 128 90 [lg00GramCh_e00_0_0_0,
      lg00GramCh_e00_0_0_1, lg00GramCh_e00_0_0_2, lg00GramCh_e00_0_0_3, lg00GramCh_e00_0_0_4,
      lg00GramCh_e00_0_0_5]), ([], 0), ([], 0), ([], 0)]).map fun x => x.segBeq lg00GramPm_e00_0) =
      some true := by
  decide +kernel

theorem lg00GramP_e00_0 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [3, 0, 0, 0, 0]
      (dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 0)
      (dkAngleModel 2 lg00Cert.emb lg00Cert.weight lg00Cert.piEnc 0 0)
      = lg00GramPm_e00_0 :=
  mul_eq_of_parts
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 90 [lg00GramCh_e00_0_0_0, lg00GramCh_e00_0_0_1,
      lg00GramCh_e00_0_0_2, lg00GramCh_e00_0_0_3, lg00GramCh_e00_0_0_4, lg00GramCh_e00_0_0_5]),
      ([], 0), ([], 0), ([], 0)])
    (forall_fin4 lg00GramCv_e00_0_0 lg00GramCv_e00_0_1 lg00GramCv_e00_0_2 lg00GramCv_e00_0_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00GramPg_e00_0_0_0 (AllP.cons lg00GramPg_e00_0_0_1
      (AllP.cons lg00GramPg_e00_0_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00GramPg_e00_0_1_0
      AllP.nil)) (AllP.mem (AllP.cons lg00GramPg_e00_0_2_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00GramPg_e00_0_3_0 AllP.nil)))
    (forall_fin4 lg00GramPrt_e00_0_0 lg00GramPrt_e00_0_1 lg00GramPrt_e00_0_2 lg00GramPrt_e00_0_3)
    lg00GramPv_e00_0

theorem lg00GramCv_e00_1_0 :
    coverOk lg00Cert.cfgLow [3, 0, 0, 0, 1] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
