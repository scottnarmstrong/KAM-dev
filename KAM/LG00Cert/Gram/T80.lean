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
public import KAM.LG00Cert.Gram.D2
public import KAM.LG00Cert.Gram.T18
public import KAM.LG00Cert.Gram.T37
public import KAM.LG00Cert.Gram.T56
public import KAM.LG00Cert.Gram.T62
public import KAM.LG00Cert.Gram.T68
public import KAM.LG00Cert.Gram.T74
public import KAM.LG00Cert.Gram.T77
public import KAM.LG00Cert.Gram.T78
public import KAM.LG00Cert.Gram.T79
public import KAM.LG00Cert.Kernel.GramTwo

/-!
# LG00 Gram stage, module 80 (generated)

Pieces: Rt11_1_3 (part), Vt11_1 (decide), Mt11_1 (product), GT1_1 (entry), GramCheck (final).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GramPrt_t11_1_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [3, 1, 1, 1, 1]
      ((CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 1) (CertArith.ofInt 0)).poly)
      ((modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 1
        1).poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00GramPv_t11_1 :
    ((mulParts lg00Cert.weight lg00Cert.cfgLow [3, 1, 1, 1, 1] (CertModel.mk 0 (gramInvPoly
      lg00Cert.gramInv 1 1) (CertArith.ofInt 0)) (modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1],
      [lg00GramE_0_1, lg00GramE_1_1]] 1 1) ![(chunksPart lg00Cert.weight 128 65
      [lg00GramCh_t11_1_0_0, lg00GramCh_t11_1_0_1, lg00GramCh_t11_1_0_2]), ([], 0), ([], 0), ([],
      0)]).map fun x => x.segBeq lg00GramPm_t11_1) = some true := by
  decide +kernel

theorem lg00GramP_t11_1 :
    CertModel.mul lg00Cert.weight lg00Cert.cfgLow [3, 1, 1, 1, 1]
      (CertModel.mk 0 (gramInvPoly lg00Cert.gramInv 1 1) (CertArith.ofInt 0))
      (modelMatrixEntry [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]] 1 1)
      = lg00GramPm_t11_1 :=
  mul_eq_of_parts
    (G := ![[[0]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 65 [lg00GramCh_t11_1_0_0, lg00GramCh_t11_1_0_1,
      lg00GramCh_t11_1_0_2]), ([], 0), ([], 0), ([], 0)])
    (forall_fin4 lg00GramCv_t11_1_0 lg00GramCv_t11_1_1 lg00GramCv_t11_1_2 lg00GramCv_t11_1_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00GramPg_t11_1_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00GramPg_t11_1_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00GramPg_t11_1_2_0 AllP.nil))
      (AllP.mem (AllP.cons lg00GramPg_t11_1_3_0 AllP.nil)))
    (forall_fin4 lg00GramPrt_t11_1_0 lg00GramPrt_t11_1_1 lg00GramPrt_t11_1_2 lg00GramPrt_t11_1_3)
    lg00GramPv_t11_1

theorem lg00GramTq_1_1 :
    gramBGModel 2 lg00Cert.gramInv
      [[lg00GramE_0_0, lg00GramE_0_1], [lg00GramE_0_1, lg00GramE_1_1]]
      lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc 1 1 = lg00GramT_1_1 :=
  gramBGModel_two_eq lg00GramP_t11_0 lg00GramP_t11_1
    (by decide +kernel)

/-- The certified `(δ, β)` of the Gram check (generated). -/
noncomputable def lg00GramDB : LGF × LGF :=
  (⟨21081053418072650954403922688⟩, ⟨494458890350471581303765130009883213338⟩)

theorem lg00GramCheck :
    gramCheck 2 lg00Cert.emb lg00Cert.gramInv lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
      (lg00Cert.params.σB - lg00Cert.params.μ) = some lg00GramDB :=
  gramCheck_two_of lg00GramEq_0_0 lg00GramEq_0_1 lg00GramEq_1_1
    lg00GramTq_0_0 lg00GramTq_0_1 lg00GramTq_1_0 lg00GramTq_1_1
    (by decide +kernel) (by decide +kernel)

theorem lg00_checkGram : checkGram lg00Cert = true :=
  checkGram_of_gramCheck lg00GramCheck

end KAM.LG00Cert
