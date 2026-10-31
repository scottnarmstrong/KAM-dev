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
public import KAM.LG00Cert.Torsion.D7

/-!
# LG00 Torsion stage, module 257 (generated)

Pieces: Cvs5_10_0_0 (decide), Gs5_10_0_0_0 (group), Rs5_10_0_0 (part), Cvs5_10_0_1 (decide),
  Gs5_10_0_1_0 (group), Rs5_10_0_1 (part), Cvs5_10_0_2 (decide), Gs5_10_0_2_0 (group), Rs5_10_0_2
  (part), Cvs5_10_0_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00TorsionCv_s5_10_0_0 :
    coverOk lg00Cert.cfgLow [4, 5, 1, 0, 0] 0 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s5_10_0_0_0 :
    groupOk lg00Cert.cfgLow [4, 5, 1, 0, 0]
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 1 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      0 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s5_10_0_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 5, 1, 0, 0]
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 1 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s5_10_0_1 :
    coverOk lg00Cert.cfgLow [4, 5, 1, 0, 0] 1 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s5_10_0_1_0 :
    groupOk lg00Cert.cfgLow [4, 5, 1, 0, 0]
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 1 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      1 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s5_10_0_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 5, 1, 0, 0]
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 1 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s5_10_0_2 :
    coverOk lg00Cert.cfgLow [4, 5, 1, 0, 0] 2 [[0]] = true := by
  decide +kernel

theorem lg00TorsionPg_s5_10_0_2_0 :
    groupOk lg00Cert.cfgLow [4, 5, 1, 0, 0]
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 1 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      2 [0] = true := by
  decide +kernel

theorem lg00TorsionPrt_s5_10_0_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [4, 5, 1, 0, 0]
      ((modelMatrixEntry (dkwModels 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
        lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc) 1 0).poly)
      ((modelMatrixEntry (gramInvModels 2 lg00Cert.gramInv lg00TEps) 0 0).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00TorsionCv_s5_10_0_3 :
    coverOk lg00Cert.cfgLow [4, 5, 1, 0, 0] 3 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
