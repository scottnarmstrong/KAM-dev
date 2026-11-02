/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.TP.Data.DCoeffs
public import LG00.Ham
public import LG00.TP.Data.W0
public import LG00.TP.Data.W1
public import LG00.TP.Data.W2
public import LG00.TP.Data.W3
public import LG00.TP.Data.W4
public import LG00.TP.Data.W5
public import LG00.TP.Data.W6
public import LG00.TP.Data.W7
public import LG00.TP.Data.W8
public import LG00.TP.Data.E0
public import LG00.TP.Data.A0
public import LG00.TP.Data.A1
public import LG00.TP.Data.A2
public import LG00.TP.Data.A3
public import LG00.TP.Data.A4
public import LG00.TP.Data.A5
public import LG00.TP.Data.A6
public import LG00.TP.Data.A7
public import LG00.TP.Data.A8
public import LG00.TP.Data.A9
public import LG00.TP.Data.A10
public import LG00.TP.Data.A11
public import LG00.TP.Data.A12
public import LG00.TP.Data.A13
public import LG00.TP.Data.A14
public import LG00.TP.Data.A15
public import LG00.TP.Data.A16
public import LG00.TP.Data.A17
public import LG00.TP.Data.A18
public import LG00.TP.Data.A19
public import LG00.TP.Data.A20
public import LG00.TP.Data.A21
public import LG00.TP.Data.A22
public import LG00.TP.Data.A23
public import LG00.TP.Data.A24
public import LG00.TP.Data.A25
public import LG00.TP.Data.A26
public import LG00.TP.Data.A27
public import LG00.TP.Data.A28
public import LG00.TP.Data.A29
public import LG00.TP.Data.A30
public import LG00.TP.Data.A31
public import LG00.TP.Data.A32
public import LG00.TP.Data.A33
public import LG00.TP.Data.A34
public import LG00.TP.Data.A35
public import LG00.TP.Data.A36
public import LG00.TP.Data.A37
public import LG00.TP.Data.A38
public import LG00.TP.Data.A39
public import LG00.TP.Data.A40
public import LG00.TP.Data.A41
public import LG00.TP.Data.A42
public import LG00.TP.Data.A43
public import LG00.TP.Data.A44
public import LG00.TP.Data.A45
public import LG00.TP.Data.A46
public import LG00.TP.Data.A47
public import LG00.TP.Data.A48
public import LG00.TP.Data.A49
public import LG00.TP.Data.A50
public import LG00.TP.Data.A51
public import LG00.TP.Data.A52
public import LG00.TP.Data.A53
public import LG00.TP.Data.A54
public import LG00.TP.Data.A55
public import LG00.TP.Data.A56
public import LG00.TP.Data.A57
public import LG00.TP.Data.A58
public import LG00.TP.Data.A59
public import LG00.TP.Data.A60
public import LG00.TP.Data.A61
public import LG00.TP.Data.A62
public import LG00.TP.Data.A63
public import LG00.TP.Data.A64
public import LG00.TP.Data.A65
public import LG00.TP.Data.A66
public import LG00.TP.Data.A67
public import LG00.TP.Data.A68
public import LG00.TP.Data.A69
public import LG00.TP.Data.A70
public import LG00.TP.Data.A71
public import LG00.TP.Data.A72
public import LG00.TP.Data.A73
public import LG00.TP.Data.A74
public import LG00.TP.Data.A75
public import LG00.TP.Data.A76
public import LG00.TP.Data.A77
public import LG00.TP.Data.A78
public import LG00.TP.Data.A79
public import LG00.TP.Data.A80
public import LG00.TP.Data.A81
public import LG00.TP.Data.A82
public import LG00.TP.Data.A83
public import LG00.TP.Data.A84
public import LG00.TP.Data.A85
public import LG00.TP.Data.A86
public import LG00.TP.Data.A87
public import LG00.TP.Data.A88
public import LG00.TP.Data.A89
public import LG00.TP.Data.A90
public import LG00.TP.Data.A91
public import LG00.TP.Data.A92
public import LG00.TP.Data.A93
public import LG00.TP.Data.A94
public import LG00.TP.Data.A95
public import LG00.TP.Data.A96
public import LG00.TP.Data.A97
public import LG00.TP.Data.A98
public import LG00.TP.Data.A99
public import LG00.TP.Data.A100
public import LG00.TP.Data.A101
public import LG00.TP.Data.A102
public import LG00.TP.Data.A103
public import LG00.TP.Data.A104
public import LG00.TP.Data.A105
public import LG00.TP.Data.A106
public import LG00.TP.Data.A107
public import LG00.TP.Data.A108
public import LG00.TP.Data.A109
public import LG00.TP.Data.A110
public import LG00.TP.Data.A111
public import LG00.TP.Data.A112
public import LG00.TP.Data.A113
public import LG00.TP.Data.A114
public import LG00.TP.Data.A115
public import LG00.TP.Data.A116
public import LG00.TP.Data.A117
public import LG00.TP.Data.A118
public import LG00.TP.Data.A119
public import LG00.TP.Data.A120
public import LG00.TP.Data.A121
public import LG00.TP.Data.A122
public import LG00.TP.Data.A123
public import LG00.TP.Data.A124
public import LG00.TP.Data.A125
public import LG00.TP.Data.A126
public import LG00.TP.Data.A127
public import LG00.TP.Data.A128
public import LG00.TP.Data.A129
public import LG00.TP.Data.A130
public import LG00.TP.Data.A131
public import LG00.TP.Data.A132
public import LG00.TP.Data.A133
public import LG00.TP.Data.A134
public import LG00.TP.Data.A135
public import LG00.TP.Data.A136
public import LG00.TP.Data.A137
public import LG00.TP.Data.A138
public import LG00.TP.Data.A139
public import LG00.TP.Data.A140
public import LG00.TP.Data.A141
public import LG00.TP.Data.A142
public import LG00.TP.Data.A143
public import LG00.TP.Data.A144
public import LG00.TP.Data.A145
public import LG00.TP.Data.A146
public import LG00.TP.Data.A147
public import LG00.TP.Data.A148
public import LG00.TP.Data.A149
public import LG00.TP.Data.A150
public import LG00.TP.Data.A151
public import LG00.TP.Data.A152
public import LG00.TP.Data.A153
public import LG00.TP.Data.A154
public import LG00.TP.Data.A155
public import LG00.TP.Data.A156
public import LG00.TP.Data.A157
public import LG00.TP.Data.A158
public import LG00.TP.Data.A159
public import LG00.TP.Data.A160
public import LG00.TP.Data.A161
public import LG00.TP.Data.A162
public import LG00.TP.Data.A163
public import LG00.TP.Data.A164
public import LG00.TP.Data.A165
public import LG00.TP.Data.A166
public import LG00.TP.Data.A167
public import LG00.TP.Data.A168
public import LG00.TP.Data.A169
public import LG00.TP.Data.A170
public import LG00.TP.Data.A171
public import LG00.TP.Data.A172
public import LG00.TP.Data.A173
public import LG00.TP.Data.A174
public import LG00.TP.Data.A175
public import LG00.TP.Data.A176
public import LG00.TP.Data.A177
public import LG00.TP.Data.A178
public import LG00.TP.Data.A179
public import LG00.TP.Data.A180
public import LG00.TP.Data.A181
public import LG00.TP.Data.A182
public import LG00.TP.Data.A183
public import LG00.TP.Data.A184
public import LG00.TP.Data.A185
public import LG00.TP.Data.A186
public import LG00.TP.Data.A187
public import LG00.TP.Data.A188
public import LG00.TP.Data.A189
public import LG00.TP.Data.A190
public import LG00.TP.Data.A191
public import LG00.TP.Data.A192
public import LG00.TP.Data.A193
public import LG00.TP.Data.A194
public import LG00.TP.Data.A195
public import LG00.TP.Data.A196
public import LG00.TP.Data.A197
public import LG00.TP.Data.A198
public import LG00.TP.Data.A199
public import LG00.TP.Data.A200
public import LG00.TP.Data.A201
public import LG00.TP.Data.A202
public import LG00.TP.Data.A203
public import LG00.TP.Data.A204
public import LG00.TP.Data.A205
public import LG00.TP.Data.A206
public import LG00.TP.Data.A207
public import LG00.TP.Data.A208
public import LG00.TP.Data.A209
public import LG00.TP.Data.A210
public import LG00.TP.Data.A211
public import LG00.TP.Data.A212
public import LG00.TP.Data.A213
public import LG00.TP.Data.A214
public import LG00.TP.Data.A215
public import LG00.TP.Data.A216
public import LG00.TP.Data.A217
public import LG00.TP.Data.A218
public import LG00.TP.Data.A219
public import LG00.TP.Data.A220
public import LG00.TP.Data.A221
public import LG00.TP.Data.A222
public import LG00.TP.Data.A223
public import LG00.TP.Data.A224
public import LG00.TP.Data.A225
public import LG00.TP.Data.A226
public import LG00.TP.Data.A227
public import LG00.TP.Data.A228
public import LG00.TP.Data.A229
public import LG00.TP.Data.A230
public import LG00.TP.Data.A231
public import LG00.TP.Data.A232
public import LG00.TP.Data.A233
public import LG00.TP.Data.A234
public import LG00.TP.Data.A235
public import LG00.TP.Data.A236
public import LG00.TP.Data.A237
public import LG00.TP.Data.A238
public import LG00.TP.Data.A239
public import LG00.TP.Data.A240
public import LG00.TP.Data.A241
public import LG00.TP.Data.A242
public import LG00.TP.Data.A243
public import LG00.TP.Data.A244
public import LG00.TP.Data.A245
public import LG00.TP.Data.A246
public import LG00.TP.Data.A247
public import LG00.TP.Data.A248
public import LG00.TP.Data.A249
public import LG00.TP.Data.A250
public import LG00.TP.Data.A251
public import LG00.TP.Data.A252
public import LG00.TP.Data.A253
public import LG00.TP.Data.B0
public import LG00.TP.Data.B1
public import LG00.TP.Data.B2
public import LG00.TP.Data.B3
public import LG00.TP.Data.B4
public import LG00.TP.Data.B5
public import LG00.TP.Data.B6
public import LG00.TP.Data.B7

/-!
# The LG00 certificate (generated)

`lg00Cert : TorusCertificate 2 LGF`: LG00's Hamiltonian (11) in
the certificate's chart (sqrt form), its torus, witnesses, advice and parameters.
-/

@[expose] public noncomputable section

namespace LG00.TP.Audited

open KAM KAM.Certificate

/-- The parameters of the LG00 certificate. -/
def lg00Params : CertParams where
  tau := 1
  rho := (29 / 5000 : ℚ)
  rhoInf := (29 / 5000000 : ℚ)
  M := 5170
  σK := (131 / 100 : ℚ)
  σB := (73 / 50 : ℚ)
  σT := (21 / 100 : ℚ)
  μ := (1 / 100000 : ℚ)
  γbar := (116655468818262327 / 12500012500000000 : ℚ)
  σω := 2
  nuRay := (8217 / 200000000 : ℚ)
  γ := (116655468818262327 / 12500012500000000 : ℚ)
  s := lgD0
  err := (9 / 12500000000000000 : ℚ)
  E0 := lgD1
  disp := (1 / 10000000000 : ℚ)

/-- The frequency box. -/
def lg00Box : FreqBox := [(lgD2, lgD3), ((-12961718757584703 / 312500312500000 : ℚ), 0)]

/-- The embedding. -/
def lg00Emb : CertEmbedding LGF where
  angleDeg := [-1, -1]
  angle :=
    [⟨⟨0⟩, lg00Angle0_0⟩, ⟨⟨0⟩, lg00Angle1_0⟩]
  actionDeg := [0, 0]
  action :=
    [⟨⟨202346779966056469428342292613224⟩, lg00Action0_0⟩, ⟨⟨(Int.negSucc
      92032406593349736702780669801895)⟩, lg00Action1_0⟩]

/-- The witnesses. -/
def lg00Wit : Witnesses LGF where
  expWit := []
  invWit :=
    [⟨lg00Inv0_0⟩, ⟨lg00Inv1_0⟩]
  charWit :=
    [([0, 2], ⟨lg00CharP0, 8, 60⟩), ([0, 4], ⟨lg00CharP1, 8, 60⟩), ([0, 6], ⟨lg00CharP2, 8, 60⟩),
      ([1, -5], ⟨lg00CharP3, 8, 60⟩), ([1, -3], ⟨lg00CharP4, 8, 60⟩), ([1, -1], ⟨lg00CharP5, 8,
      60⟩), ([1, 1], ⟨lg00CharP6, 8, 60⟩), ([1, 3], ⟨lg00CharP7, 8, 60⟩), ([1, 5], ⟨lg00CharP8, 8,
      60⟩), ([2, -4], ⟨lg00CharP9, 8, 60⟩), ([2, -2], ⟨lg00CharP10, 8, 60⟩), ([2, 0], ⟨lg00CharP11,
      8, 60⟩), ([2, 2], ⟨lg00CharP12, 8, 60⟩), ([2, 4], ⟨lg00CharP13, 8, 60⟩), ([3, -3],
      ⟨lg00CharP14, 8, 60⟩), ([3, -1], ⟨lg00CharP15, 8, 60⟩), ([3, 1], ⟨lg00CharP16, 8, 60⟩), ([3,
      3], ⟨lg00CharP17, 8, 60⟩), ([4, -2], ⟨lg00CharP18, 8, 60⟩), ([4, 0], ⟨lg00CharP19, 8, 60⟩),
      ([4, 2], ⟨lg00CharP20, 8, 60⟩), ([5, -1], ⟨lg00CharP21, 8, 60⟩), ([5, 1], ⟨lg00CharP22, 8,
      60⟩), ([6, 0], ⟨lg00CharP23, 8, 60⟩)]
  sqrtWit :=
    [(2745, ⟨⟨lg00Sqrt0_0⟩, 1, (67 / 2500 : ℚ)⟩), (2772, ⟨⟨lg00Sqrt1_0⟩, 1, (299 / 5000 : ℚ)⟩)]

/-- The Gram inverse witness. -/
def lg00GramInv : List (List (CertPoly LGF)) :=
  [[⟨lg00Gram00_0⟩, ⟨lg00Gram01_0⟩], [⟨lg00Gram10_0⟩, ⟨lg00Gram11_0⟩]]

/-- The torsion inverse witness. -/
def lg00TorsInv : List (List (CC LGF)) :=
  [[⟨⟨(Int.negSucc 34497459357833631456495437272041127935)⟩, ⟨0⟩⟩,
    ⟨⟨19385375864896783459581144734992695296⟩, ⟨0⟩⟩, ⟨⟨(Int.negSucc
    17123745379702026801824219666352963583)⟩, ⟨0⟩⟩], [⟨⟨19385375945053401003309517534710988800⟩,
    ⟨0⟩⟩, ⟨⟨(Int.negSucc 10893347103845898142971597046480371711)⟩, ⟨0⟩⟩,
    ⟨⟨1418431657708592471668592807812005888⟩, ⟨0⟩⟩], [⟨⟨(Int.negSucc
    17123745416530742970564282844601909247)⟩, ⟨0⟩⟩, ⟨⟨1418431668231082805594325144454561792⟩, ⟨0⟩⟩,
    ⟨⟨1544138611694211969629173256277721088⟩, ⟨0⟩⟩]]

/-- The model configuration Full. -/
def lg00CfgFull : ModelConfig LGF where
  cutoff := 48
  taylorN := 30
  halvings := 12
  toMant := CertFixed.toMant lgP
  advice :=
    (lg00BookFull_0 ++ lg00BookFull_1)

/-- The model configuration Low. -/
def lg00CfgLow : ModelConfig LGF where
  cutoff := 24
  taylorN := 30
  halvings := 12
  toMant := CertFixed.toMant lgP
  advice :=
    (lg00BookLow_0 ++ lg00BookLow_1 ++ lg00BookLow_2 ++ lg00BookLow_3)

/-- The enclosure of π. -/
def lg00Pi : PiEnclosure LGF := ⟨⟨1069028584064966747859680373161870783300⟩, ⟨5⟩, 72, 21⟩

/-- The domain `D` of the Hamiltonian (computable: the disc-pass generator evaluates it). -/
def lg00WH : CertWeight := ⟨(19 / 2500 : ℚ), lgD4⟩
def lg00Centre : List ℚ := [(395361 / 664870362112 : ℚ), (-208010 / 769100122047 : ℚ)]
def lg00Radius : List ℚ := [(53 / 5000 : ℚ), (121 / 10000 : ℚ)]

/-- **The LG00 certificate** (generated by `scripts/sjs/lg00cert/lg00_cert_gen.py`). -/
def lg00Cert : TorusCertificate 2 LGF where
  params := lg00Params
  ham := lg00Ham
  weightH := lg00WH
  centre := lg00Centre
  radius := lg00Radius
  freqBox := lg00Box
  emb := lg00Emb
  weight := ⟨(29 / 5000 : ℚ), lgD5⟩
  wit := lg00Wit
  gramInv := lg00GramInv
  torsInv := lg00TorsInv
  cfgFull := lg00CfgFull
  cfgLow := lg00CfgLow
  piEnc := lg00Pi
  expHalvings := 12
  expOrder := 30

end LG00.TP.Audited
