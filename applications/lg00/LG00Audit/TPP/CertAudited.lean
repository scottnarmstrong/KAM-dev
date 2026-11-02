/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.TPP.Data.DCoeffs
public import LG00.Ham
public import LG00.TPP.Data.W0
public import LG00.TPP.Data.W1
public import LG00.TPP.Data.W2
public import LG00.TPP.Data.W3
public import LG00.TPP.Data.W4
public import LG00.TPP.Data.W5
public import LG00.TPP.Data.W6
public import LG00.TPP.Data.W7
public import LG00.TPP.Data.W8
public import LG00.TPP.Data.E0
public import LG00.TPP.Data.A0
public import LG00.TPP.Data.A1
public import LG00.TPP.Data.A2
public import LG00.TPP.Data.A3
public import LG00.TPP.Data.A4
public import LG00.TPP.Data.A5
public import LG00.TPP.Data.A6
public import LG00.TPP.Data.A7
public import LG00.TPP.Data.A8
public import LG00.TPP.Data.A9
public import LG00.TPP.Data.A10
public import LG00.TPP.Data.A11
public import LG00.TPP.Data.A12
public import LG00.TPP.Data.A13
public import LG00.TPP.Data.A14
public import LG00.TPP.Data.A15
public import LG00.TPP.Data.A16
public import LG00.TPP.Data.A17
public import LG00.TPP.Data.A18
public import LG00.TPP.Data.A19
public import LG00.TPP.Data.A20
public import LG00.TPP.Data.A21
public import LG00.TPP.Data.A22
public import LG00.TPP.Data.A23
public import LG00.TPP.Data.A24
public import LG00.TPP.Data.A25
public import LG00.TPP.Data.A26
public import LG00.TPP.Data.A27
public import LG00.TPP.Data.A28
public import LG00.TPP.Data.A29
public import LG00.TPP.Data.A30
public import LG00.TPP.Data.A31
public import LG00.TPP.Data.A32
public import LG00.TPP.Data.A33
public import LG00.TPP.Data.A34
public import LG00.TPP.Data.A35
public import LG00.TPP.Data.A36
public import LG00.TPP.Data.A37
public import LG00.TPP.Data.A38
public import LG00.TPP.Data.A39
public import LG00.TPP.Data.A40
public import LG00.TPP.Data.A41
public import LG00.TPP.Data.A42
public import LG00.TPP.Data.A43
public import LG00.TPP.Data.A44
public import LG00.TPP.Data.A45
public import LG00.TPP.Data.A46
public import LG00.TPP.Data.A47
public import LG00.TPP.Data.A48
public import LG00.TPP.Data.A49
public import LG00.TPP.Data.A50
public import LG00.TPP.Data.A51
public import LG00.TPP.Data.A52
public import LG00.TPP.Data.A53
public import LG00.TPP.Data.A54
public import LG00.TPP.Data.A55
public import LG00.TPP.Data.A56
public import LG00.TPP.Data.A57
public import LG00.TPP.Data.A58
public import LG00.TPP.Data.A59
public import LG00.TPP.Data.A60
public import LG00.TPP.Data.A61
public import LG00.TPP.Data.A62
public import LG00.TPP.Data.A63
public import LG00.TPP.Data.A64
public import LG00.TPP.Data.A65
public import LG00.TPP.Data.A66
public import LG00.TPP.Data.A67
public import LG00.TPP.Data.A68
public import LG00.TPP.Data.A69
public import LG00.TPP.Data.A70
public import LG00.TPP.Data.A71
public import LG00.TPP.Data.A72
public import LG00.TPP.Data.A73
public import LG00.TPP.Data.A74
public import LG00.TPP.Data.A75
public import LG00.TPP.Data.A76
public import LG00.TPP.Data.A77
public import LG00.TPP.Data.A78
public import LG00.TPP.Data.A79
public import LG00.TPP.Data.A80
public import LG00.TPP.Data.A81
public import LG00.TPP.Data.A82
public import LG00.TPP.Data.A83
public import LG00.TPP.Data.A84
public import LG00.TPP.Data.A85
public import LG00.TPP.Data.A86
public import LG00.TPP.Data.A87
public import LG00.TPP.Data.A88
public import LG00.TPP.Data.A89
public import LG00.TPP.Data.A90
public import LG00.TPP.Data.A91
public import LG00.TPP.Data.A92
public import LG00.TPP.Data.A93
public import LG00.TPP.Data.A94
public import LG00.TPP.Data.A95
public import LG00.TPP.Data.A96
public import LG00.TPP.Data.A97
public import LG00.TPP.Data.A98
public import LG00.TPP.Data.A99
public import LG00.TPP.Data.A100
public import LG00.TPP.Data.A101
public import LG00.TPP.Data.A102
public import LG00.TPP.Data.A103
public import LG00.TPP.Data.A104
public import LG00.TPP.Data.A105
public import LG00.TPP.Data.A106
public import LG00.TPP.Data.A107
public import LG00.TPP.Data.A108
public import LG00.TPP.Data.A109
public import LG00.TPP.Data.A110
public import LG00.TPP.Data.A111
public import LG00.TPP.Data.A112
public import LG00.TPP.Data.A113
public import LG00.TPP.Data.A114
public import LG00.TPP.Data.A115
public import LG00.TPP.Data.A116
public import LG00.TPP.Data.A117
public import LG00.TPP.Data.A118
public import LG00.TPP.Data.A119
public import LG00.TPP.Data.A120
public import LG00.TPP.Data.A121
public import LG00.TPP.Data.A122
public import LG00.TPP.Data.A123
public import LG00.TPP.Data.A124
public import LG00.TPP.Data.A125
public import LG00.TPP.Data.A126
public import LG00.TPP.Data.A127
public import LG00.TPP.Data.A128
public import LG00.TPP.Data.A129
public import LG00.TPP.Data.A130
public import LG00.TPP.Data.A131
public import LG00.TPP.Data.A132
public import LG00.TPP.Data.A133
public import LG00.TPP.Data.A134
public import LG00.TPP.Data.A135
public import LG00.TPP.Data.A136
public import LG00.TPP.Data.A137
public import LG00.TPP.Data.A138
public import LG00.TPP.Data.A139
public import LG00.TPP.Data.A140
public import LG00.TPP.Data.A141
public import LG00.TPP.Data.A142
public import LG00.TPP.Data.A143
public import LG00.TPP.Data.A144
public import LG00.TPP.Data.A145
public import LG00.TPP.Data.A146
public import LG00.TPP.Data.A147
public import LG00.TPP.Data.A148
public import LG00.TPP.Data.A149
public import LG00.TPP.Data.A150
public import LG00.TPP.Data.A151
public import LG00.TPP.Data.A152
public import LG00.TPP.Data.A153
public import LG00.TPP.Data.A154
public import LG00.TPP.Data.A155
public import LG00.TPP.Data.A156
public import LG00.TPP.Data.A157
public import LG00.TPP.Data.A158
public import LG00.TPP.Data.A159
public import LG00.TPP.Data.A160
public import LG00.TPP.Data.A161
public import LG00.TPP.Data.A162
public import LG00.TPP.Data.A163
public import LG00.TPP.Data.A164
public import LG00.TPP.Data.A165
public import LG00.TPP.Data.A166
public import LG00.TPP.Data.A167
public import LG00.TPP.Data.A168
public import LG00.TPP.Data.A169
public import LG00.TPP.Data.A170
public import LG00.TPP.Data.A171
public import LG00.TPP.Data.A172
public import LG00.TPP.Data.A173
public import LG00.TPP.Data.A174
public import LG00.TPP.Data.A175
public import LG00.TPP.Data.A176
public import LG00.TPP.Data.A177
public import LG00.TPP.Data.A178
public import LG00.TPP.Data.A179
public import LG00.TPP.Data.A180
public import LG00.TPP.Data.A181
public import LG00.TPP.Data.A182
public import LG00.TPP.Data.A183
public import LG00.TPP.Data.A184
public import LG00.TPP.Data.A185
public import LG00.TPP.Data.A186
public import LG00.TPP.Data.A187
public import LG00.TPP.Data.A188
public import LG00.TPP.Data.A189
public import LG00.TPP.Data.A190
public import LG00.TPP.Data.A191
public import LG00.TPP.Data.A192
public import LG00.TPP.Data.A193
public import LG00.TPP.Data.A194
public import LG00.TPP.Data.A195
public import LG00.TPP.Data.A196
public import LG00.TPP.Data.A197
public import LG00.TPP.Data.A198
public import LG00.TPP.Data.A199
public import LG00.TPP.Data.A200
public import LG00.TPP.Data.A201
public import LG00.TPP.Data.A202
public import LG00.TPP.Data.A203
public import LG00.TPP.Data.A204
public import LG00.TPP.Data.A205
public import LG00.TPP.Data.A206
public import LG00.TPP.Data.A207
public import LG00.TPP.Data.A208
public import LG00.TPP.Data.A209
public import LG00.TPP.Data.A210
public import LG00.TPP.Data.A211
public import LG00.TPP.Data.A212
public import LG00.TPP.Data.A213
public import LG00.TPP.Data.A214
public import LG00.TPP.Data.A215
public import LG00.TPP.Data.A216
public import LG00.TPP.Data.A217
public import LG00.TPP.Data.A218
public import LG00.TPP.Data.A219
public import LG00.TPP.Data.A220
public import LG00.TPP.Data.A221
public import LG00.TPP.Data.A222
public import LG00.TPP.Data.A223
public import LG00.TPP.Data.A224
public import LG00.TPP.Data.A225
public import LG00.TPP.Data.A226
public import LG00.TPP.Data.A227
public import LG00.TPP.Data.A228
public import LG00.TPP.Data.A229
public import LG00.TPP.Data.A230
public import LG00.TPP.Data.A231
public import LG00.TPP.Data.A232
public import LG00.TPP.Data.A233
public import LG00.TPP.Data.A234
public import LG00.TPP.Data.A235
public import LG00.TPP.Data.A236
public import LG00.TPP.Data.A237
public import LG00.TPP.Data.A238
public import LG00.TPP.Data.A239
public import LG00.TPP.Data.A240
public import LG00.TPP.Data.A241
public import LG00.TPP.Data.A242
public import LG00.TPP.Data.A243
public import LG00.TPP.Data.A244
public import LG00.TPP.Data.A245
public import LG00.TPP.Data.A246
public import LG00.TPP.Data.A247
public import LG00.TPP.Data.A248
public import LG00.TPP.Data.A249
public import LG00.TPP.Data.A250
public import LG00.TPP.Data.A251
public import LG00.TPP.Data.A252
public import LG00.TPP.Data.B0
public import LG00.TPP.Data.B1
public import LG00.TPP.Data.B2
public import LG00.TPP.Data.B3
public import LG00.TPP.Data.B4
public import LG00.TPP.Data.B5
public import LG00.TPP.Data.B6
public import LG00.TPP.Data.B7

/-!
# The LG00 certificate (generated)

`lg00Cert : TorusCertificate 2 LGF`: LG00's Hamiltonian (11) in
the certificate's chart (sqrt form), its torus, witnesses, advice and parameters.
-/

@[expose] public noncomputable section

namespace LG00.TPP.Audited

open KAM KAM.Certificate

/-- The parameters of the LG00 certificate. -/
def lg00Params : CertParams where
  tau := 1
  rho := (29 / 5000 : ℚ)
  rhoInf := (29 / 5000000 : ℚ)
  M := 5200
  σK := (131 / 100 : ℚ)
  σB := (73 / 50 : ℚ)
  σT := (107 / 500 : ℚ)
  μ := (1 / 100000 : ℚ)
  γbar := (36107115957968601 / 12500012500000000 : ℚ)
  σω := 2
  nuRay := (40887 / 1000000000 : ℚ)
  γ := (36107115957968601 / 12500012500000000 : ℚ)
  s := lgD0
  err := (41 / 62500000000000000 : ℚ)
  E0 := lgD1
  disp := (1 / 10000000000 : ℚ)

/-- The frequency box. -/
def lg00Box : FreqBox := [(lgD2, lgD3), ((-5158159422566943 / 125000125000000 : ℚ), 0)]

/-- The embedding. -/
def lg00Emb : CertEmbedding LGF where
  angleDeg := [-1, -1]
  angle :=
    [⟨⟨0⟩, lg00Angle0_0⟩, ⟨⟨0⟩, lg00Angle1_0⟩]
  actionDeg := [0, 0]
  action :=
    [⟨⟨3550462225036728607451591139606415901⟩, lg00Action0_0⟩, ⟨⟨(Int.negSucc
      2002196755376431319164231258586364905)⟩, lg00Action1_0⟩]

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
    [(2745, ⟨⟨lg00Sqrt0_0⟩, 1, (129 / 2500 : ℚ)⟩), (2772, ⟨⟨lg00Sqrt1_0⟩, 1, (11 / 125 : ℚ)⟩)]

/-- The Gram inverse witness. -/
def lg00GramInv : List (List (CertPoly LGF)) :=
  [[⟨lg00Gram00_0⟩, ⟨lg00Gram01_0⟩], [⟨lg00Gram10_0⟩, ⟨lg00Gram11_0⟩]]

/-- The torsion inverse witness. -/
def lg00TorsInv : List (List (CC LGF)) :=
  [[⟨⟨(Int.negSucc 35249266413002170503839818174957617151)⟩, ⟨0⟩⟩,
    ⟨⟨19894449122380807275258290170291552256⟩, ⟨0⟩⟩, ⟨⟨(Int.negSucc
    17222643205853332636774938429934796799)⟩, ⟨0⟩⟩], [⟨⟨19894449090194366253838403022914322432⟩,
    ⟨0⟩⟩, ⟨⟨(Int.negSucc 11228293394979188669621119637818179583)⟩, ⟨0⟩⟩,
    ⟨⟨1474128263983980168174823338183491584⟩, ⟨0⟩⟩], [⟨⟨(Int.negSucc
    17222643167477191418928149908061945855)⟩, ⟨0⟩⟩, ⟨⟨1474128257794279971747921963687870464⟩, ⟨0⟩⟩,
    ⟨⟨1532060315147628540103100659297943552⟩, ⟨0⟩⟩]]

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
def lg00Centre : List ℚ := [(9348650483 / 895990637906 : ℚ), (-4986426231 / 847465622849 : ℚ)]
def lg00Radius : List ℚ := [(101 / 10000 : ℚ), (23 / 2000 : ℚ)]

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

end LG00.TPP.Audited
