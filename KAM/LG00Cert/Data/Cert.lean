/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Data.DCoeffs
public import KAM.LG00Cert.Ham
public import KAM.LG00Cert.Data.W0
public import KAM.LG00Cert.Data.W1
public import KAM.LG00Cert.Data.W2
public import KAM.LG00Cert.Data.W3
public import KAM.LG00Cert.Data.W4
public import KAM.LG00Cert.Data.W5
public import KAM.LG00Cert.Data.W6
public import KAM.LG00Cert.Data.W7
public import KAM.LG00Cert.Data.W8
public import KAM.LG00Cert.Data.E0
public import KAM.LG00Cert.Data.A0
public import KAM.LG00Cert.Data.A1
public import KAM.LG00Cert.Data.A2
public import KAM.LG00Cert.Data.A3
public import KAM.LG00Cert.Data.A4
public import KAM.LG00Cert.Data.A5
public import KAM.LG00Cert.Data.A6
public import KAM.LG00Cert.Data.A7
public import KAM.LG00Cert.Data.A8
public import KAM.LG00Cert.Data.A9
public import KAM.LG00Cert.Data.A10
public import KAM.LG00Cert.Data.A11
public import KAM.LG00Cert.Data.A12
public import KAM.LG00Cert.Data.A13
public import KAM.LG00Cert.Data.A14
public import KAM.LG00Cert.Data.A15
public import KAM.LG00Cert.Data.A16
public import KAM.LG00Cert.Data.A17
public import KAM.LG00Cert.Data.A18
public import KAM.LG00Cert.Data.A19
public import KAM.LG00Cert.Data.A20
public import KAM.LG00Cert.Data.A21
public import KAM.LG00Cert.Data.A22
public import KAM.LG00Cert.Data.A23
public import KAM.LG00Cert.Data.A24
public import KAM.LG00Cert.Data.A25
public import KAM.LG00Cert.Data.A26
public import KAM.LG00Cert.Data.A27
public import KAM.LG00Cert.Data.A28
public import KAM.LG00Cert.Data.A29
public import KAM.LG00Cert.Data.A30
public import KAM.LG00Cert.Data.A31
public import KAM.LG00Cert.Data.A32
public import KAM.LG00Cert.Data.A33
public import KAM.LG00Cert.Data.A34
public import KAM.LG00Cert.Data.A35
public import KAM.LG00Cert.Data.A36
public import KAM.LG00Cert.Data.A37
public import KAM.LG00Cert.Data.A38
public import KAM.LG00Cert.Data.A39
public import KAM.LG00Cert.Data.A40
public import KAM.LG00Cert.Data.A41
public import KAM.LG00Cert.Data.A42
public import KAM.LG00Cert.Data.A43
public import KAM.LG00Cert.Data.A44
public import KAM.LG00Cert.Data.A45
public import KAM.LG00Cert.Data.A46
public import KAM.LG00Cert.Data.A47
public import KAM.LG00Cert.Data.A48
public import KAM.LG00Cert.Data.A49
public import KAM.LG00Cert.Data.A50
public import KAM.LG00Cert.Data.A51
public import KAM.LG00Cert.Data.A52
public import KAM.LG00Cert.Data.A53
public import KAM.LG00Cert.Data.A54
public import KAM.LG00Cert.Data.A55
public import KAM.LG00Cert.Data.A56
public import KAM.LG00Cert.Data.A57
public import KAM.LG00Cert.Data.A58
public import KAM.LG00Cert.Data.A59
public import KAM.LG00Cert.Data.A60
public import KAM.LG00Cert.Data.A61
public import KAM.LG00Cert.Data.A62
public import KAM.LG00Cert.Data.A63
public import KAM.LG00Cert.Data.A64
public import KAM.LG00Cert.Data.A65
public import KAM.LG00Cert.Data.A66
public import KAM.LG00Cert.Data.A67
public import KAM.LG00Cert.Data.A68
public import KAM.LG00Cert.Data.A69
public import KAM.LG00Cert.Data.A70
public import KAM.LG00Cert.Data.A71
public import KAM.LG00Cert.Data.A72
public import KAM.LG00Cert.Data.A73
public import KAM.LG00Cert.Data.A74
public import KAM.LG00Cert.Data.A75
public import KAM.LG00Cert.Data.A76
public import KAM.LG00Cert.Data.A77
public import KAM.LG00Cert.Data.A78
public import KAM.LG00Cert.Data.A79
public import KAM.LG00Cert.Data.A80
public import KAM.LG00Cert.Data.A81
public import KAM.LG00Cert.Data.A82
public import KAM.LG00Cert.Data.A83
public import KAM.LG00Cert.Data.A84
public import KAM.LG00Cert.Data.A85
public import KAM.LG00Cert.Data.A86
public import KAM.LG00Cert.Data.A87
public import KAM.LG00Cert.Data.A88
public import KAM.LG00Cert.Data.A89
public import KAM.LG00Cert.Data.A90
public import KAM.LG00Cert.Data.A91
public import KAM.LG00Cert.Data.A92
public import KAM.LG00Cert.Data.A93
public import KAM.LG00Cert.Data.A94
public import KAM.LG00Cert.Data.A95
public import KAM.LG00Cert.Data.A96
public import KAM.LG00Cert.Data.A97
public import KAM.LG00Cert.Data.A98
public import KAM.LG00Cert.Data.A99
public import KAM.LG00Cert.Data.A100
public import KAM.LG00Cert.Data.A101
public import KAM.LG00Cert.Data.A102
public import KAM.LG00Cert.Data.A103
public import KAM.LG00Cert.Data.A104
public import KAM.LG00Cert.Data.A105
public import KAM.LG00Cert.Data.A106
public import KAM.LG00Cert.Data.A107
public import KAM.LG00Cert.Data.A108
public import KAM.LG00Cert.Data.A109
public import KAM.LG00Cert.Data.A110
public import KAM.LG00Cert.Data.A111
public import KAM.LG00Cert.Data.A112
public import KAM.LG00Cert.Data.A113
public import KAM.LG00Cert.Data.A114
public import KAM.LG00Cert.Data.A115
public import KAM.LG00Cert.Data.A116
public import KAM.LG00Cert.Data.A117
public import KAM.LG00Cert.Data.A118
public import KAM.LG00Cert.Data.A119
public import KAM.LG00Cert.Data.A120
public import KAM.LG00Cert.Data.A121
public import KAM.LG00Cert.Data.A122
public import KAM.LG00Cert.Data.A123
public import KAM.LG00Cert.Data.A124
public import KAM.LG00Cert.Data.A125
public import KAM.LG00Cert.Data.A126
public import KAM.LG00Cert.Data.A127
public import KAM.LG00Cert.Data.A128
public import KAM.LG00Cert.Data.A129
public import KAM.LG00Cert.Data.A130
public import KAM.LG00Cert.Data.A131
public import KAM.LG00Cert.Data.A132
public import KAM.LG00Cert.Data.A133
public import KAM.LG00Cert.Data.A134
public import KAM.LG00Cert.Data.A135
public import KAM.LG00Cert.Data.A136
public import KAM.LG00Cert.Data.A137
public import KAM.LG00Cert.Data.A138
public import KAM.LG00Cert.Data.A139
public import KAM.LG00Cert.Data.A140
public import KAM.LG00Cert.Data.A141
public import KAM.LG00Cert.Data.A142
public import KAM.LG00Cert.Data.A143
public import KAM.LG00Cert.Data.A144
public import KAM.LG00Cert.Data.A145
public import KAM.LG00Cert.Data.A146
public import KAM.LG00Cert.Data.A147
public import KAM.LG00Cert.Data.A148
public import KAM.LG00Cert.Data.A149
public import KAM.LG00Cert.Data.A150
public import KAM.LG00Cert.Data.A151
public import KAM.LG00Cert.Data.A152
public import KAM.LG00Cert.Data.A153
public import KAM.LG00Cert.Data.A154
public import KAM.LG00Cert.Data.A155
public import KAM.LG00Cert.Data.A156
public import KAM.LG00Cert.Data.A157
public import KAM.LG00Cert.Data.A158
public import KAM.LG00Cert.Data.A159
public import KAM.LG00Cert.Data.A160
public import KAM.LG00Cert.Data.A161
public import KAM.LG00Cert.Data.A162
public import KAM.LG00Cert.Data.A163
public import KAM.LG00Cert.Data.A164
public import KAM.LG00Cert.Data.A165
public import KAM.LG00Cert.Data.A166
public import KAM.LG00Cert.Data.A167
public import KAM.LG00Cert.Data.A168
public import KAM.LG00Cert.Data.A169
public import KAM.LG00Cert.Data.A170
public import KAM.LG00Cert.Data.A171
public import KAM.LG00Cert.Data.A172
public import KAM.LG00Cert.Data.A173
public import KAM.LG00Cert.Data.A174
public import KAM.LG00Cert.Data.A175
public import KAM.LG00Cert.Data.A176
public import KAM.LG00Cert.Data.A177
public import KAM.LG00Cert.Data.A178
public import KAM.LG00Cert.Data.A179
public import KAM.LG00Cert.Data.A180
public import KAM.LG00Cert.Data.A181
public import KAM.LG00Cert.Data.A182
public import KAM.LG00Cert.Data.A183
public import KAM.LG00Cert.Data.A184
public import KAM.LG00Cert.Data.A185
public import KAM.LG00Cert.Data.A186
public import KAM.LG00Cert.Data.A187
public import KAM.LG00Cert.Data.A188
public import KAM.LG00Cert.Data.A189
public import KAM.LG00Cert.Data.A190
public import KAM.LG00Cert.Data.A191
public import KAM.LG00Cert.Data.A192
public import KAM.LG00Cert.Data.A193
public import KAM.LG00Cert.Data.A194
public import KAM.LG00Cert.Data.A195
public import KAM.LG00Cert.Data.A196
public import KAM.LG00Cert.Data.A197
public import KAM.LG00Cert.Data.A198
public import KAM.LG00Cert.Data.A199
public import KAM.LG00Cert.Data.A200
public import KAM.LG00Cert.Data.A201
public import KAM.LG00Cert.Data.A202
public import KAM.LG00Cert.Data.A203
public import KAM.LG00Cert.Data.A204
public import KAM.LG00Cert.Data.A205
public import KAM.LG00Cert.Data.A206
public import KAM.LG00Cert.Data.A207
public import KAM.LG00Cert.Data.A208
public import KAM.LG00Cert.Data.A209
public import KAM.LG00Cert.Data.A210
public import KAM.LG00Cert.Data.A211
public import KAM.LG00Cert.Data.A212
public import KAM.LG00Cert.Data.A213
public import KAM.LG00Cert.Data.A214
public import KAM.LG00Cert.Data.A215
public import KAM.LG00Cert.Data.A216
public import KAM.LG00Cert.Data.A217
public import KAM.LG00Cert.Data.A218
public import KAM.LG00Cert.Data.A219
public import KAM.LG00Cert.Data.A220
public import KAM.LG00Cert.Data.A221
public import KAM.LG00Cert.Data.A222
public import KAM.LG00Cert.Data.A223
public import KAM.LG00Cert.Data.A224
public import KAM.LG00Cert.Data.A225
public import KAM.LG00Cert.Data.A226
public import KAM.LG00Cert.Data.A227
public import KAM.LG00Cert.Data.A228
public import KAM.LG00Cert.Data.A229
public import KAM.LG00Cert.Data.A230
public import KAM.LG00Cert.Data.A231
public import KAM.LG00Cert.Data.A232
public import KAM.LG00Cert.Data.A233
public import KAM.LG00Cert.Data.A234
public import KAM.LG00Cert.Data.A235
public import KAM.LG00Cert.Data.A236
public import KAM.LG00Cert.Data.A237
public import KAM.LG00Cert.Data.A238
public import KAM.LG00Cert.Data.A239
public import KAM.LG00Cert.Data.A240
public import KAM.LG00Cert.Data.A241
public import KAM.LG00Cert.Data.A242
public import KAM.LG00Cert.Data.A243
public import KAM.LG00Cert.Data.A244
public import KAM.LG00Cert.Data.A245
public import KAM.LG00Cert.Data.A246
public import KAM.LG00Cert.Data.A247
public import KAM.LG00Cert.Data.A248
public import KAM.LG00Cert.Data.A249
public import KAM.LG00Cert.Data.A250
public import KAM.LG00Cert.Data.A251
public import KAM.LG00Cert.Data.A252
public import KAM.LG00Cert.Data.A253
public import KAM.LG00Cert.Data.A254
public import KAM.LG00Cert.Data.A255
public import KAM.LG00Cert.Data.A256
public import KAM.LG00Cert.Data.A257
public import KAM.LG00Cert.Data.A258
public import KAM.LG00Cert.Data.A259
public import KAM.LG00Cert.Data.A260
public import KAM.LG00Cert.Data.A261
public import KAM.LG00Cert.Data.A262
public import KAM.LG00Cert.Data.A263
public import KAM.LG00Cert.Data.A264
public import KAM.LG00Cert.Data.A265
public import KAM.LG00Cert.Data.A266
public import KAM.LG00Cert.Data.A267
public import KAM.LG00Cert.Data.B0
public import KAM.LG00Cert.Data.B1
public import KAM.LG00Cert.Data.B2
public import KAM.LG00Cert.Data.B3
public import KAM.LG00Cert.Data.B4
public import KAM.LG00Cert.Data.B5
public import KAM.LG00Cert.Data.B6
public import KAM.LG00Cert.Data.B7

/-!
# The LG00 certificate (generated)

`lg00Cert : TorusCertificate 2 LGF`: LG00's Hamiltonian (11) in
the certificate's chart (sqrt form), its torus, witnesses, advice and parameters.
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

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
  s := (1000001 / 1000000 : ℚ)
  err := (81 / 10000000000000000000 : ℚ)
  E0 := lgD0
  disp := (1 / 10000000000 : ℚ)

/-- The frequency box. -/
def lg00Box : FreqBox := [(lgD1, lgD2), ((-12961718757584703 / 312500312500000 : ℚ), 0)]

/-- The embedding. -/
def lg00Emb : CertEmbedding LGF where
  angleDeg := [-1, -1]
  angle :=
    [⟨⟨0⟩, lg00Angle0_0⟩, ⟨⟨0⟩, lg00Angle1_0⟩]
  actionDeg := [0, 0]
  action :=
    [⟨⟨202346613640935704422015369371257⟩, lg00Action0_0⟩, ⟨⟨(Int.negSucc
      92032393014743591896737119884691)⟩, lg00Action1_0⟩]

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
  [[⟨⟨(Int.negSucc 34497459384139857291309768113647517695)⟩, ⟨0⟩⟩,
    ⟨⟨19385375879752063931005708033782185984⟩, ⟨0⟩⟩, ⟨⟨(Int.negSucc
    17123745381249451850930945009976868863)⟩, ⟨0⟩⟩], [⟨⟨19385375959908681474734080833500479488⟩,
    ⟨0⟩⟩, ⟨⟨(Int.negSucc 10893347112201993408147913902049460223)⟩, ⟨0⟩⟩,
    ⟨⟨1418431658637047501132628013986349056⟩, ⟨0⟩⟩], [⟨⟨(Int.negSucc
    17123745418078168019671008188225814527)⟩, ⟨0⟩⟩, ⟨⟨1418431669159537835058360350628904960⟩, ⟨0⟩⟩,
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
def lg00WH : CertWeight := ⟨(19 / 2500 : ℚ), lgD3⟩
def lg00Centre : List ℚ := [(388121 / 652695541355 : ℚ), (-173535 / 641631697376 : ℚ)]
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
  weight := ⟨(29 / 5000 : ℚ), lgD4⟩
  wit := lg00Wit
  gramInv := lg00GramInv
  torsInv := lg00TorsInv
  cfgFull := lg00CfgFull
  cfgLow := lg00CfgLow
  piEnc := lg00Pi
  expHalvings := 12
  expOrder := 30

end KAM.LG00Cert
