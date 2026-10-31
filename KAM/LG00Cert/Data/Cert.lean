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
public import KAM.LG00Cert.Data.B0
public import KAM.LG00Cert.Data.B1
public import KAM.LG00Cert.Data.B2
public import KAM.LG00Cert.Data.B3
public import KAM.LG00Cert.Data.B4
public import KAM.LG00Cert.Data.B5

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
  err := (79 / 50000000 : ℚ)
  E0 := lgD0
  disp := 757000000

/-- The frequency box. -/
def lg00Box : FreqBox := [(lgD1, lgD2), ((-12961718757584703 / 312500312500000 : ℚ), 0)]

/-- The embedding. -/
def lg00Emb : CertEmbedding LGF where
  angleDeg := [-1, -1]
  angle :=
    [⟨⟨0⟩, lg00Angle0_0⟩, ⟨⟨0⟩, lg00Angle1_0⟩]
  actionDeg := [0, 0]
  action :=
    [⟨⟨47112492295199936354070⟩, lg00Action0_0⟩, ⟨⟨(Int.negSucc 21427961302628645649351)⟩,
      lg00Action1_0⟩]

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
  [[⟨⟨(Int.negSucc 8032065557180069509905514495)⟩, ⟨0⟩⟩, ⟨⟨4513509478558922436123820032⟩, ⟨0⟩⟩,
    ⟨⟨(Int.negSucc 3986932621699568532201668607)⟩, ⟨0⟩⟩], [⟨⟨4513509503923195537474453504⟩, ⟨0⟩⟩,
    ⟨⟨(Int.negSucc 2536304986892806817646116863)⟩, ⟨0⟩⟩, ⟨⟨330254336964227235521232896⟩, ⟨0⟩⟩],
    [⟨⟨(Int.negSucc 3986932635174338617294192639)⟩, ⟨0⟩⟩, ⟨⟨330254340350934155303845888⟩, ⟨0⟩⟩,
    ⟨⟨359522795138179347637075968⟩, ⟨0⟩⟩]]

/-- The model configuration Full. -/
def lg00CfgFull : ModelConfig LGF where
  cutoff := 25
  taylorN := 30
  halvings := 12
  toMant := CertFixed.toMant lgP
  advice :=
    (lg00BookFull_0 ++ lg00BookFull_1)

/-- The model configuration Low. -/
def lg00CfgLow : ModelConfig LGF where
  cutoff := 15
  taylorN := 30
  halvings := 12
  toMant := CertFixed.toMant lgP
  advice :=
    (lg00BookLow_0 ++ lg00BookLow_1 ++ lg00BookLow_2 ++ lg00BookLow_3)

/-- The enclosure of π. -/
def lg00Pi : PiEnclosure LGF := ⟨⟨248902613312231085230521944622⟩, ⟨5⟩, 72, 21⟩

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
