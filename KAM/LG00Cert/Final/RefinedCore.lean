/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Final.RC0
public import KAM.LG00Cert.Final.RC1
public import KAM.LG00Cert.Final.RC2
public import KAM.LG00Cert.Final.RC3
public import KAM.LG00Cert.Final.RC4
public import KAM.LG00Cert.Final.RC5

/-!
# LG00-CERT final: refinedCore (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp KAM.CertificateSharp.V2 CertArith

theorem lg00_refinedCore : refinedCore 2 lg00Cert.params lg00Cert.freqBox lg00RW = true :=
  refinedCore_of lg00RC0 lg00RC1 lg00RC2 lg00RC3 lg00RC4 lg00RC5

end KAM.LG00Cert
