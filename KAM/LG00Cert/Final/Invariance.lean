/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Full.T1090
public import KAM.LG00Cert.Full.T1091
public import KAM.LG00Cert.Final.InvRow0
public import KAM.LG00Cert.Final.InvRow1
public import KAM.LG00Cert.Final.InvRow2
public import KAM.LG00Cert.Final.InvRow3
public import KAM.LG00Cert.Final.EnergyRes
public import KAM.LG00Cert.Pilot.JetBridge
public import KAM.LG00Cert.Kernel.StageTwo
public import KAM.CertificateSharp.Kernel.SegBridges

/-!
# LG00-CERT final: checkInvariance and checkEnergy (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp KAM.CertificateSharp.V2 CertArith

theorem lg00_checkInvariance : checkInvariance lg00Cert = true :=
  checkInvariance_of_ckpt lg00Ham_jet lg00CkptFull lg00PlanFull lg00SegsAllFull lg00WantFull
    (forall_lt_four lg00_invRow0 lg00_invRow1 lg00_invRow2 lg00_invRow3)

theorem lg00_checkEnergy : checkEnergy lg00Cert = true :=
  checkEnergy_of_ckpt lg00Ham_jet lg00CkptFull lg00PlanFull lg00SegsAllFull lg00WantEFull
    lg00_energyRes

end KAM.LG00Cert
