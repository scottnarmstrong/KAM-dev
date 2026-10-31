/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Balls.Acc
public import KAM.LG00Cert.Data.Cert
public import KAM.LG00Cert.Jet
public import KAM.LG00Cert.Kernel.BallSplit

/-!
# LG00 disc pass, chunk 23 (generated)

Ops `[4600, 4800)` from the checkpoint.
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00Balls23 :
    lg00BR 4600 lg00BallAcc23 lg00Ops23 = some lg00BallAcc24 :=
  ballsRev_of_chunkOk (by decide +kernel)

end KAM.LG00Cert
