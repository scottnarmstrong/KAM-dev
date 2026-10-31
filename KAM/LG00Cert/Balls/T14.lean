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
# LG00 disc pass, chunk 14 (generated)

Ops `[2800, 3000)` from the checkpoint.
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00Balls14 :
    lg00BR 2800 lg00BallAcc14 lg00Ops14 = some lg00BallAcc15 :=
  ballsRev_of_chunkOk (by decide +kernel)

end KAM.LG00Cert
