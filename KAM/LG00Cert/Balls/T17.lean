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
# LG00 disc pass, chunk 17 (generated)

Ops `[3400, 3600)` from the checkpoint.
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00Balls17 :
    lg00BR 3400 lg00BallAcc17 lg00Ops17 = some lg00BallAcc18 :=
  ballsRev_of_chunkOk (by decide +kernel)

end KAM.LG00Cert
