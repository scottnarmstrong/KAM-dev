/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Data.Cert

/-!
# LG00-CERT pilot: `Embedding`
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00_embedding : checkEmbedding lg00Cert = true := by decide +kernel

end KAM.LG00Cert
