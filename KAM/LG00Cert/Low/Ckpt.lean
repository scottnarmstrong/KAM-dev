/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Low.K1

/-!
# LG00 cfgLow checkpoint (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

/-- The checkpoint of the cfgLow chain (generated). -/
noncomputable def lg00CkptLow : ComposeCkpt LGF where
  segs :=
    (lg00SegsLow_0 ++ lg00SegsLow_1 ++ lg00SegsLow_2 ++ lg00SegsLow_3 ++ lg00SegsLow_4 ++
      lg00SegsLow_5 ++ lg00SegsLow_6 ++ lg00SegsLow_7 ++ lg00SegsLow_8 ++ lg00SegsLow_9 ++
      lg00SegsLow_10 ++ lg00SegsLow_11 ++ lg00SegsLow_12 ++ lg00SegsLow_13 ++ lg00SegsLow_14)
  metas :=
    (lg00MetasLow_0 ++ lg00MetasLow_1 ++ lg00MetasLow_2 ++ lg00MetasLow_3 ++ lg00MetasLow_4 ++
      lg00MetasLow_5 ++ lg00MetasLow_6 ++ lg00MetasLow_7 ++ lg00MetasLow_8 ++ lg00MetasLow_9 ++
      lg00MetasLow_10 ++ lg00MetasLow_11 ++ lg00MetasLow_12 ++ lg00MetasLow_13 ++ lg00MetasLow_14)
  ledger :=
    (lg00LedgerLow_0 ++ lg00LedgerLow_1 ++ lg00LedgerLow_2 ++ lg00LedgerLow_3 ++ lg00LedgerLow_4 ++
      lg00LedgerLow_5 ++ lg00LedgerLow_6 ++ lg00LedgerLow_7 ++ lg00LedgerLow_8 ++ lg00LedgerLow_9
      ++ lg00LedgerLow_10 ++ lg00LedgerLow_11 ++ lg00LedgerLow_12 ++ lg00LedgerLow_13)

end KAM.LG00Cert
