/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Full.K1

/-!
# LG00 cfgFull checkpoint (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

/-- The checkpoint of the cfgFull chain (generated). -/
noncomputable def lg00CkptFull : ComposeCkpt LGF where
  segs :=
    (lg00SegsFull_0 ++ lg00SegsFull_1 ++ lg00SegsFull_2 ++ lg00SegsFull_3 ++ lg00SegsFull_4 ++
      lg00SegsFull_5 ++ lg00SegsFull_6 ++ lg00SegsFull_7 ++ lg00SegsFull_8 ++ lg00SegsFull_9 ++
      lg00SegsFull_10 ++ lg00SegsFull_11 ++ lg00SegsFull_12 ++ lg00SegsFull_13 ++ lg00SegsFull_14
      ++ lg00SegsFull_15 ++ lg00SegsFull_16)
  metas :=
    (lg00MetasFull_0 ++ lg00MetasFull_1 ++ lg00MetasFull_2 ++ lg00MetasFull_3 ++ lg00MetasFull_4 ++
      lg00MetasFull_5 ++ lg00MetasFull_6 ++ lg00MetasFull_7 ++ lg00MetasFull_8 ++ lg00MetasFull_9
      ++ lg00MetasFull_10 ++ lg00MetasFull_11 ++ lg00MetasFull_12 ++ lg00MetasFull_13 ++
      lg00MetasFull_14 ++ lg00MetasFull_15 ++ lg00MetasFull_16)
  ledger :=
    (lg00LedgerFull_0 ++ lg00LedgerFull_1 ++ lg00LedgerFull_2 ++ lg00LedgerFull_3 ++
      lg00LedgerFull_4 ++ lg00LedgerFull_5 ++ lg00LedgerFull_6 ++ lg00LedgerFull_7)

end KAM.LG00Cert
