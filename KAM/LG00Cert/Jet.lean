/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.JetOps0
public import KAM.LG00Cert.JetOps1
public import KAM.LG00Cert.JetOps2
public import KAM.LG00Cert.JetOps3
public import KAM.LG00Cert.JetOps4
public import KAM.LG00Cert.JetOps5
public import KAM.LG00Cert.JetOps6
public import KAM.Certificate.Expr.Slp

/-!
# The LG00 jet literal (generated)

The compiled jet of `lg00Ham` as a literal (`HamJet`), for the jet bridge.
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate

/-- The jet of `lg00Ham` (mirror of the landed compiler): 7816 operations. -/
def lg00Jet : HamJet where
  prog := ⟨
    lg00Ops0 ++ (lg00Ops1 ++ (lg00Ops2 ++ (lg00Ops3 ++ (lg00Ops4 ++ (lg00Ops5 ++ (lg00Ops6 ++
      (lg00Ops7 ++ (lg00Ops8 ++ (lg00Ops9 ++ (lg00Ops10 ++ (lg00Ops11 ++ (lg00Ops12 ++ (lg00Ops13
      ++ (lg00Ops14 ++ (lg00Ops15 ++ (lg00Ops16 ++ (lg00Ops17 ++ (lg00Ops18 ++ (lg00Ops19 ++
      (lg00Ops20 ++ (lg00Ops21 ++ (lg00Ops22 ++ (lg00Ops23 ++ (lg00Ops24 ++ (lg00Ops25 ++
      (lg00Ops26 ++ (lg00Ops27 ++ (lg00Ops28 ++ (lg00Ops29 ++ (lg00Ops30 ++ (lg00Ops31 ++
      (lg00Ops32 ++ (lg00Ops33 ++ (lg00Ops34 ++ (lg00Ops35 ++ (lg00Ops36 ++ (lg00Ops37 ++
      (lg00Ops38 ++ (lg00Ops39)))))))))))))))))))))))))))))))))))))))⟩
  v0 := 7731
  d1 := [7732, 7733, 7734, 7735]
  d2 :=
    [[7736, 7737, 7738, 7739], [7740, 7741, 7742, 7743], [7744, 7745, 7746, 7747], [7748, 7749,
      7750, 7751]]
  d3 :=
    [[[7752, 7753, 7754, 7755], [7756, 7757, 7758, 7759], [7760, 7761, 7762, 7763], [7764, 7765,
      7766, 7767]], [[7768, 7769, 7770, 7771], [7772, 7773, 7774, 7775], [7776, 7777, 7778, 7779],
      [7780, 7781, 7782, 7783]], [[7784, 7785, 7786, 7787], [7788, 7789, 7790, 7791], [7792, 7793,
      7794, 7795], [7796, 7797, 7798, 7799]], [[7800, 7801, 7802, 7803], [7804, 7805, 7806, 7807],
      [7808, 7809, 7810, 7811], [7812, 7813, 7814, 7815]]]

end KAM.LG00Cert
