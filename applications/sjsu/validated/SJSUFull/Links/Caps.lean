/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replace.Conclusion

/-!
A proof of one block can store just the two integer caps used by the local
tests. The final theorem requires agreement with the actual comparison
row at that absolute time.
-/

public section
noncomputable section
namespace SJSULinks
open SJSUReplay SJSUWords SJSUReplace

variable {rev : Bool} {k f p n : Nat} {u w v : Vertex}

theorem fragment (h : Chain SJSUFast.check (caps f p) n u w)
    (hf : f = (rowAt rev (10000*k)).frame) (hp : p = (rowAt rev (10000*k)).inverse)
    (hn : n ≤ 10000) : Piece rev (10000*k) n u w :=
  ((SJSUFast.path h).sameCaps hf hp).piece (by omega)

theorem block (a : beginAt rev k u = true) (h : Chain SJSUFast.check (caps f p) 10000 u w)
    (hf : f = (rowAt rev (10000*k)).frame) (hp : p = (rowAt rev (10000*k)).inverse)
    (b : endAt rev k w v = true) : Block rev k u v :=
  fromChain a ((SJSUFast.path h).sameCaps hf hp) b

end SJSULinks
end
