/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Batched.Laws
public import SJSUFull.Batched.Tests
public import SJSUFull.Symmetric.Equivalence

/-!
Grouping the signed digits changes neither the Boolean result nor the accepted
endpoint. In particular every rejection by the original test remains a rejection.
-/

public section
namespace SJSUReplay.Batched

theorem coded_eq : coded = SJSUReplay.coded := by
  funext l x
  simp only [coded,SJSUReplay.coded,pack_eq]

theorem second_eq : second = Symmetric.second := by
  funext l x i a
  exact acc_eq _ _ _

theorem tri_eq : tri = Symmetric.tri := by
  funext r
  simp only [tri,Symmetric.tri,pack_eq]

theorem edge_eq : edge = Symmetric.edge := by
  funext q d r star
  simp only [edge,rad,Symmetric.edge,Symmetric.rad,pack_eq]

theorem edges_eq : edges = Symmetric.edges := by
  funext q d x
  simp only [edges,Symmetric.edges,edge_eq]

theorem state_eq : state = Symmetric.state := by
  funext q d x
  simp only [state,Symmetric.state,pack_eq,second_eq]

theorem transport_eq : transport = Symmetric.transport := by
  funext test d
  simp only [transport,Symmetric.transport,coded_eq,tri_eq,second_eq]

theorem interval_eq : interval = Symmetric.interval := by
  funext q d u v
  simp only [interval,Symmetric.interval,coded_eq,edges_eq,state_eq,transport_eq]

end SJSUReplay.Batched

namespace SJSUFeed.Batched

theorem ten_eq : ten = SJSUFeed.ten := by
  rw [ten,SJSUReplay.Batched.interval_eq,SJSUReplay.Symmetric.ten_eq]
  rfl

theorem long_eq (p : SJSUReplay.Giga.Plan) : long p = SJSUFeed.long p := by
  rw [long,SJSUReplay.Batched.interval_eq,SJSUReplay.Symmetric.long_eq]
  rfl

theorem tenGyr_eq : tenGyr = SJSUFeed.tenGyr := by
  rw [tenGyr,SJSUReplay.Batched.interval_eq,SJSUReplay.Symmetric.tenGyr_eq]
  rfl

end SJSUFeed.Batched
