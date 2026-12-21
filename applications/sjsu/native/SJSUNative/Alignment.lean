/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Directions.Conclusion
public meta import SJSUFull.Directions.Region

/-!
The extra compiled decision checks only the two first frames, against
the same input strings as the joint orbit proof. It can be reused with
any checked prefix.
-/

public section
namespace SJSUNative.Alignment
open SJSUDirections

theorem verified : aligned = true := by native_decide

#print axioms verified

end SJSUNative.Alignment
