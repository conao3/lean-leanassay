import Leanassay
import Examples.Forms.Untestable

/--
info: theorems, run on the original functions:
  T1 encode_odd: 1000/1000 random inputs satisfy the hypotheses
  T2 encode_inverse: 1000/1000 random inputs satisfy the hypotheses
  T3 encode_lossless: not executable: `∃ decode, decode (Forms.Untestable.encode x) = x` is not decidable

mutant                      T1  T2  T3   verdict
encode := fun _ => default  ✗   ✗   ?    killed
encode := fun x => x        ✗   ✗   ?    killed
encode: 3:31: 2 ↦ 3         ✗   ✗   ?    killed
encode: 3:31: 2 ↦ 1         ✗   ✗   ?    killed
encode: 3:33: * ↦ +         ✗   ✗   ?    killed
encode: 3:37: + ↦ -         ·   ✗   ?    killed
encode: 3:39: 1 ↦ 2         ✗   ·   ?    killed
encode: 3:39: 1 ↦ 0         ✗   ✗   ?    killed

8 mutants: 8 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
---
warning: encode_lossless is not executable, so no broken version is run against it: `∃ decode, decode (Forms.Untestable.encode x) = x` is not decidable
-/
#guard_msgs in
#assay Forms.Untestable.encode
