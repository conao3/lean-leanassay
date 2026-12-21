import Leanassay

deriving instance DecidableEq for Except

/-- info: fun a b => instDecidableEqExcept_leanassayTest a b -/
#guard_msgs in
#synth DecidableEq (Except Bool Nat)
