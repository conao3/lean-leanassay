import Assay

deriving instance DecidableEq for Except

/-- info: fun a b => instDecidableEqExcept_assayTest a b -/
#guard_msgs in
#synth DecidableEq (Except Bool Nat)
