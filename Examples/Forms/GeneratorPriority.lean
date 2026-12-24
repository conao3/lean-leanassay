import Plausible

namespace Forms.GeneratorPriority

open Plausible

/-- Only the byte 7, at the default priority. -/
instance : Arbitrary UInt8 where
  arbitrary := pure 7

/-- Only the 4-bit value 5, at the default priority. -/
instance : Arbitrary (BitVec 4) where
  arbitrary := pure 5

structure Frame where
  tag : UInt8
  size : UInt16

def isSeven (b : UInt8) : Bool := b == 7

theorem isSeven_direct (b : UInt8) (h : b = 7) : isSeven b = true := by
  subst h
  decide

theorem isSeven_field (f : Frame) (h : f.tag = 7) : isSeven f.tag = true :=
  isSeven_direct _ h

def isFive (b : BitVec 4) : Bool := b == 5

theorem isFive_eq (b : BitVec 4) (h : b = 5) : isFive b = true := by
  subst h
  decide

def isLargest (n : UInt16) : Bool := n == 0xFFFF

theorem isLargest_direct (n : UInt16) (h : n = 0xFFFF) : isLargest n = true := by
  subst h
  decide

theorem isLargest_field (f : Frame) (h : f.size = 0xFFFF) : isLargest f.size = true :=
  isLargest_direct _ h

theorem isLargest_wide (b : BitVec 9) (h : b = 511) : isLargest (b.toNat * 128 + 127).toUInt16 = true := by
  subst h
  decide

end Forms.GeneratorPriority
