namespace Forms.Unsigned

def step32 (n : UInt32) : UInt32 :=
  if n = 0xFFFFFFFF then 0 else n + 1

def step64 (n : UInt64) : UInt64 :=
  if n = 0xFFFFFFFFFFFFFFFF then 0 else n + 1

theorem step32_adds_one (n : UInt32) : step32 n = n + 1 := by
  unfold step32
  split
  · rename_i h
    subst n
    decide
  · rfl

theorem step64_adds_one (n : UInt64) : step64 n = n + 1 := by
  unfold step64
  split
  · rename_i h
    subst n
    decide
  · rfl

end Forms.Unsigned
