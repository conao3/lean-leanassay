namespace Forms.ZeroKill

def double (n : Nat) : Nat := n + n

theorem double_spec (n : Nat) : double n = 2 * n := by
  simp [double]
  omega

theorem double_nonneg (n : Nat) : double n ≥ 0 := Nat.zero_le _

end Forms.ZeroKill
