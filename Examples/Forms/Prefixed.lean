namespace Forms.Prefixed

def double (n : Nat) : Nat := n + n

theorem double.spec (n : Nat) : double n = 2 * n := by
  simp [double]
  omega

end Forms.Prefixed
