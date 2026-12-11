namespace Forms.UntestableCompare

structure Box where
  val : Nat

noncomputable instance : DecidableEq Box := fun a b => Classical.propDecidable (a = b)

def mkBox (n : Nat) : Box := ⟨n + 1⟩

theorem mkBox_nonneg (n : Nat) : (mkBox n).val ≥ 0 := Nat.zero_le _

end Forms.UntestableCompare
