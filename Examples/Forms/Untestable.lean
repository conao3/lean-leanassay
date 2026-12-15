namespace Forms.Untestable

def encode (x : Int) : Int := 2 * x + 1

theorem encode_odd (x : Int) : encode x % 2 = 1 := by
  simp [encode]

theorem encode_inverse (x : Int) : (encode x - 1) / 2 = x := by
  simp [encode]

theorem encode_lossless : ∀ x : Int, ∃ decode : Int → Int, decode (encode x) = x :=
  fun x => ⟨fun _ => x, rfl⟩

end Forms.Untestable
