import Plausible

namespace Forms.SamplerOverrides

open Plausible

inductive Item where
  | ordinary
  | selected
  deriving Repr, DecidableEq

instance : Shrinkable Item where
  shrink _ := []

instance : Arbitrary Item where
  arbitrary := pure .ordinary

instance : Arbitrary (List Item) where
  arbitrary := pure [.selected]

abbrev Items := List Item

abbrev Payload (_ : Nat) := List Item

abbrev Dom (_ : Nat) := Nat

def startsSelected (xs : Items) : Bool :=
  xs.head? == some .selected

theorem startsSelected_list (xs : List Item) (h : xs.head? = some .selected) :
    startsSelected xs = true := by
  simp [startsSelected, h]

theorem startsSelected_nested (xs : Option Items)
    (h : (xs.getD []).head? = some .selected) : startsSelected (xs.getD []) = true :=
  startsSelected_list _ h

theorem startsSelected_pair (p : (Nat → Bool) × List Item) (h : p.2.head? = some .selected) :
    startsSelected p.2 = true :=
  startsSelected_list _ h

theorem startsSelected_sigma (p : Sigma fun k : Nat => Payload k)
    (h : p.2.head? = some .selected) : startsSelected p.2 = true :=
  startsSelected_list _ h

theorem startsSelected_sigma_fn (p : Sigma fun k : Nat => (Dom k → Bool) × List Item)
    (h : p.2.2.head? = some .selected) : startsSelected p.2.2 = true :=
  startsSelected_list _ h

theorem startsSelected_ulift (xs : ULift (List Item)) (h : xs.down.head? = some .selected) :
    startsSelected xs.down = true :=
  startsSelected_list _ h

theorem startsSelected_noshrink (xs : NoShrink (List Item))
    (h : xs.get.head? = some .selected) : startsSelected xs.get = true :=
  startsSelected_list _ h

def depIndex (p : Sigma fun n : Nat => Fin n) : Nat :=
  p.2.val

theorem depIndex_lt (p : Sigma fun n : Nat => Fin n) : depIndex p < p.1 :=
  p.2.isLt

instance : Arbitrary (Array (Nat → Bool)) where
  arbitrary := pure (Array.replicate 40 (fun _ => true))

def callbackCount (fs : Array (Nat → Bool)) : Nat :=
  fs.size

theorem callbackCount_eq (fs : Array (Nat → Bool)) (h : fs.size = 40) :
    callbackCount fs = 40 :=
  h

instance (priority := high) : SampleableExt (Array Item) where
  proxy := Unit
  interp _ := #[.selected]

def firstSelected (xs : Array Item) : Bool :=
  xs[0]? == some .selected

theorem firstSelected_eq (xs : Array Item) (h : xs[0]? = some .selected) :
    firstSelected xs = true := by
  simp [firstSelected, h]

end Forms.SamplerOverrides
