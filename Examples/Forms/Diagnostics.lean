namespace Forms.LeakedScope

def hiddenHelper : Nat := 42

end Forms.LeakedScope

open Forms.LeakedScope

def topLevelBump (b : Bool) : Nat :=
  if b then 1 else 2

theorem topLevelBump_spec (b : Bool) :
    topLevelBump b = (if b then 1 else 2) ∧ hiddenHelper = 42 := by
  cases b <;> decide

namespace Forms.Diagnostics

def inc (n : Nat) : Nat := n + 1

theorem inc_pos (n : Nat) : 0 < inc n :=
  Nat.zero_lt_succ n

theorem inc_empty (i : Fin 0) : inc i.val = i.val + 1 :=
  Fin.elim0 i

theorem inc_vacuous (n : Nat) (h : n < 0) : inc n = 0 :=
  False.elim (Nat.not_lt_zero n h)

end Forms.Diagnostics

namespace proved.otherMod

def adjust (n : Nat) : Nat := n

end proved.otherMod

namespace proved.auditMod

namespace ConflictingOpen
def adjust : String := "bad"
end ConflictingOpen

section ClosedBeforeAudit
open ConflictingOpen
variable (n : String)
def closedDummy : Nat := n.length + adjust.length
end ClosedBeforeAudit

structure AdjustCfg where
  adjust : Nat

def applyNamed (adjust : Nat := 0) : Nat := adjust

def adjust (n : Nat) : Nat :=
  let cfg : AdjustCfg := { adjust := applyNamed (adjust := proved.otherMod.adjust n) }
  match cfg with
  | ⟨v⟩ => v + 1

theorem adjust_eq (n : Nat) : adjust n = n + 1 := rfl

end proved.auditMod

namespace Forms.DupCaller

def invert (b : Bool) : Bool := !b

namespace Alpha
def relay (b : Bool) : Bool := invert b
end Alpha

namespace Beta
def relay (b : Bool) : Bool := invert b
end Beta

theorem relays_spec (b : Bool) : Alpha.relay b = !b ∧ Beta.relay b = !b := by
  cases b <;> decide

end Forms.DupCaller

namespace Forms.MutantSyntax

def signedCode : Option Bool → Int
  | some true => 1
  | some false => -1
  | (x : Option Bool) => if x.isSome then 0 else -2

theorem signedCode_spec :
    signedCode (some true) = 1 ∧
    signedCode (some false) = -1 ∧
    signedCode none = -2 := by
  decide

end Forms.MutantSyntax

namespace Forms.AssumedBoundary

def inBounds (xs : Array Nat) (n : Nat) : Prop :=
  n < xs.size

def edgeSum (xs : Array Nat) (h : ∀ i : Fin 4, inBounds xs i.val) : Nat :=
  xs[0]'(h ⟨0, by decide⟩) + xs[3]'(h ⟨3, by decide⟩)

theorem edgeSum_eq (xs : Array Nat) (h : ∀ i : Fin 4, inBounds xs i.val) :
    edgeSum xs h = xs[0]'(h ⟨0, by decide⟩) + xs[3]'(h ⟨3, by decide⟩) := rfl

end Forms.AssumedBoundary

namespace Forms.ParamInduct

inductive Boxed (α : Type) where
  | item (val : α)
  deriving Repr, DecidableEq

def unboxBool (b : Boxed Bool) : Bool :=
  match b with
  | .item x => !x

theorem unboxBool_item (x : Bool) : unboxBool (.item x) = !x := rfl

end Forms.ParamInduct

namespace Forms.CheckBounds

class NonIntTag (α : Type) where
  label : α → Nat

def keepTagged {α : Type} [NonIntTag α] (x : α) : α := x

theorem keepTagged_eq {α : Type} [NonIntTag α] (x : α) : keepTagged x = x := rfl

def evenByRec (n : Nat) : Prop :=
  Nat.rec True (fun _ prev => ¬ prev) n

def alwaysTwo (b : Bool) : Nat :=
  if b then 2 else 2

theorem alwaysTwo_even (b : Bool) : alwaysTwo b = 2 ∧ evenByRec (alwaysTwo b) := by
  cases b <;> exact ⟨rfl, fun h => h trivial⟩

end Forms.CheckBounds

namespace Forms.Collide

namespace Left
def step (b : Bool) : Bool := !b
end Left

namespace Right
def step (b : Bool) : Bool := b
end Right

theorem steps_spec (b : Bool) : Left.step b = !b ∧ Right.step b = b := by
  cases b <;> decide

end Forms.Collide
