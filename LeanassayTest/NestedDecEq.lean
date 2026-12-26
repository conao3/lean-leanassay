import Leanassay
import Examples.Forms.Nested

/-! Decidable equality that `ensureInstances` writes for nested inductive types. -/

open Lean Elab Command Leanassay

namespace NestedDecEqTests

inductive Rose (α : Type u) where
  | tip
  | node (value : α) (children : List (Rose α)) (extra : Option (Nat × Rose α))

/-- The proof fields of a container the type is nested in are equal without comparison. -/
structure Bounded where
  limit : { n : Nat // n < 10 }
  children : { xs : Array Nat // xs.size < 3 }
  next : List Bounded

private inductive Hidden where
  | stop
  | go (rest : Option Hidden)

inductive Wide where
  | a | b | c | d | e | f | g | h | i | j | k | l
  | all (items : List Wide)
  | pair (left right : Wide)

/-- A function field has no decidable equality, and neither does the type. -/
inductive Branch where
  | leaf
  | node (next : Nat → Branch) (children : List Branch)

run_cmd
  for ty in [``Rose, ``Bounded, ``Hidden, ``Wide, ``Branch, ``Forms.Nested.Json,
      ``Forms.Nested.Stmt, ``Forms.Nested.Term] do
    ensureInstances ty

-- Each function is structurally recursive, so the kernel can compute it.
example : Rose.node 1 [.tip, .node 2 [] none] none = Rose.node 1 [.tip, .node 2 [] none] none := by
  decide
example : Rose.node 1 [.tip] (some (3, .tip)) ≠ Rose.node 1 [.tip] (some (4, .tip)) := by decide
example : Bounded.mk ⟨1, by decide⟩ ⟨#[1], by decide⟩ [] ≠ ⟨⟨1, by decide⟩, ⟨#[2], by decide⟩, []⟩ := by
  decide
example : Hidden.go (some .stop) ≠ Hidden.go none := by decide
example : Wide.all [.a, .pair .b .l] = Wide.all [.a, .pair .b .l] := by decide
example : Wide.all [.a, .pair .b .l] ≠ Wide.all [.a, .pair .b .k] := by decide

example : Forms.Nested.Json.obj [("a", .arr #[.null])] ≠ .obj [("a", .arr #[.num 0])] := by decide

example : Forms.Nested.Stmt.expr (.lam [.block [], .expr (.lit 1)]) ≠
    .expr (.lam [.block [], .expr (.lit 2)]) := by decide

/-- info: 'NestedDecEqTests.NestedDecEqTests.Rose.assayDecEq' does not depend on any axioms -/
#guard_msgs in
#print axioms NestedDecEqTests.Rose.assayDecEq

/-- error: failed to synthesize
  DecidableEq Branch

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
#synth DecidableEq Branch

end NestedDecEqTests
