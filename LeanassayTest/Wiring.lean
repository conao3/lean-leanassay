import Leanassay

/-!
Copies that don't stand in for the original: a definition that reaches the audited function through
a notation keeps calling the original (`unwired`), and a function whose context is not copied
doesn't elaborate even unmodified. `#assay` is run inside a namespace, and `universe` commands are part
of the copied context. The audited functions come before the first `#guard_msgs`, whose expected output
would otherwise move the lines in the labels.
-/

namespace Wiring

def join (a b : Nat) : Nat := a + b

notation:65 a:65 " ⊹ " b:66 => join a b

def joinTwice (a b : Nat) : Nat := a ⊹ b ⊹ b

theorem joinTwice_eq (a b : Nat) : joinTwice a b = a + b + b := rfl

section
local notation "unit!" => 1

def next (n : Nat) : Nat := n + unit!
end

theorem next_eq (n : Nat) : next n = n + 1 := rfl

universe u

def pick {α : Type u} (n : Nat) (a b : α) : α :=
  if n = 0 then a else b

theorem pick_eq (n a b : Nat) : pick n a b = if n = 0 then a else b := rfl

/--
info: theorems, run on the original functions:
  T1 joinTwice_eq: 1000/1000 random inputs satisfy the hypotheses

mutant                      T1   verdict
join := fun _ _ => default       unwired
join := fun _ _ => zero          unwired
join := fun x _ => x             unwired
join := fun _ x => x             unwired
join: 13:33: + ↦ -               unwired

5 mutants: 0 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 5 unwired, 0 errors
---
warning: 5 broken versions of `Wiring.join` were not run, because the copies still use original definitions: the copy of `Wiring.joinTwice` uses `Wiring.join`
---
warning: no broken version of `Wiring.join` was killed; the theorems are not shown to constrain it
-/
#guard_msgs in
#assay join

/--
info: theorems, run on the original functions:
  T1 next_eq: 1000/1000 random inputs satisfy the hypotheses

mutant                    T1   verdict
next := fun _ => default  ✗    killed
next := fun _ => zero     ✗    killed
next := fun x => x        ✗    killed

4 mutants: 3 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 1 stillborn, 0 unwired, 0 errors
---
warning: the unmodified copy of `Wiring.next` does not elaborate, so the broken versions that edit its body are stillborn: Unknown identifier `unit!`
-/
#guard_msgs in
#assay next

/--
info: theorems, run on the original functions:
  T1 pick_eq: 1000/1000 random inputs satisfy the hypotheses

mutant                                T1   verdict
pick: 32:17: swap the branches of if  ✗    killed
pick: 32:8: = ↦ ≠                     ✗    killed
pick: 32:10: 0 ↦ 1                    ✗    killed

3 mutants: 3 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
-/
#guard_msgs in
#assay pick

end Wiring
