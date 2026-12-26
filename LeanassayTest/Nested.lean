import Leanassay
import Examples.Forms.Nested

/--
info: theorems, run on the original functions:
  T1 isNull_wrap: 1000/1000 random inputs satisfy the hypotheses

mutant                                         T1   verdict
wrap := fun _ => null                          ✗    killed
wrap := fun x => x                             ·    HOLE
wrap: 14:14: | value => .arr #[value] ↦ .null  ✗    killed

4 mutants: 2 killed, 1 holes, 0 untested, 0 equivalent, 0 timed out, 1 stillborn, 0 unwired, 0 errors
---
warning: hole: `wrap := fun x => x` satisfies every theorem but changes the output on an input that satisfies the hypotheses of isNull_wrap: value := Forms.Nested.Json.num 0
-/
#guard_msgs in
#assay Forms.Nested.Json.wrap

/--
info: theorems, run on the original functions:
  T1 optimize_length: 1000/1000 random inputs satisfy the hypotheses

mutant                                   T1   verdict
simplify := fun x => x                   ·    HOLE
simplify: 43:31: swap the operands of %  ·    HOLE
simplify: 43:31: % ↦ /                   ·    HOLE
simplify: 43:33: 10 ↦ 11                 ·    HOLE
simplify: 43:33: 10 ↦ 9                  ·    HOLE

7 mutants: 0 killed, 5 holes, 0 untested, 0 equivalent, 0 timed out, 2 stillborn, 0 unwired, 0 errors
---
warning: no broken version of `Forms.Nested.Term.simplify` was killed; the theorems are not shown to constrain it
---
warning: hole: `simplify := fun x => x` satisfies every theorem but changes the output on an input that satisfies the hypotheses of optimize_length: program := [Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 10),
 Forms.Nested.Stmt.block
   [Forms.Nested.Stmt.block [], Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 1), Forms.Nested.Stmt.block []],
 Forms.Nested.Stmt.expr
   (Forms.Nested.Term.lam
     [Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 0),
      Forms.Nested.Stmt.block [Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 0)]]),
 Forms.Nested.Stmt.expr
   (Forms.Nested.Term.lam
     [Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 2),
      Forms.Nested.Stmt.expr (Forms.Nested.Term.lam [Forms.Nested.Stmt.block []])]),
 Forms.Nested.Stmt.expr (Forms.Nested.Term.lam []),
 Forms.Nested.Stmt.expr (Forms.Nested.Term.lam [Forms.Nested.Stmt.expr (Forms.Nested.Term.lam [])]),
 Forms.Nested.Stmt.block
   [Forms.Nested.Stmt.block [],
    Forms.Nested.Stmt.block [],
    Forms.Nested.Stmt.block [Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 0)]],
 Forms.Nested.Stmt.expr
   (Forms.Nested.Term.lam
     [Forms.Nested.Stmt.expr (Forms.Nested.Term.lam []),
      Forms.Nested.Stmt.block [Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 0)]])]
---
warning: hole: `simplify: 43:31: swap the operands of %` satisfies every theorem but changes the output on an input that satisfies the hypotheses of optimize_length: program := [Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 0)]
---
warning: hole: `simplify: 43:31: % ↦ /` satisfies every theorem but changes the output on an input that satisfies the hypotheses of optimize_length: program := [Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 1)]
---
warning: hole: `simplify: 43:33: 10 ↦ 11` satisfies every theorem but changes the output on an input that satisfies the hypotheses of optimize_length: program := [Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 10),
 Forms.Nested.Stmt.block
   [Forms.Nested.Stmt.block [], Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 1), Forms.Nested.Stmt.block []],
 Forms.Nested.Stmt.expr
   (Forms.Nested.Term.lam
     [Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 0),
      Forms.Nested.Stmt.block [Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 0)]]),
 Forms.Nested.Stmt.expr
   (Forms.Nested.Term.lam
     [Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 2),
      Forms.Nested.Stmt.expr (Forms.Nested.Term.lam [Forms.Nested.Stmt.block []])]),
 Forms.Nested.Stmt.expr (Forms.Nested.Term.lam []),
 Forms.Nested.Stmt.expr (Forms.Nested.Term.lam [Forms.Nested.Stmt.expr (Forms.Nested.Term.lam [])]),
 Forms.Nested.Stmt.block
   [Forms.Nested.Stmt.block [],
    Forms.Nested.Stmt.block [],
    Forms.Nested.Stmt.block [Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 0)]],
 Forms.Nested.Stmt.expr
   (Forms.Nested.Term.lam
     [Forms.Nested.Stmt.expr (Forms.Nested.Term.lam []),
      Forms.Nested.Stmt.block [Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 0)]])]
---
warning: hole: `simplify: 43:33: 10 ↦ 9` satisfies every theorem but changes the output on an input that satisfies the hypotheses of optimize_length: program := [Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 9),
 Forms.Nested.Stmt.block
   [Forms.Nested.Stmt.expr (Forms.Nested.Term.lam [Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 0)]),
    Forms.Nested.Stmt.block [],
    Forms.Nested.Stmt.block []],
 Forms.Nested.Stmt.expr
   (Forms.Nested.Term.lam
     [Forms.Nested.Stmt.block [Forms.Nested.Stmt.block []],
      Forms.Nested.Stmt.expr (Forms.Nested.Term.lit 0),
      Forms.Nested.Stmt.block []])]
-/
#guard_msgs in
#assay Forms.Nested.Term.simplify
