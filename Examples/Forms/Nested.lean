/-! Functions that return nested inductive types, which Lean derives no `DecidableEq` for. -/

namespace Forms.Nested

inductive Json where
  | null
  | num (value : Nat)
  | arr (items : Array Json)
  | obj (fields : List (String × Json))

/-- Wraps a value in an array, unless it is `null`. -/
def Json.wrap : Json → Json
  | .null => .null
  | value => .arr #[value]

def Json.isNull : Json → Bool
  | .null => true
  | _ => false

theorem isNull_wrap (value : Json) : value.wrap.isNull = value.isNull := by
  cases value <;> rfl

mutual

inductive Stmt where
  | block (body : List Stmt)
  | expr (value : Term)

inductive Term where
  | lit (value : Nat)
  | lam (body : List Stmt)

end

mutual

/-- Reduces the literals modulo 10. -/
def Stmt.simplify : Stmt → Stmt
  | .block body => .block (simplifyAll body)
  | .expr value => .expr value.simplify

def Term.simplify : Term → Term
  | .lit value => .lit (value % 10)
  | .lam body => .lam (simplifyAll body)

def simplifyAll : List Stmt → List Stmt
  | [] => []
  | stmt :: rest => stmt.simplify :: simplifyAll rest

end

/-- Reaches `Term.simplify` only through the other functions of its block. -/
def optimize (program : List Stmt) : List Stmt := simplifyAll program

theorem optimize_length (program : List Stmt) : (optimize program).length = program.length := by
  induction program with
  | nil => rfl
  | cons stmt rest ih => simpa [optimize, simplifyAll] using ih

end Forms.Nested
