module

public import ConAgua.L.Syntax

@[expose] public section

/-!
# Frame sizes and leaves

Static facts about an L function body that the x64 code generator (`ConAgua/Compiler/Compile.lean`)
and the inliner (`ConAgua/L/Inline.lean`) share: the bound on the temporaries of a body
(`tempsSB`), the frame size (`frameWords`) and its limit (`maxOff`), and whether a body calls
(`Stmt.hasCall`: a leaf does not). The inliner leaves a function unchanged where inlining would
make its frame larger than the x64 code generator accepts (`Prog.wf`).
-/

namespace L

/-- Frame and table offsets stay below this, so that every displacement and immediate fits in
32 bits. -/
def maxOff : Nat := 2 ^ 28

/-! ## Temporaries

The x64 code generator's `compileE e t` evaluates `e` into `rax` and may write the temporaries
`t, t+1, …, t + tempsE e - 1`. -/

/-- A right operand that needs no temporary: a variable, a global, an array length or a constant
(`simpleOp`, `loadInto`). -/
def Expr.isSimple : Expr → Bool
  | .var _ | .glob _ | .len8 _ | .len64 _ | .const _ => true
  | _ => false

def tempsE : Expr → Nat
  | .bin _ a b | .cmpw _ a b => if Expr.isSimple b then tempsE a else max (tempsE a) (1 + tempsE b)
  | .ld8 _ i | .ld64 _ i | .ldc _ i => tempsE i
  | .ld64t _ t i => if Expr.isSimple t then tempsE i else max (tempsE t) (1 + tempsE i)
  | .len64t _ t => tempsE t
  | .ld8x8 _ i => tempsE i
  | .ld32t _ t i => if Expr.isSimple t then tempsE i else max (tempsE t) (1 + tempsE i)
  | .ld32h _ t i _ => if Expr.isSimple t then tempsE i else max (tempsE t) (1 + tempsE i)
  | _ => 0

def tempsC : Cond → Nat
  | .cmp _ a b => if Expr.isSimple b then tempsE a else max (tempsE a) (1 + tempsE b)
  | .and p q | .or p q => max (tempsC p) (tempsC q)
  | .not p => tempsC p

def tempsArgs : Nat → List Expr → Nat
  | _, [] => 0
  | i, e :: es => max (max (i + 1) (i + tempsE e)) (tempsArgs (i + 1) es)

/-- The temporaries of `compileE` on each of `es`, from `0`. -/
def tempsEs : List Expr → Nat
  | [] => 0
  | e :: es => max (tempsE e) (tempsEs es)

/-- A bound on the temporaries of a statement (`tempsS`, which also knows which `return`s are
compiled without temporaries). -/
def tempsSB : Stmt → Nat
  | .skip | .brk => 0
  | .set _ e | .abort e => tempsE e
  | .ret es => max 1 (tempsArgs 0 es)
  | .st8 _ i e | .st64 _ i e => if Expr.isSimple e then tempsE i else max (tempsE i) (1 + tempsE e)
  | .seq s t => max (tempsSB s) (tempsSB t)
  | .ite c s t => max (tempsC c) (max (tempsSB s) (tempsSB t))
  | .while c s => max (tempsC c) (tempsSB s)
  | .call _ _ args => tempsArgs 0 args
  | .gset _ e => tempsE e
  | .st64t _ _ i e => if Expr.isSimple e then tempsE i else max (tempsE i) (1 + tempsE e)
  | .copy64 .. | .copy8w .. => 1
  | .scan8 .. => 0
  | .st32t _ _ i e => if Expr.isSimple e then tempsE i else max (tempsE i) (1 + tempsE e)

/-- A bound on the number of words in the frame of `fd` (`Prog.wf` checks that it is small). -/
def frameWords (fd : FunDecl) : Nat := fd.nlocals + tempsSB fd.body

/-- Does the statement call? (A leaf does not: the x64 code generator keeps its locals in
registers, the inliner inlines only leaves.) -/
def Stmt.hasCall : Stmt → Bool
  | .seq s t | .ite _ s t => Stmt.hasCall s || Stmt.hasCall t
  | .while _ s => Stmt.hasCall s
  | .call .. => true
  | _ => false

end L
