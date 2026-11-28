/-
  The word problem of F₂ × ℤ: basic definitions.

  Letters, the projection to free-group words, the word problem `WP`, and the counting
  automaton used to define the function `Psi` on free-group words.
-/
import F2xZ.MCFG
import F2xZ.FreeGroup

namespace F2xZ

/-- The six letters: the generators `a`, `b`, `t` and their inverses `A`, `B`, `T`. -/
inductive Sym where
  | a | A | b | B | t | T
  deriving DecidableEq, Repr

/-- Free-group words over two generators.  The first component is `false` for the
    generator `a` and `true` for `b`; the second is `true` for the generator itself and
    `false` for its inverse. -/
abbrev FW := FGWord Bool

/-- The free-group letter of a symbol; `t` and `T` have none. -/
def Sym.toFree : Sym → Option (Bool × Bool)
  | .a => some (false, true)
  | .A => some (false, false)
  | .b => some (true, true)
  | .B => some (true, false)
  | .t => none
  | .T => none

/-- Erase `t`, `T` and read the rest as a free-group word. -/
def proj (w : List Sym) : FW := w.filterMap Sym.toFree

/-- The word problem of `F₂ × ℤ` with respect to the generators `a, b, t`:
    the free part reduces to the empty word and `t`, `T` occur equally often. -/
def WP (w : List Sym) : Prop :=
  FGWord.stk (proj w) = [] ∧ w.count Sym.t = w.count Sym.T

/-! ### The counting automaton

It reads a free-group word from left to right and emits the number `n` each time it has
just read a factor `b aⁿ b b` with `n ≥ 1`. -/

/-- States: `s0` nothing useful seen; `s1 n` the last letters are `b aⁿ`;
    `s2 n` the last letters are `b aⁿ b` with `n ≥ 1`. -/
inductive St where
  | s0
  | s1 (n : Nat)
  | s2 (n : Nat)
  deriving DecidableEq, Repr

/-- One step: the new state and the emitted number, if any. -/
def step : St → Bool × Bool → St × Option Nat
  | .s0, (true, true) => (.s1 0, none)
  | .s1 0, (true, true) => (.s1 0, none)
  | .s1 (n + 1), (true, true) => (.s2 (n + 1), none)
  | .s2 n, (true, true) => (.s1 0, some n)
  | .s0, (false, true) => (.s0, none)
  | .s1 n, (false, true) => (.s1 (n + 1), none)
  | .s2 _, (false, true) => (.s1 1, none)
  | _, (_, false) => (.s0, none)

/-- The list of numbers emitted while reading `u` from state `q`. -/
def run : St → FW → List Nat
  | _, [] => []
  | q, x :: u =>
    match (step q x).2 with
    | some n => n :: run (step q x).1 u
    | none => run (step q x).1 u

/-- The state reached after reading `u` from state `q`. -/
def after : St → FW → St
  | q, [] => q
  | q, x :: u => after (step q x).1 u

/-- Numbers emitted on `u` from the initial state. -/
def occ (u : FW) : List Nat := run .s0 u

/-- Linear functionals in a weight function `ω : ℕ → ℤ`. -/
abbrev Fn := (Nat → Int) → Int

/-- The functional `ω ↦ Σ_{n ∈ l} ω n`. -/
def ev (l : List Nat) : Fn := fun ω => (l.map ω).sum

/-- The counting function: occurrences in `u` minus occurrences in the inverse of `u`. -/
def Psi (u : FW) : Fn := fun ω => ev (occ u) ω - ev (occ (FGWord.inv u)) ω

/-- `f` is a signed sum of at most `K` evaluations `ω n`, uniformly in `ω`. -/
def Short (K : Nat) (f : Fn) : Prop :=
  ∃ ps ns : List Nat, ps.length + ns.length ≤ K ∧ ∀ ω, f ω = ev ps ω - ev ns ω

end F2xZ
