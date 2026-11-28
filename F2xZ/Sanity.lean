/-
  Sanity checks for the definition of the word problem.
-/
import F2xZ.Main

namespace F2xZ

open Sym

instance (w : List Sym) : Decidable (WP w) := by
  unfold WP
  exact inferInstance

example : WP [] := by decide
example : WP [a, A] := by decide
example : WP [a, t, b, B, A, T] := by decide
example : WP [t, a, b, T, B, A] := by decide
example : ¬ WP [a, b, A, B] := by decide
example : ¬ WP [t] := by decide
example : ¬ WP [a, A, t, t, T] := by decide
example : ¬ WP [a, b] := by decide

/-- Every witness word is in the word problem. -/
example (d e : Nat) : WP (wit d e).word :=
  ⟨Tree.word_trivial _ (wit_good d e).2.2, by rw [wit_count_t, wit_count_T]⟩

end F2xZ
