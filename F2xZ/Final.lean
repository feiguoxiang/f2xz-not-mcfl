/-
  The main theorem in its final form: no multiple context-free grammar in the sense of
  Seki et al. generates the word problem of F₂ × ℤ, where the word problem is defined by
  the group presentation or by evaluation in groups.
-/
import F2xZ.Main
import F2xZ.Group
import F2xZ.NormalForm

namespace F2xZ

/-- The main theorem for grammars that may erase components. -/
theorem wp_not_gmcf : ¬ ∃ (N : Type) (G : GMCFG N Sym), ∀ w, G.Lang w ↔ WP w := by
  rintro ⟨N, G, hG⟩
  obtain ⟨N', G', hG'⟩ := exists_nonerasing G
  exact wp_not_mcf ⟨N', G', fun w => (hG' w).trans (hG w)⟩

/-- **The word problem of F₂ × ℤ is not multiple context-free.**  There is no multiple
    context-free grammar whose language is the set of words that are equal to the empty
    word in the group ⟨a, b, t | t a = a t, t b = b t⟩. -/
theorem word_problem_not_mcf :
    ¬ ∃ (N : Type) (G : GMCFG N Sym), ∀ w, G.Lang w ↔ GEq w [] := by
  rintro ⟨N, G, hG⟩
  exact wp_not_gmcf ⟨N, G, fun w => (hG w).trans (wp_iff_geq w).symm⟩

/-- The same statement with the word problem defined by evaluation in groups. -/
theorem word_problem_not_mcf' :
    ¬ ∃ (N : Type) (G : GMCFG N Sym), ∀ w, G.Lang w ↔
      ∀ (H : Grp) (a b t : H.carrier), H.mul t a = H.mul a t → H.mul t b = H.mul b t →
        eval H a b t w = H.one := by
  rintro ⟨N, G, hG⟩
  exact wp_not_gmcf ⟨N, G, fun w => (hG w).trans (wp_iff_trivial w).symm⟩

end F2xZ
