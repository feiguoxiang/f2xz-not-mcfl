# The word problem of $F_2 \times \mathbb{Z}$ is not multiple context-free

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24631408.svg)](https://doi.org/10.5281/zenodo.24631408)

**Author:** FEI Guoxiang · ORCID: [`0009-0002-8510-5794`](https://orcid.org/0009-0002-8510-5794) · `gxfguoxiang@gmail.com`

A self-contained Lean 4 formalisation (core library only, zero Mathlib, zero external dependencies, zero `sorry`) proving that the word problem of $F_2 \times \mathbb{Z}$ is not a multiple context-free language (Conjecture 13 of Gilman, Kropholler and Schleimer, 2018).

## Main formalised theorems

In [`F2xZ/Final.lean`](F2xZ/Final.lean):

```lean
/-- Syntactic formulation: equality in the presentation ⟨a, b, t | t a = a t, t b = b t⟩. -/
theorem word_problem_not_mcf :
    ¬ ∃ (N : Type) (G : GMCFG N Sym), ∀ w, G.Lang w ↔ GEq w []

/-- Semantic formulation: universal identity in every group where t commutes with a and b. -/
theorem word_problem_not_mcf' :
    ¬ ∃ (N : Type) (G : GMCFG N Sym), ∀ w, G.Lang w ↔
      ∀ (H : Grp) (a b t : H.carrier), H.mul t a = H.mul a t → H.mul t b = H.mul b t →
        eval H a b t w = H.one
```

Here:
- `GMCFG` ([`F2xZ/NormalForm.lean`](F2xZ/NormalForm.lean)) is the original definition of multiple context-free grammars of Seki, Matsumura, Fujii and Kasami (1991), in which each RHS variable occurs **at most once** in the head (allowing erasing/deletion).
- `GEq` and `Grp` / `eval` ([`F2xZ/Group.lean`](F2xZ/Group.lean)) formalise the word problem of $F_2 \times \mathbb{Z}$ both syntactically via the group presentation and semantically via universal evaluation in groups.
- `#print axioms` reports only the standard Lean axioms `[propext, Classical.choice, Quot.sound]` for `word_problem_not_mcf` and `word_problem_not_mcf'`, and only `[propext, Quot.sound]` for `wp_iff_geq` and `wp_iff_trivial`.

## Building and verifying

Requires Lean `v4.36.0` (installed automatically via [elan](https://github.com/leanprover/elan) from `lean-toolchain`):

```bash
lake build
```

Verify the final statements and their axiom footprints directly:

```bash
lake env lean --stdin <<'EOF'
import F2xZ
#check @F2xZ.word_problem_not_mcf
#check @F2xZ.word_problem_not_mcf'
#print axioms F2xZ.word_problem_not_mcf
#print axioms F2xZ.word_problem_not_mcf'
EOF
```

## Structure

| File | Contents |
|---|---|
| `F2xZ/MCFG.lean` | Linear non-erasing MCFG / LCFRS definitions (`MCFG`, `Yield`, `Lang`) |
| `F2xZ/FreeGroup.lean` | Concrete free-group words and stack-based free reduction normaliser (`FGWord`) |
| `F2xZ/Defs.lean` | Six-letter alphabet `Sym`, `proj`, `WP`, 3-state counting automaton, `Psi`, `Short` |
| `F2xZ/Brooks.lean` | Brooks counting quasimorphism defect bound (`psi_reduce_append`, `psi_reduce_inv`, `psi_short`) |
| `F2xZ/Context.lean` | Derivation contexts and intermediate-size derivation node (`exists_mid`) |
| `F2xZ/Telescope.lean` | Telescoping `Psi`-sum over context holes (`telescope`) |
| `F2xZ/Tree.lean` | Labelled trees, unique edge codes, tree words, and prefix leaf counting (`prefix_count`) |
| `F2xZ/Arith.lean` | Pure integer separation of short sums of powers of 2 and 3 (`core`, `arith_final`) |
| `F2xZ/Witness.lean` | Balanced $2^d \cdot 3^e$ binary-over-ternary / ternary-over-binary witness tree (`wit`) |
| `F2xZ/Main.lean` | Proof of `wp_not_mcf` for non-erasing MCFGs and stack-reduced `WP` |
| `F2xZ/Group.lean` | Equivalence of `WP` with the presentation `GEq` and universal group evaluation (`wp_iff_geq`, `wp_iff_trivial`) |
| `F2xZ/NormalForm.lean` | Seki et al. `GMCFG` and non-erasing normal form (`exists_nonerasing`) |
| `F2xZ/Final.lean` | Final theorems `wp_not_gmcf`, `word_problem_not_mcf`, `word_problem_not_mcf'` |
| `F2xZ/Sanity.lean` | Decidable sanity checks for `WP` and witness membership |

## Paper

The accompanying paper is in [`paper/main.tex`](paper/main.tex) (compiled PDF: [`paper/main.pdf`](paper/main.pdf)). It also establishes two immediate consequences: no finitely generated group containing $F_2 \times \mathbb{Z}$ has a multiple context-free word problem, and a right-angled Artin group $A(\Gamma)$ has a multiple context-free word problem if and only if $\Gamma$ is a disjoint union of complete graphs (Conjecture 14 of Gilman, Kropholler and Schleimer, 2018).

## License

MIT License (see [`LICENSE`](LICENSE)).
