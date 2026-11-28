/-
  The word problem of F₂ × ℤ is not a multiple context-free language.
-/
import F2xZ.Telescope
import F2xZ.Witness

namespace F2xZ


theorem main_foldl_max_aux (l : List Nat) : ∀ a : Nat,
    a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l with
  | nil => intro a; exact ⟨Nat.le_refl _, fun x hx => by cases hx⟩
  | cons y l ih =>
    intro a
    have h := ih (max a y)
    refine ⟨Nat.le_trans (Nat.le_max_left a y) h.1, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with hx | hx
    · subst hx
      exact Nat.le_trans (Nat.le_max_right a x) h.1
    · exact h.2 x hx

theorem le_foldl_max (l : List Nat) (x : Nat) (hx : x ∈ l) : x ≤ l.foldl max 0 :=
  (main_foldl_max_aux l 0).2 x hx

theorem main_sum_map_neg (f : Nat → Int) (l : List Nat) :
    (l.map (fun n => - f n)).sum = - (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- The count of `x` over the cuts of a tree word is the sum of the `Psi`-increments plus
    two values for every cut. -/
theorem main_cuts_delta (T : Tree) (hT : T.Good) (x : Sym) (hx : x = Sym.t ∨ x = Sym.T) :
    ∀ cuts : List (List Sym × List Sym), (∀ pu ∈ cuts, (pu.1 ++ pu.2) <+: T.word) →
    ∃ l : List Int, l.length ≤ 2 * cuts.length ∧
      (∀ y ∈ l, T.IsVal x y ∨ T.IsVal x (-y)) ∧
      (((cuts.map (fun pu => pu.2.count x)).sum : Nat) : Int)
        = (cuts.map (fun pu =>
            Psi (FGWord.reduce (proj (pu.1 ++ pu.2))) (T.omega x)
              - Psi (FGWord.reduce (proj pu.1)) (T.omega x))).sum + l.sum := by
  intro cuts
  induction cuts with
  | nil => intro _; exact ⟨[], Nat.le_refl _, (fun y hy => nomatch hy), rfl⟩
  | cons pu cuts ih =>
    intro h
    obtain ⟨l, hlen, hval, hsum⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hpu := h pu List.mem_cons_self
    have hp : pu.1 <+: T.word := List.IsPrefix.trans (List.prefix_append _ _) hpu
    obtain ⟨δ1, hδ1, hc1⟩ := Tree.prefix_count T hT x hx pu.1 hp
    obtain ⟨δ2, hδ2, hc2⟩ := Tree.prefix_count T hT x hx (pu.1 ++ pu.2) hpu
    refine ⟨δ2 :: (-δ1) :: l, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.1 hy with hy | hy
      · subst hy; exact Or.inl hδ2
      · rcases List.mem_cons.1 hy with hy | hy
        · subst hy; exact Or.inr (by rw [Int.neg_neg]; exact hδ1)
        · exact hval y hy
    · rw [List.count_append, Int.natCast_add] at hc2
      simp only [List.map_cons, List.sum_cons, Int.natCast_add]
      omega

/-- The number of `x` in a derivable tuple placed in a tree word is a short signed sum
    of subtree sizes. -/
theorem cnt_sumOf (T : Tree) (hT : T.Good) (x : Sym) (hx : x = Sym.t ∨ x = Sym.T)
    (ctx : List CAtom) (tup tup' : List (List Sym)) (m : Nat)
    (hperm : (holes ctx).Perm (List.range m)) (hl : tup.length = m) (hl' : tup'.length = m)
    (hfill : fill tup ctx = T.word)
    (h2 : FGWord.stk (proj (fill tup' ctx)) = []) :
    SumOf (20 * m + 2 * (tup'.map List.length).sum) (T.IsVal x) (cnt x tup : Int) := by
  have h1 : FGWord.stk (proj (fill tup ctx)) = [] := by
    rw [hfill]; exact Tree.word_trivial T hT.2.2
  obtain ⟨cuts, hcl, hpre, hcnt, ps, ns, hK, hev⟩ := telescope ctx m tup tup' hperm hl hl' h1 h2
  obtain ⟨l, hlen, hval, hsum⟩ := main_cuts_delta T hT x hx cuts (fun pu h => by
    rw [← hfill]; exact hpre pu h)
  have hev' : (cuts.map (fun pu =>
      Psi (FGWord.reduce (proj (pu.1 ++ pu.2))) (T.omega x)
        - Psi (FGWord.reduce (proj pu.1)) (T.omega x))).sum
      = ev ps (T.omega x) - ev ns (T.omega x) := hev (T.omega x)
  rw [hcnt x, hev'] at hsum
  refine ⟨ps.map (T.omega x) ++ (ns.map (fun n => - T.omega x n) ++ l), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]
    omega
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨n, _, rfl⟩ := List.mem_map.1 hy
      exact Or.inl (Tree.omega_isVal x T n)
    · rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨n, _, rfl⟩ := List.mem_map.1 hy
        exact Or.inr (by rw [Int.neg_neg]; exact Tree.omega_isVal x T n)
      · exact hval y hy
  · rw [List.sum_append, List.sum_append, main_sum_map_neg, hsum]
    show _ = ev ps (T.omega x) - ev ns (T.omega x) + l.sum
    simp only [ev]
    omega

theorem SumOf.mono {K K' : Nat} {P Q : Int → Prop} {x : Int} (h : SumOf K P x) (hk : K ≤ K')
    (hpq : ∀ y, P y → Q y) : SumOf K' Q x := by
  obtain ⟨l, hl, hP, hs⟩ := h
  refine ⟨l, Nat.le_trans hl hk, ?_, hs⟩
  intro y hy
  rcases hP y hy with h | h
  · exact Or.inl (hpq _ h)
  · exact Or.inr (hpq _ h)

theorem cnt_le_length (x : Sym) (tup : List (List Sym)) :
    cnt x tup ≤ (tup.map List.length).sum := by
  unfold cnt
  induction tup with
  | nil => exact Nat.le_refl _
  | cons u tup ih =>
    have := List.count_le_length (a := x) (l := u)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **Main theorem.** No multiple context-free grammar generates the word problem of
    `F₂ × ℤ`. -/
theorem wp_not_mcf : ¬ ∃ (N : Type) (G : MCFG N Sym), ∀ w, G.Lang w ↔ WP w := by
  rintro ⟨N, G, hG⟩
  classical
  -- a fixed derivable tuple for every nonterminal that has one
  let hat : N → List (List Sym) :=
    fun A => if h : ∃ tup, G.Yield A tup then Classical.choose h else []
  have hat_spec : ∀ A tup, G.Yield A tup → G.Yield A (hat A) := by
    intro A tup h
    have hex : ∃ tup, G.Yield A tup := ⟨tup, h⟩
    show G.Yield A (if h : ∃ tup, G.Yield A tup then Classical.choose h else [])
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact Classical.choose_spec hex
  let C0 : Nat := (G.rules.map (fun r => ((hat r.lhs).map List.length).sum)).foldl max 0
  have hC0 : ∀ A tup, G.Yield A tup → ((hat A).map List.length).sum ≤ C0 := by
    intro A tup h
    cases h with
    | rule hr _ =>
      exact le_foldl_max _ _ (List.mem_map.2 ⟨_, hr, rfl⟩)
  let k : Nat := (G.rules.map (fun r => r.yield.length)).foldl max 0
  have hk : ∀ A tup, G.Yield A tup → G.dim A ≤ k := by
    intro A tup h
    cases h with
    | rule hr _ =>
      rw [← (G.rules_wf _ hr).1]
      exact le_foldl_max _ _ (List.mem_map.2 ⟨_, hr, rfl⟩)
  let K : Nat := 20 * k + 2 * C0
  obtain ⟨D0, hD0⟩ := arith_final K (2 * (maxRhs G + 1)) C0
  let d : Nat := D0 + 6 * maxTm G + 1
  let e : Nat := D0
  let T : Tree := wit d e
  have hTg : T.Good := wit_good d e
  have hct : T.word.count Sym.t = 2 ^ d * 3 ^ e := wit_count_t d e
  have hcT : T.word.count Sym.T = 2 ^ d * 3 ^ e := wit_count_T d e
  have hWP : WP T.word := ⟨Tree.word_trivial T hTg.2.2, by rw [hct, hcT]⟩
  have hL : G.Lang T.word := (hG _).2 hWP
  have hbig : 6 * maxTm G + 1 ≤ 2 ^ d * 3 ^ e := by
    have h1 : d < 2 ^ d := Nat.lt_two_pow_self
    have h2 : 1 ≤ 3 ^ e := Nat.one_le_pow _ _ (by decide)
    have h3 : 2 ^ d ≤ 2 ^ d * 3 ^ e := Nat.le_mul_of_pos_right _ h2
    show 6 * maxTm G + 1 ≤ 2 ^ d * 3 ^ e
    have : 6 * maxTm G + 1 ≤ d := by show 6 * maxTm G + 1 ≤ D0 + 6 * maxTm G + 1; omega
    omega
  obtain ⟨A, tup, ctx, hY, hperm, hfill, hsub, hlo, hhi⟩ :=
    exists_mid G Sym.t T.word hL (by rw [hct]; omega) (by rw [hct]; omega)
  have hY' : G.Yield A (hat A) := hat_spec A tup hY
  have hWP' : WP (fill (hat A) ctx) := (hG _).1 (hsub _ hY')
  have hlen : tup.length = G.dim A := MCFG.Yield.length_eq hY
  have hlen' : (hat A).length = G.dim A := MCFG.Yield.length_eq hY'
  have hm : G.dim A ≤ k := hk A tup hY
  have hc0 : ((hat A).map List.length).sum ≤ C0 := hC0 A tup hY
  have hK : 20 * G.dim A + 2 * ((hat A).map List.length).sum ≤ K := by
    show 20 * G.dim A + 2 * ((hat A).map List.length).sum ≤ 20 * k + 2 * C0
    omega
  -- the two counts are short sums of subtree sizes
  have hst : SumOf K (TVal d e) (cnt Sym.t tup : Int) :=
    (cnt_sumOf T hTg Sym.t (Or.inl rfl) ctx tup (hat A) (G.dim A) hperm hlen hlen' hfill
      hWP'.1).mono hK (fun v hv => wit_val_t d e v hv)
  have hsT : SumOf K (TVal' d e) (cnt Sym.T tup : Int) :=
    (cnt_sumOf T hTg Sym.T (Or.inr rfl) ctx tup (hat A) (G.dim A) hperm hlen hlen' hfill
      hWP'.1).mono hK (fun v hv => wit_val_T d e v hv)
  -- weights
  have hp1 : (holes ctx).Perm (List.range tup.length) := by rw [hlen]; exact hperm
  have hp2 : (holes ctx).Perm (List.range (hat A).length) := by rw [hlen']; exact hperm
  have e1 := count_fill Sym.t tup ctx hp1
  have e2 := count_fill Sym.T tup ctx hp1
  have e3 := count_fill Sym.t (hat A) ctx hp2
  have e4 := count_fill Sym.T (hat A) ctx hp2
  rw [hfill] at e1 e2
  have e5 := hWP'.2
  have b1 := cnt_le_length Sym.t (hat A)
  have b2 := cnt_le_length Sym.T (hat A)
  have hd1 : (cnt Sym.t tup : Int) - (cnt Sym.T tup : Int) ≤ (C0 : Int) := by omega
  have hd2 : (cnt Sym.T tup : Int) - (cnt Sym.t tup : Int) ≤ (C0 : Int) := by omega
  -- the window
  have hpow : ((2 ^ d * 3 ^ e : Nat) : Int) = (2 : Int) ^ d * (3 : Int) ^ e := by
    simp [Int.natCast_mul, Int.natCast_pow]
  have hlo' : (2 : Int) ^ d * (3 : Int) ^ e ≤ ((2 * (maxRhs G + 1) : Nat) : Int) * (cnt Sym.t tup : Int) := by
    rw [← hpow, ← Int.natCast_mul]
    rw [hct] at hlo
    exact Int.ofNat_le.2 hlo
  have hhi' : 3 * (cnt Sym.t tup : Int) ≤ 2 * ((2 : Int) ^ d * (3 : Int) ^ e) := by
    rw [← hpow]
    rw [hct] at hhi
    omega
  exact hD0 d e (by show D0 ≤ D0 + 6 * maxTm G + 1; omega) (Nat.le_refl _) _ _ hst hsT hd1 hd2 hlo' hhi'

end F2xZ
