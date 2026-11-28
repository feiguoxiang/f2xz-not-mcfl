/-
  Contexts of nonterminals in derivations of a multiple context-free grammar, and the
  existence of a derivation node of intermediate size.
-/
import F2xZ.Defs

namespace F2xZ

/-- An atom of a context: a literal letter or a hole for component `j` of a tuple. -/
inductive CAtom where
  | lit (s : Sym)
  | hole (j : Nat)
  deriving DecidableEq, Repr

/-- Fill the holes of a context with the components of a tuple. -/
def fill (tup : List (List Sym)) : List CAtom → List Sym
  | [] => []
  | .lit s :: c => s :: fill tup c
  | .hole j :: c => tup.getD j [] ++ fill tup c

/-- The hole indices of a context, in order. -/
def holes : List CAtom → List Nat
  | [] => []
  | .lit _ :: c => holes c
  | .hole j :: c => j :: holes c

/-- Number of occurrences of the letter `x` in a tuple. -/
def cnt (x : Sym) (tup : List (List Sym)) : Nat := (tup.map (List.count x)).sum

/-- Number of literal terminals in the yield of a rule. -/
def tmCount {N : Type} (r : MCFGRule N Sym) : Nat :=
  (r.yield.flatten.filter (fun x => match x with | .tm _ => true | .var _ _ => false)).length

/-- An upper bound for the number of nonterminals in the body of a rule. -/
def maxRhs {N : Type} (G : MCFG N Sym) : Nat := (G.rules.map (fun r => r.rhs.length)).foldl max 0

/-- An upper bound for the number of literal terminals in a rule. -/
def maxTm {N : Type} (G : MCFG N Sym) : Nat := (G.rules.map tmCount).foldl max 0

/-! ### General list lemmas -/

theorem range_map_getD {α β : Type} (f : α → β) (d : α) (l : List α) :
    (List.range l.length).map (fun j => f (l.getD j d)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [h1]

theorem range_flatMap_getD {α β : Type} (f : α → List β) (d : α) (l : List α) :
    (List.range l.length).flatMap (fun j => f (l.getD j d)) = l.flatMap f := by
  rw [List.flatMap_def, range_map_getD, ← List.flatMap_def]

theorem count_fill_aux (x : Sym) (tup : List (List Sym)) (ctx : List CAtom) :
    (fill tup ctx).count x =
      ctx.count (CAtom.lit x) + ((holes ctx).map (fun j => (tup.getD j []).count x)).sum := by
  induction ctx with
  | nil => simp [fill, holes]
  | cons a c ih =>
    cases a with
    | lit s =>
      by_cases hs : s = x
      · subst hs; simp [fill, holes, ih]; omega
      · simp [fill, holes, ih, hs]
    | hole j =>
      simp [fill, holes, ih]; omega

/-- Letters of a filled context: its literals plus the letters of the tuple. -/
theorem count_fill (x : Sym) (tup : List (List Sym)) (ctx : List CAtom)
    (h : (holes ctx).Perm (List.range tup.length)) :
    (fill tup ctx).count x = ctx.count (CAtom.lit x) + cnt x tup := by
  rw [count_fill_aux, ((h.map (fun j => (tup.getD j []).count x)).sum_nat), range_map_getD]
  rfl

/-! ### Bounds for `maxRhs` and `maxTm` -/

theorem foldl_max_le (l : List Nat) :
    ∀ b : Nat, b ≤ l.foldl max b ∧ ∀ a, a ∈ l → a ≤ l.foldl max b := by
  induction l with
  | nil => intro b; simp
  | cons c l ih =>
    intro b
    have h := ih (max b c)
    refine ⟨by simp only [List.foldl_cons]; omega, ?_⟩
    intro a ha
    simp only [List.mem_cons] at ha
    simp only [List.foldl_cons]
    rcases ha with rfl | ha
    · omega
    · exact h.2 a ha

theorem rhs_le_maxRhs {N : Type} (G : MCFG N Sym) {r : MCFGRule N Sym} (hr : r ∈ G.rules) :
    r.rhs.length ≤ maxRhs G :=
  (foldl_max_le _ 0).2 _ (List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem tmCount_le_maxTm {N : Type} (G : MCFG N Sym) {r : MCFGRule N Sym} (hr : r ∈ G.rules) :
    tmCount r ≤ maxTm G :=
  (foldl_max_le _ 0).2 _ (List.mem_map.mpr ⟨r, hr, rfl⟩)

/-! ### Sums -/

theorem exists_big {α : Type} (f : α → Nat) (l : List α) (h : 0 < (l.map f).sum) :
    ∃ (i : Nat) (a : α), l[i]? = some a ∧ (l.map f).sum ≤ l.length * f a := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases h0 : (l.map f).sum = 0
    · refine ⟨0, a, by simp, ?_⟩
      simp only [List.map_cons, List.sum_cons, List.length_cons, h0, Nat.add_mul]
      omega
    · obtain ⟨i, a', hi, hs⟩ := ih (by omega)
      by_cases hle : f a ≤ f a'
      · refine ⟨i + 1, a', by simpa using hi, ?_⟩
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
        omega
      · refine ⟨0, a, by simp, ?_⟩
        have : l.length * f a' ≤ l.length * f a := Nat.mul_le_mul_left _ (by omega)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
        omega

theorem sum_map_flatMap {α β : Type} (f : β → Nat) (g : α → List β) (l : List α) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- A sum over a duplicate-free list is bounded by the sum over any list that contains
    its non-zero terms. -/
theorem sum_nodup_le {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ (V U : List α), V.Nodup → (∀ p, p ∈ V → f p ≠ 0 → p ∈ U) →
      (V.map f).sum ≤ (U.map f).sum
  | [], _, _, _ => by simp
  | p :: V, U, hV, hU => by
    rw [List.nodup_cons] at hV
    by_cases h0 : f p = 0
    · have := sum_nodup_le f V U hV.2 (fun q hq hq0 => hU q (List.mem_cons_of_mem _ hq) hq0)
      simp only [List.map_cons, List.sum_cons]
      omega
    · have hp : p ∈ U := hU p List.mem_cons_self h0
      have hperm := List.perm_cons_erase hp
      have hs := (hperm.map f).sum_nat
      have := sum_nodup_le f V (U.erase p) hV.2 (fun q hq hq0 => by
        have hne : q ≠ p := fun e => hV.1 (e ▸ hq)
        exact (List.mem_erase_of_ne hne).mpr (hU q (List.mem_cons_of_mem _ hq) hq0))
      simp only [List.map_cons, List.sum_cons] at hs ⊢
      omega

/-! ### Evaluation of rules and letter counts -/

/-- Component `j` of argument `i`, empty if out of range. -/
def piece (args : List (List (List Sym))) (i j : Nat) : List Sym := (args.getD i []).getD j []

theorem evalComp_var (args : List (List (List Sym))) (i j : Nat) (rest : List (MCFGAtom Sym)) :
    MCFG.evalComp args (MCFGAtom.var i j :: rest) = piece args i j ++ MCFG.evalComp args rest := by
  simp only [MCFG.evalComp, piece, List.getD_eq_getElem?_getD]
  cases h : args[i]? with
  | none => simp
  | some tup =>
    cases h' : tup[j]? <;> simp [h']

def isTm : MCFGAtom Sym → Bool
  | .tm _ => true
  | .var _ _ => false

def varOf : MCFGAtom Sym → Option (Nat × Nat)
  | .tm _ => none
  | .var i j => some (i, j)

theorem tmCount_eq {N : Type} (r : MCFGRule N Sym) :
    tmCount r = (r.yield.flatten.filter isTm).length := by
  unfold tmCount
  congr 2

theorem varOccurrences_eq {N : Type} (r : MCFGRule N Sym) :
    r.varOccurrences = r.yield.flatMap (fun comp => comp.filterMap varOf) := by
  unfold MCFGRule.varOccurrences
  congr 1
  funext comp
  congr 1
  funext a
  cases a <;> rfl

theorem count_evalComp_le (x : Sym) (args : List (List (List Sym))) (comp : List (MCFGAtom Sym)) :
    (MCFG.evalComp args comp).count x ≤
      (comp.filter isTm).length +
        ((comp.filterMap varOf).map (fun p => (piece args p.1 p.2).count x)).sum := by
  induction comp with
  | nil => simp [MCFG.evalComp]
  | cons a c ih =>
    cases a with
    | tm s =>
      simp only [MCFG.evalComp, List.count_cons, isTm, List.filter_cons, varOf,
        List.filterMap_cons, List.length_cons, ite_true]
      split <;> omega
    | var i j =>
      rw [evalComp_var]
      simp only [List.count_append, isTm, List.filter_cons, varOf, List.filterMap_cons,
        List.map_cons, List.sum_cons]
      simp only [Bool.false_eq_true, ite_false]
      omega

theorem cnt_evalYield_le (x : Sym) (args : List (List (List Sym)))
    (yield : List (List (MCFGAtom Sym))) :
    cnt x (MCFG.evalYield args yield) ≤
      (yield.flatten.filter isTm).length +
        (((yield.flatMap (fun comp => comp.filterMap varOf))).map
          (fun p => (piece args p.1 p.2).count x)).sum := by
  induction yield with
  | nil => simp [cnt, MCFG.evalYield]
  | cons c y ih =>
    have hc := count_evalComp_le x args c
    simp only [cnt, MCFG.evalYield, List.map_cons, List.sum_cons, List.flatten_cons,
      List.filter_append, List.length_append, List.flatMap_cons, List.map_append,
      List.sum_append_nat] at ih ⊢
    omega

/-- All coordinates `(i, j)` of the components of a list of tuples. -/
def allPairs (args : List (List (List Sym))) : List (Nat × Nat) :=
  (List.range args.length).flatMap
    (fun i => (List.range (args.getD i []).length).map (fun j => (i, j)))

theorem sum_allPairs (x : Sym) (args : List (List (List Sym))) :
    ((allPairs args).map (fun p => (piece args p.1 p.2).count x)).sum =
      (args.map (cnt x)).sum := by
  unfold allPairs
  rw [sum_map_flatMap]
  have : (fun i => (((List.range (args.getD i []).length).map (fun j => (i, j))).map
      (fun p : Nat × Nat => (piece args p.1 p.2).count x)).sum) =
      (fun i => cnt x (args.getD i [])) := by
    funext i
    rw [List.map_map]
    exact congrArg List.sum (range_map_getD (List.count x) [] (args.getD i []))
  rw [this]
  exact congrArg List.sum (range_map_getD (cnt x) [] args)

theorem mem_allPairs_of_ne (x : Sym) (args : List (List (List Sym))) (p : Nat × Nat)
    (h : (piece args p.1 p.2).count x ≠ 0) : p ∈ allPairs args := by
  obtain ⟨i, j⟩ := p
  simp only [allPairs, List.mem_flatMap, List.mem_range, List.mem_map]
  have hi : i < args.length := by
    apply Classical.byContradiction
    intro hn
    apply h
    simp [piece, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hn)]
  have hj : j < (args.getD i []).length := by
    apply Classical.byContradiction
    intro hn
    apply h
    simp only [piece]
    generalize args.getD i [] = t at hn
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hn)]
  exact ⟨i, hi, j, hj, rfl⟩

/-- Linearity bounds the letters of the left-hand side by the literals of the rule plus the
    letters of the arguments. -/
theorem cnt_rule_le {N : Type} (x : Sym) (r : MCFGRule N Sym) (hlin : r.isLinear)
    (args : List (List (List Sym))) :
    cnt x (MCFG.evalYield args r.yield) ≤ tmCount r + (args.map (cnt x)).sum := by
  have h1 := cnt_evalYield_le x args r.yield
  rw [← tmCount_eq, ← varOccurrences_eq] at h1
  have h2 := sum_nodup_le (fun p : Nat × Nat => (piece args p.1 p.2).count x)
    r.varOccurrences (allPairs args) hlin (fun p _ hp => mem_allPairs_of_ne x args p hp)
  rw [sum_allPairs] at h2
  omega

/-! ### The context of a child of a rule -/

theorem fill_append (t : List (List Sym)) (c1 c2 : List CAtom) :
    fill t (c1 ++ c2) = fill t c1 ++ fill t c2 := by
  induction c1 with
  | nil => simp [fill]
  | cons a c ih => cases a <;> simp [fill, ih]

theorem fill_map_lit (t : List (List Sym)) (l : List Sym) : fill t (l.map CAtom.lit) = l := by
  induction l with
  | nil => simp [fill]
  | cons s l ih => simp [fill, ih]

theorem holes_append (c1 c2 : List CAtom) : holes (c1 ++ c2) = holes c1 ++ holes c2 := by
  induction c1 with
  | nil => simp [holes]
  | cons a c ih => cases a <;> simp [holes, ih]

theorem holes_map_lit (l : List Sym) : holes (l.map CAtom.lit) = [] := by
  induction l with
  | nil => simp [holes]
  | cons s l ih => simp [holes, ih]

/-- A component of a rule as a context for argument `i`: its variables become holes, the
    variables of the other arguments are replaced by their values. -/
def conv (args : List (List (List Sym))) (i : Nat) : List (MCFGAtom Sym) → List CAtom
  | [] => []
  | .tm s :: c => .lit s :: conv args i c
  | .var i' j :: c =>
    (if i' = i then [CAtom.hole j] else (piece args i' j).map CAtom.lit) ++ conv args i c

/-- Substitute the components of a rule for the holes of a context. -/
def subst (args : List (List (List Sym))) (i : Nat) (yield : List (List (MCFGAtom Sym))) :
    List CAtom → List CAtom
  | [] => []
  | .lit s :: c => .lit s :: subst args i yield c
  | .hole j :: c => conv args i (yield.getD j []) ++ subst args i yield c

theorem piece_set_self (args : List (List (List Sym))) (i j : Nat) (t : List (List Sym))
    (hi : i < args.length) : piece (args.set i t) i j = t.getD j [] := by
  simp [piece, List.getD_eq_getElem?_getD, hi]

theorem piece_set_ne (args : List (List (List Sym))) (i i' j : Nat) (t : List (List Sym))
    (h : i' ≠ i) : piece (args.set i t) i' j = piece args i' j := by
  simp [piece, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem fill_conv (args : List (List (List Sym))) (i : Nat) (t : List (List Sym))
    (hi : i < args.length) (comp : List (MCFGAtom Sym)) :
    fill t (conv args i comp) = MCFG.evalComp (args.set i t) comp := by
  induction comp with
  | nil => simp [conv, fill, MCFG.evalComp]
  | cons a c ih =>
    cases a with
    | tm s => simp [conv, fill, MCFG.evalComp, ih]
    | var i' j =>
      rw [evalComp_var, conv, fill_append, ih]
      by_cases h : i' = i
      · subst h
        simp [fill, piece_set_self _ _ _ _ hi]
      · simp [h, fill_map_lit, piece_set_ne _ _ _ _ _ h]

theorem evalYield_getD (args : List (List (List Sym))) (yield : List (List (MCFGAtom Sym)))
    (j : Nat) :
    (MCFG.evalYield args yield).getD j [] = MCFG.evalComp args (yield.getD j []) := by
  simp only [MCFG.evalYield, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases yield[j]? <;> simp [MCFG.evalComp]

theorem fill_subst (args : List (List (List Sym))) (i : Nat) (t : List (List Sym))
    (hi : i < args.length) (yield : List (List (MCFGAtom Sym))) (ctx : List CAtom) :
    fill t (subst args i yield ctx) = fill (MCFG.evalYield (args.set i t) yield) ctx := by
  induction ctx with
  | nil => simp [subst, fill]
  | cons a c ih =>
    cases a with
    | lit s => simp [subst, fill, ih]
    | hole j => simp only [subst, fill, fill_append, ih, fill_conv _ _ _ hi, evalYield_getD]

/-- The second coordinate of a pair whose first coordinate is `i`. -/
def pick (i : Nat) (p : Nat × Nat) : Option Nat := if p.1 = i then some p.2 else none

theorem holes_conv (args : List (List (List Sym))) (i : Nat) (comp : List (MCFGAtom Sym)) :
    holes (conv args i comp) = (comp.filterMap varOf).filterMap (pick i) := by
  induction comp with
  | nil => simp [conv, holes]
  | cons a c ih =>
    cases a with
    | tm s => simp [conv, holes, varOf, List.filterMap_cons, ih]
    | var i' j =>
      by_cases h : i' = i
      · simp [conv, holes, varOf, pick, ih, h]
      · simp [conv, holes_append, holes_map_lit, varOf, pick, ih, h]

theorem holes_subst (args : List (List (List Sym))) (i : Nat)
    (yield : List (List (MCFGAtom Sym))) (ctx : List CAtom) :
    holes (subst args i yield ctx) =
      (holes ctx).flatMap (fun j => ((yield.getD j []).filterMap varOf).filterMap (pick i)) := by
  induction ctx with
  | nil => simp [subst, holes]
  | cons a c ih =>
    cases a with
    | lit s => simp [subst, holes, ih]
    | hole j => simp [subst, holes, holes_append, holes_conv, ih]

theorem filterMap_flatMap' {α β γ : Type} (f : β → Option γ) (g : α → List β) (l : List α) :
    (l.flatMap g).filterMap f = l.flatMap (fun a => (g a).filterMap f) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.filterMap_append, ih]

theorem mem_pick (i j : Nat) (V : List (Nat × Nat)) :
    j ∈ V.filterMap (pick i) ↔ (i, j) ∈ V := by
  simp only [List.mem_filterMap, pick]
  constructor
  · rintro ⟨⟨a, b⟩, hm, h⟩
    by_cases e : a = i
    · simp [e] at h
      subst e; subst h
      exact hm
    · simp [e] at h
  · intro h
    exact ⟨(i, j), h, by simp⟩

theorem nodup_pick (i : Nat) :
    ∀ V : List (Nat × Nat), V.Nodup → (V.filterMap (pick i)).Nodup
  | [], _ => by simp
  | (a, b) :: V, h => by
    rw [List.nodup_cons] at h
    have ih := nodup_pick i V h.2
    by_cases e : a = i
    · subst e
      have : pick a (a, b) = some b := by simp [pick]
      rw [List.filterMap_cons, this, List.nodup_cons]
      exact ⟨fun hm => h.1 ((mem_pick a b V).mp hm), ih⟩
    · have : pick i (a, b) = none := by simp [pick, e]
      rw [List.filterMap_cons, this]
      exact ih

/-- The holes of the context of the child `i` of a well-formed rule are exactly the
    components of that child. -/
theorem holes_subst_perm {N : Type} (G : MCFG N Sym) (r : MCFGRule N Sym)
    (hwf : r.WellFormed G.dim) (args : List (List (List Sym))) (i : Nat) (B : N)
    (hB : r.rhs[i]? = some B) (ctx : List CAtom)
    (hctx : (holes ctx).Perm (List.range (G.dim r.lhs))) :
    (holes (subst args i r.yield ctx)).Perm (List.range (G.dim B)) := by
  obtain ⟨hlen, hlin, hne⟩ := hwf
  rw [holes_subst]
  refine (hctx.flatMap_right _).trans ?_
  rw [← hlen, range_flatMap_getD (fun c => (c.filterMap varOf).filterMap (pick i)) [] r.yield,
    ← filterMap_flatMap', ← varOccurrences_eq]
  rw [List.perm_ext_iff_of_nodup (nodup_pick i _ hlin) List.nodup_range]
  intro j
  rw [mem_pick, hne i j, List.mem_range]
  constructor
  · rintro ⟨B', hB', hj⟩
    rw [hB] at hB'
    cases hB'
    exact hj
  · intro hj
    exact ⟨B, hB, hj⟩

/-! ### Replacing one argument of a rule -/

theorem yieldList_set {N : Type} {G : MCFG N Sym} {Bs : List N}
    {args : List (List (List Sym))} :
    G.YieldList Bs args → ∀ (i : Nat) (B : N) (t : List (List Sym)),
      Bs[i]? = some B → G.Yield B t → G.YieldList Bs (args.set i t)
  | MCFG.YieldList.nil, _, _, _, h, _ => by simp at h
  | MCFG.YieldList.cons hy hrest, 0, B, t, h, ht => by
    simp at h; subst h
    exact MCFG.YieldList.cons ht hrest
  | MCFG.YieldList.cons hy hrest, i + 1, B, t, h, ht =>
    MCFG.YieldList.cons hy (yieldList_set hrest i B t (by simpa using h) ht)

theorem set_self_of_getElem? {α : Type} (l : List α) (i : Nat) (a : α) (h : l[i]? = some a) :
    l.set i a = l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self hi

/-! ### Induction on derivations -/

mutual
  theorem yield_induct {N : Type} {G : MCFG N Sym} (P : N → List (List Sym) → Prop)
      (step : ∀ (r : MCFGRule N Sym) (args : List (List (List Sym))), r ∈ G.rules →
        G.YieldList r.rhs args →
        (∀ (i : Nat) (B : N) (t : List (List Sym)),
          r.rhs[i]? = some B → args[i]? = some t → P B t) →
        P r.lhs (MCFG.evalYield args r.yield))
      {A : N} {tup : List (List Sym)} : G.Yield A tup → P A tup
    | MCFG.Yield.rule (r := r) (args := args) hr hargs =>
      step r args hr hargs (yieldList_induct P step hargs)

  theorem yieldList_induct {N : Type} {G : MCFG N Sym} (P : N → List (List Sym) → Prop)
      (step : ∀ (r : MCFGRule N Sym) (args : List (List (List Sym))), r ∈ G.rules →
        G.YieldList r.rhs args →
        (∀ (i : Nat) (B : N) (t : List (List Sym)),
          r.rhs[i]? = some B → args[i]? = some t → P B t) →
        P r.lhs (MCFG.evalYield args r.yield))
      {Bs : List N} {args : List (List (List Sym))} : G.YieldList Bs args →
        ∀ (i : Nat) (B : N) (t : List (List Sym)), Bs[i]? = some B → args[i]? = some t → P B t
    | MCFG.YieldList.nil, _, _, _, h, _ => by simp at h
    | MCFG.YieldList.cons hy hrest, 0, B, t, h, ht => by
      simp at h ht; subst h; subst ht
      exact yield_induct P step hy
    | MCFG.YieldList.cons hy hrest, i + 1, B, t, h, ht =>
      yieldList_induct P step hrest i B t (by simpa using h) (by simpa using ht)
end

/-! ### The descent -/

/-- A context is valid for a nonterminal if its holes are the components of the nonterminal
    and every derivable tuple can be put into it. -/
def Valid {N : Type} (G : MCFG N Sym) (A : N) (ctx : List CAtom) : Prop :=
  (holes ctx).Perm (List.range (G.dim A)) ∧ ∀ tup', G.Yield A tup' → G.Lang (fill tup' ctx)

theorem descent {N : Type} (G : MCFG N Sym) (x : Sym) (w : List Sym)
    (h6 : 6 * maxTm G ≤ w.count x) (h1 : 1 ≤ w.count x)
    {A : N} {tup : List (List Sym)} (hy : G.Yield A tup) :
    ∀ ctx : List CAtom, Valid G A ctx → fill tup ctx = w →
      w.count x ≤ 2 * (maxRhs G + 1) * cnt x tup →
      ∃ (B : N) (tupB : List (List Sym)) (ctxB : List CAtom),
        G.Yield B tupB ∧ Valid G B ctxB ∧ fill tupB ctxB = w ∧
        w.count x ≤ 2 * (maxRhs G + 1) * cnt x tupB ∧
        3 * cnt x tupB ≤ 2 * w.count x := by
  refine yield_induct (G := G) (fun A tup => ∀ ctx : List CAtom, Valid G A ctx → fill tup ctx = w →
      w.count x ≤ 2 * (maxRhs G + 1) * cnt x tup →
      ∃ (B : N) (tupB : List (List Sym)) (ctxB : List CAtom),
        G.Yield B tupB ∧ Valid G B ctxB ∧ fill tupB ctxB = w ∧
        w.count x ≤ 2 * (maxRhs G + 1) * cnt x tupB ∧
        3 * cnt x tupB ≤ 2 * w.count x) ?_ hy
  intro r args hr hargs ih ctx hval hfill hub
  by_cases hdone : 3 * cnt x (MCFG.evalYield args r.yield) ≤ 2 * w.count x
  · exact ⟨r.lhs, _, ctx, MCFG.Yield.rule hr hargs, hval, hfill, hub, hdone⟩
  · have hwf := G.rules_wf r hr
    have hc := cnt_rule_le x r hwf.2.1 args
    have hm := tmCount_le_maxTm G hr
    have hk := rhs_le_maxRhs G hr
    have hlen := MCFG.YieldList.length_eq hargs
    obtain ⟨i, t0, hi, hS⟩ := exists_big (cnt x) args (by omega)
    have hilt : i < args.length := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨B, hB⟩ : ∃ B, r.rhs[i]? = some B :=
      ⟨r.rhs[i]'(hlen ▸ hilt), List.getElem?_eq_getElem _⟩
    obtain ⟨t1, ht1, hyB⟩ := MCFG.YieldList.getElem?_some hargs i B hB
    rw [hi] at ht1
    cases ht1
    have hmul : args.length * cnt x t0 ≤ maxRhs G * cnt x t0 :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp : 2 * (maxRhs G + 1) * cnt x t0 = 2 * (maxRhs G * cnt x t0) + 2 * cnt x t0 := by
      rw [Nat.mul_assoc, Nat.add_mul]; omega
    apply ih i B t0 hB hi (subst args i r.yield ctx)
    · refine ⟨holes_subst_perm G r hwf args i B hB ctx hval.1, ?_⟩
      intro t ht
      rw [fill_subst _ _ _ hilt]
      exact hval.2 _ (MCFG.Yield.rule hr (yieldList_set hargs i B t hB ht))
    · rw [fill_subst _ _ _ hilt, set_self_of_getElem? _ _ _ hi]
      exact hfill
    · omega

/-- In every derivation of a word with many occurrences of `x` there is a derivable tuple,
    together with a context in which it occurs, that contains an intermediate number of
    occurrences of `x`; every tuple of the same nonterminal can be put into that context. -/
theorem exists_mid {N : Type} (G : MCFG N Sym) (x : Sym) (w : List Sym) (hw : G.Lang w)
    (h6 : 6 * maxTm G ≤ w.count x) (h1 : 1 ≤ w.count x) :
    ∃ (A : N) (tup : List (List Sym)) (ctx : List CAtom),
      G.Yield A tup ∧
      (holes ctx).Perm (List.range (G.dim A)) ∧
      fill tup ctx = w ∧
      (∀ tup', G.Yield A tup' → G.Lang (fill tup' ctx)) ∧
      w.count x ≤ 2 * (maxRhs G + 1) * cnt x tup ∧
      3 * cnt x tup ≤ 2 * w.count x := by
  have hroot : Valid G G.start [CAtom.hole 0] := by
    refine ⟨by simp [holes, G.dim_start, List.range_succ], ?_⟩
    intro tup' h'
    have hl := h'.length_eq
    rw [G.dim_start] at hl
    match tup', hl, h' with
    | [u], _, h' => simpa [fill, MCFG.Lang] using h'
  have hub : w.count x ≤ 2 * (maxRhs G + 1) * cnt x [w] := by
    have : cnt x [w] = w.count x := by simp [cnt]
    rw [this, Nat.mul_assoc, Nat.add_mul]
    omega
  obtain ⟨B, tupB, ctxB, hyB, hvalB, hfillB, h1B, h2B⟩ :=
    descent G x w h6 h1 hw [CAtom.hole 0] hroot (by simp [fill]) hub
  exact ⟨B, tupB, ctxB, hyB, hvalB.1, hfillB, hvalB.2, h1B, h2B⟩

end F2xZ
