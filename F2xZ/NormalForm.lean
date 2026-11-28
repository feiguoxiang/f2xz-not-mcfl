/-
  Multiple context-free grammars in the sense of Seki, Matsumura, Fujii and Kasami (1991),
  and their non-erasing normal form.

  In the original definition a rule may ignore some components of the tuples derived by
  the nonterminals of its right-hand side: every variable occurs *at most* once
  (condition (f2) there).  The grammars of `F2xZ/MCFG.lean` require every
  variable to occur *exactly* once (the information-lossless condition (f3) of Lemma 2.2
  of Seki et al.).  This file proves the part of that lemma which says that the two kinds
  of grammars generate the same languages.
-/
import F2xZ.MCFG

namespace F2xZ

variable {N T : Type}

/-- Well-formedness of a rule in the sense of Seki et al.: the left-hand side has the
    right number of components, no variable occurs twice, and every variable that occurs
    refers to a component of a nonterminal of the right-hand side.  Variables need not
    occur. -/
def WellScoped (dim : N → Nat) (r : MCFGRule N T) : Prop :=
  r.yield.length = dim r.lhs ∧ r.isLinear ∧
    ∀ i j, (i, j) ∈ r.varOccurrences → ∃ B, r.rhs[i]? = some B ∧ j < dim B

/-- A multiple context-free grammar in the sense of Seki et al. (rules may erase
    components). -/
structure GMCFG (N T : Type) where
  start : N
  dim : N → Nat
  dim_pos : ∀ A, 1 ≤ dim A
  dim_start : dim start = 1
  rules : List (MCFGRule N T)
  rules_wf : ∀ r, r ∈ rules → WellScoped dim r

namespace GMCFG

mutual
  /-- Tuples derived by a nonterminal. -/
  inductive Yield (G : GMCFG N T) : N → List (List T) → Prop where
    | rule {r : MCFGRule N T} {args : List (List (List T))} :
        r ∈ G.rules →
        YieldList G r.rhs args →
        Yield G r.lhs (MCFG.evalYield args r.yield)

  /-- Lists of tuples derived by a list of nonterminals. -/
  inductive YieldList (G : GMCFG N T) : List N → List (List (List T)) → Prop where
    | nil : YieldList G [] []
    | cons {B : N} {Bs : List N} {tup : List (List T)} {tups : List (List (List T))} :
        Yield G B tup →
        YieldList G Bs tups →
        YieldList G (B :: Bs) (tup :: tups)
end

/-- The language of a grammar. -/
def Lang (G : GMCFG N T) (w : List T) : Prop :=
  Yield G G.start [w]

end GMCFG

/-- A non-erasing grammar is in particular a grammar in the sense of Seki et al. -/
def MCFG.toGMCFG (G : MCFG N T) : GMCFG N T where
  start := G.start
  dim := G.dim
  dim_pos := G.dim_pos
  dim_start := G.dim_start
  rules := G.rules
  rules_wf := fun r hr =>
    ⟨(G.rules_wf r hr).1, (G.rules_wf r hr).2.1, fun i j h => ((G.rules_wf r hr).2.2 i j).1 h⟩

/-! ## Proof of the non-erasing normal form -/

namespace NF

def select {α : Type} : List Bool → List α → List α
  | true :: m, a :: l => a :: select m l
  | false :: m, _ :: l => select m l
  | _, _ => []

def front {α : Type} (p : List α) : List (List α) → List (List α)
  | [] => [p]
  | c :: cs => (p ++ c) :: cs

def cnt : List Bool → Nat → Nat
  | b :: m, j + 1 => (if b then 1 else 0) + cnt m j
  | _, _ => 0

def bools : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bools n).flatMap fun l => [false :: l, true :: l]

theorem mem_bools : ∀ (l : List Bool), l ∈ bools l.length
  | [] => by simp [bools]
  | b :: l => by
    simp only [List.length_cons, bools, List.mem_flatMap]
    exact ⟨l, mem_bools l, by cases b <;> simp⟩

theorem select_nil_of {α : Type} : ∀ (m : List Bool) (l : List α), true ∉ m → select m l = []
  | [], _, _ => by simp [select]
  | _ :: _, [], _ => by cases ‹Bool› <;> simp [select]
  | true :: _, _ :: _, h => by simp at h
  | false :: m, _ :: l, h => by simp [select]; exact select_nil_of m l (by simpa using h)

theorem select_map {α β : Type} (f : α → β) : ∀ (m : List Bool) (l : List α),
    select m (l.map f) = (select m l).map f
  | [], _ => by simp [select]
  | b :: _, [] => by cases b <;> simp [select]
  | true :: m, _ :: l => by simp [select, select_map f m l]
  | false :: m, _ :: l => by simp [select, select_map f m l]

theorem select_sublist {α : Type} : ∀ (m : List Bool) (l : List α), (select m l).Sublist l
  | [], _ => by simp [select]
  | b :: _, [] => by cases b <;> simp [select]
  | true :: m, _ :: l => by simp [select]; exact select_sublist m l
  | false :: m, a :: l => by simp [select]; exact (select_sublist m l).cons a

theorem length_select {α : Type} : ∀ (m : List Bool) (l : List α),
    (select m l).length = cnt m l.length
  | [], _ => by simp [select, cnt]
  | b :: _, [] => by cases b <;> simp [select, cnt]
  | true :: m, _ :: l => by simp [select, cnt, length_select m l]; omega
  | false :: m, _ :: l => by simp [select, cnt, length_select m l]

theorem select_getElem? {α : Type} : ∀ (m : List Bool) (l : List α) (j : Nat),
    m[j]? = some true → (select m l)[cnt m j]? = l[j]?
  | [], _, _, h => by simp at h
  | b :: _, [], j, _ => by cases b <;> simp [select]
  | true :: m, _ :: l, 0, _ => by simp [select, cnt]
  | false :: m, _ :: l, 0, h => by simp at h
  | true :: m, _ :: l, j + 1, h => by
    simp only [select, cnt, ite_true, List.getElem?_cons_succ]
    rw [Nat.add_comm, List.getElem?_cons_succ]; exact select_getElem? m l j (by simpa using h)
  | false :: m, _ :: l, j + 1, h => by
    simp only [select, cnt, List.getElem?_cons_succ]
    simpa using select_getElem? m l j (by simpa using h)

theorem cnt_le_succ : ∀ (m : List Bool) (j : Nat), cnt m j ≤ cnt m (j + 1)
  | [], _ => by simp [cnt]
  | b :: _, 0 => by simp [cnt]
  | b :: m, j + 1 => by
    have := cnt_le_succ m j
    simp only [cnt]; omega

theorem cnt_mono (m : List Bool) {j j' : Nat} (h : j ≤ j') : cnt m j ≤ cnt m j' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (cnt_le_succ m _)

theorem cnt_lt : ∀ (m : List Bool) (j j' : Nat), m[j]? = some true → j < j' → cnt m j < cnt m j'
  | [], _, _, h, _ => by simp at h
  | b :: m, 0, 0, _, h => by omega
  | b :: m, 0, j' + 1, h, _ => by simp at h; subst h; simp [cnt]; omega
  | b :: m, j + 1, 0, _, h => by omega
  | b :: m, j + 1, j' + 1, h, hj => by
    have := cnt_lt m j j' (by simpa using h) (by omega)
    simp only [cnt]; omega

theorem cnt_inj (m : List Bool) {j j' : Nat} (h : m[j]? = some true) (h' : m[j']? = some true)
    (he : cnt m j = cnt m j') : j = j' := by
  rcases Nat.lt_trichotomy j j' with hl | hl | hl
  · have := cnt_lt m j j' h hl; omega
  · exact hl
  · have := cnt_lt m j' j h' hl; omega

theorem exists_of_lt_cnt : ∀ (m : List Bool) (n k : Nat), k < cnt m n →
    ∃ j, j < n ∧ m[j]? = some true ∧ cnt m j = k
  | [], _, _, h => by simp [cnt] at h
  | b :: m, 0, _, h => by simp [cnt] at h
  | b :: m, n + 1, k, h => by
    cases b with
    | true =>
      cases k with
      | zero => exact ⟨0, by omega, rfl, rfl⟩
      | succ k =>
        simp only [cnt, ite_true] at h
        obtain ⟨j, hj, hm, hc⟩ := exists_of_lt_cnt m n k (by omega)
        exact ⟨j + 1, by omega, by simpa using hm, by simp [cnt, hc]; omega⟩
    | false =>
      simp only [cnt] at h
      obtain ⟨j, hj, hm, hc⟩ := exists_of_lt_cnt m n k (by simpa using h)
      exact ⟨j + 1, by omega, by simpa using hm, by simp [cnt, hc]⟩

theorem cnt_eq_zero_of (m : List Bool) (n : Nat) (h : true ∉ m) : cnt m n = 0 := by
  induction m generalizing n with
  | nil => simp [cnt]
  | cons b m ih =>
    cases n with
    | zero => simp [cnt]
    | succ n =>
      simp at h
      simp [cnt, h.1, ih n h.2]

theorem nodup_map_on {α β : Type} (f : α → β) : ∀ (l : List α),
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, hinj, hnd => by
    simp only [List.nodup_cons, List.map_cons, List.mem_map] at *
    refine ⟨?_, nodup_map_on f l (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy])) hnd.2⟩
    rintro ⟨x, hx, he⟩
    exact hnd.1 (hinj x (by simp [hx]) a (by simp) he ▸ hx)


def occC (c : List (MCFGAtom T)) : List (Nat × Nat) :=
  c.filterMap fun
    | MCFGAtom.tm _ => none
    | MCFGAtom.var i j => some (i, j)

def occs (y : List (List (MCFGAtom T))) : List (Nat × Nat) := y.flatMap occC

theorem varOcc_eq (r : MCFGRule N T) : r.varOccurrences = occs r.yield := rfl

theorem mem_occC (c : List (MCFGAtom T)) (i j : Nat) :
    (i, j) ∈ occC c ↔ MCFGAtom.var i j ∈ c := by
  induction c with
  | nil => simp [occC]
  | cons a c ih =>
    cases a with
    | tm x => simp [occC] at ih ⊢; exact ih
    | var i' j' => simp [occC] at ih ⊢; rw [ih]

theorem occs_select_sublist : ∀ (m : List Bool) (y : List (List (MCFGAtom T))),
    (occs (select m y)).Sublist (occs y)
  | [], _ => by simp [select, occs]
  | b :: _, [] => by cases b <;> simp [select, occs]
  | true :: m, c :: y => by
    simp only [select, occs, List.flatMap_cons]
    exact (List.Sublist.refl _).append (occs_select_sublist m y)
  | false :: m, c :: y => by
    simp only [select, occs, List.flatMap_cons]
    exact (occs_select_sublist m y).trans (List.sublist_append_right _ _)

theorem occs_front (p : List (MCFGAtom T)) (ys : List (List (MCFGAtom T))) :
    occs (front p ys) = occC p ++ occs ys := by
  cases ys <;> simp [front, occs, occC, List.filterMap_append]

def renF (f : Nat → Nat → Nat) : MCFGAtom T → MCFGAtom T
  | .tm a => .tm a
  | .var i j => .var i (f i j)

theorem occC_map_ren (f : Nat → Nat → Nat) (c : List (MCFGAtom T)) :
    occC (c.map (renF f)) = (occC c).map (fun x => (x.1, f x.1 x.2)) := by
  induction c with
  | nil => simp [occC]
  | cons a c ih => cases a <;> simp_all [occC, renF]

theorem occs_map_ren (f : Nat → Nat → Nat) (y : List (List (MCFGAtom T))) :
    occs (y.map (List.map (renF f))) = (occs y).map (fun x => (x.1, f x.1 x.2)) := by
  induction y with
  | nil => simp [occs]
  | cons c y ih => simp_all [occs, occC_map_ren]

theorem occC_vars (l : List Nat) :
    occC (l.map (fun i => (MCFGAtom.var i 0 : MCFGAtom T))) = l.map (fun i => (i, 0)) := by
  induction l with
  | nil => simp [occC]
  | cons a l ih => simp_all [occC]

/-! evaluation -/

def piece (args : List (List (List T))) (i j : Nat) : List T := (args[i]?.getD [])[j]?.getD []

theorem evalComp_var (args : List (List (List T))) (i j : Nat) (rest : List (MCFGAtom T)) :
    MCFG.evalComp args (MCFGAtom.var i j :: rest) = piece args i j ++ MCFG.evalComp args rest := by
  simp only [MCFG.evalComp, piece]
  cases args[i]? with
  | none => rfl
  | some t => simp only [Option.getD]; cases t[j]? <;> rfl

theorem evalComp_ren (args args' : List (List (List T))) (f : Nat → Nat → Nat)
    (c : List (MCFGAtom T))
    (h : ∀ i j, MCFGAtom.var i j ∈ c → piece args' i (f i j) = piece args i j) :
    MCFG.evalComp args' (c.map (renF f)) = MCFG.evalComp args c := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    cases a with
    | tm x => simp only [List.map_cons, renF, MCFG.evalComp]; rw [ih (fun i j hm => h i j (by simp [hm]))]
    | var i j =>
      simp only [List.map_cons, renF, evalComp_var]
      rw [ih (fun i j hm => h i j (by simp [hm])), h i j (by simp)]

theorem evalComp_vars (args : List (List (List T))) (l : List Nat)
    (h : ∀ i ∈ l, piece args i 0 = []) :
    MCFG.evalComp args (l.map (fun i => (MCFGAtom.var i 0 : MCFGAtom T))) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, evalComp_var]
    rw [h a (by simp), ih (fun i hi => h i (by simp [hi]))]; rfl

theorem evalYield_front (args : List (List (List T))) (p : List (MCFGAtom T))
    (ys : List (List (MCFGAtom T))) :
    MCFG.evalYield args (front p ys) = front (MCFG.evalComp args p) (MCFG.evalYield args ys) := by
  cases ys <;> simp [front, MCFG.evalYield, MCFG.evalComp_append]

theorem getD_front_nil (l : List (List T)) (k : Nat) :
    (front [] l)[k]?.getD [] = l[k]?.getD [] := by
  cases l with
  | nil => cases k <;> simp [front]
  | cons c cs => cases k <;> simp [front]


theorem length_front {α : Type} (p : List α) (ys : List (List α)) :
    (front p ys).length = max 1 ys.length := by
  cases ys <;> simp [front] <;> omega

theorem choose_list {α β : Type} (P : Nat → α → β → Prop) : ∀ (l : List α),
    (∀ i a, l[i]? = some a → ∃ b, P i a b) →
    ∃ l' : List β, l'.length = l.length ∧ ∀ i a b, l[i]? = some a → l'[i]? = some b → P i a b
  | [], _ => ⟨[], rfl, fun i a b h => by simp at h⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h 0 a rfl
    obtain ⟨l', hl, hl'⟩ := choose_list (fun i => P (i + 1)) l (fun i a' ha => h (i + 1) a' (by simpa using ha))
    refine ⟨b :: l', by simp [hl], ?_⟩
    intro i a' b' ha hb'
    cases i with
    | zero => simp at ha hb'; subst ha; subst hb'; exact hb
    | succ i => exact hl' i a' b' (by simpa using ha) (by simpa using hb')


/-! ### Derivation lemmas -/

mutual
  theorem gyield_induct {G : GMCFG N T} (P : N → List (List T) → Prop)
      (step : ∀ (r : MCFGRule N T) (args : List (List (List T))), r ∈ G.rules →
        G.YieldList r.rhs args →
        (∀ (i : Nat) (B : N) (t : List (List T)),
          r.rhs[i]? = some B → args[i]? = some t → P B t) →
        P r.lhs (MCFG.evalYield args r.yield))
      {A : N} {tup : List (List T)} : G.Yield A tup → P A tup
    | GMCFG.Yield.rule (r := r) (args := args) hr hargs =>
      step r args hr hargs (gyieldList_induct P step hargs)

  theorem gyieldList_induct {G : GMCFG N T} (P : N → List (List T) → Prop)
      (step : ∀ (r : MCFGRule N T) (args : List (List (List T))), r ∈ G.rules →
        G.YieldList r.rhs args →
        (∀ (i : Nat) (B : N) (t : List (List T)),
          r.rhs[i]? = some B → args[i]? = some t → P B t) →
        P r.lhs (MCFG.evalYield args r.yield))
      {Bs : List N} {args : List (List (List T))} : G.YieldList Bs args →
        ∀ (i : Nat) (B : N) (t : List (List T)), Bs[i]? = some B → args[i]? = some t → P B t
    | GMCFG.YieldList.nil, _, _, _, h, _ => by simp at h
    | GMCFG.YieldList.cons hy hrest, 0, B, t, h, ht => by
      simp at h ht; subst h; subst ht
      exact gyield_induct P step hy
    | GMCFG.YieldList.cons hy hrest, i + 1, B, t, h, ht =>
      gyieldList_induct P step hrest i B t (by simpa using h) (by simpa using ht)
end

mutual
  theorem myield_induct {N : Type} {G : MCFG N T} (P : N → List (List T) → Prop)
      (step : ∀ (r : MCFGRule N T) (args : List (List (List T))), r ∈ G.rules →
        G.YieldList r.rhs args →
        (∀ (i : Nat) (B : N) (t : List (List T)),
          r.rhs[i]? = some B → args[i]? = some t → P B t) →
        P r.lhs (MCFG.evalYield args r.yield))
      {A : N} {tup : List (List T)} : G.Yield A tup → P A tup
    | MCFG.Yield.rule (r := r) (args := args) hr hargs =>
      step r args hr hargs (myieldList_induct P step hargs)

  theorem myieldList_induct {N : Type} {G : MCFG N T} (P : N → List (List T) → Prop)
      (step : ∀ (r : MCFGRule N T) (args : List (List (List T))), r ∈ G.rules →
        G.YieldList r.rhs args →
        (∀ (i : Nat) (B : N) (t : List (List T)),
          r.rhs[i]? = some B → args[i]? = some t → P B t) →
        P r.lhs (MCFG.evalYield args r.yield))
      {Bs : List N} {args : List (List (List T))} : G.YieldList Bs args →
        ∀ (i : Nat) (B : N) (t : List (List T)), Bs[i]? = some B → args[i]? = some t → P B t
    | MCFG.YieldList.nil, _, _, _, h, _ => by simp at h
    | MCFG.YieldList.cons hy hrest, 0, B, t, h, ht => by
      simp at h ht; subst h; subst ht
      exact myield_induct P step hy
    | MCFG.YieldList.cons hy hrest, i + 1, B, t, h, ht =>
      myieldList_induct P step hrest i B t (by simpa using h) (by simpa using ht)
end

theorem gyl_length {G : GMCFG N T} {Bs : List N} {args : List (List (List T))} :
    G.YieldList Bs args → args.length = Bs.length
  | GMCFG.YieldList.nil => rfl
  | GMCFG.YieldList.cons _ rest => by simp [gyl_length rest]

theorem gyl_of {G : GMCFG N T} : ∀ (Bs : List N) (args : List (List (List T))),
    args.length = Bs.length →
    (∀ (i : Nat) B t, Bs[i]? = some B → args[i]? = some t → G.Yield B t) → G.YieldList Bs args
  | [], [], _, _ => GMCFG.YieldList.nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | B :: Bs, t :: args, h, hy =>
    GMCFG.YieldList.cons (hy 0 B t rfl rfl)
      (gyl_of Bs args (by simpa using h) (fun i B' t' h1 h2 => hy (i + 1) B' t' (by simpa using h1) (by simpa using h2)))

theorem myl_of {N : Type} {G : MCFG N T} : ∀ (Bs : List N) (args : List (List (List T))),
    args.length = Bs.length →
    (∀ (i : Nat) B t, Bs[i]? = some B → args[i]? = some t → G.Yield B t) → G.YieldList Bs args
  | [], [], _, _ => MCFG.YieldList.nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | B :: Bs, t :: args, h, hy =>
    MCFG.YieldList.cons (hy 0 B t rfl rfl)
      (myl_of Bs args (by simpa using h) (fun i B' t' h1 h2 => hy (i + 1) B' t' (by simpa using h1) (by simpa using h2)))

theorem gyield_length {G : GMCFG N T} {A : N} {tup : List (List T)}
    (h : G.Yield A tup) : tup.length = G.dim A := by
  cases h with
  | rule hr _ =>
    rw [MCFG.evalYield_length]
    exact (G.rules_wf _ hr).1

/-! ### The construction -/

section Construction

variable (G : GMCFG N T)

/-- The tuple of a nonterminal restricted to the components selected by `m`. -/
def restrict (m : List Bool) (tup : List (List T)) : List (List T) := front [] (select m tup)

def keptOcc (r : MCFGRule N T) (m : List Bool) : List (Nat × Nat) := occs (select m r.yield)

def cmB (r : MCFGRule N T) (m : List Bool) (i : Nat) (B : N) : List Bool :=
  (List.range (G.dim B)).map fun j => decide ((i, j) ∈ keptOcc r m)

def cmI (r : MCFGRule N T) (m : List Bool) (i : Nat) : List Bool :=
  match r.rhs[i]? with
  | some B => cmB G r m i B
  | none => []

def pre (r : MCFGRule N T) (m : List Bool) : List (MCFGAtom T) :=
  ((List.range r.rhs.length).filter fun i => decide (true ∉ cmI G r m i)).map
    fun i => MCFGAtom.var i 0

def fR (r : MCFGRule N T) (m : List Bool) : Nat → Nat → Nat := fun i j => cnt (cmI G r m i) j

def newRule (r : MCFGRule N T) (m : List Bool) : MCFGRule (N × List Bool) T where
  lhs := (r.lhs, m)
  rhs := r.rhs.mapIdx fun i B => (B, cmB G r m i B)
  yield := front (pre G r m) ((select m r.yield).map (List.map (renF (fR G r m))))

def dim' (A : N × List Bool) : Nat := max 1 (select A.2 (List.range (G.dim A.1))).length

def rules' : List (MCFGRule (N × List Bool) T) :=
  G.rules.flatMap fun r => (bools (G.dim r.lhs)).map (newRule G r)

theorem cmI_of {r : MCFGRule N T} {m : List Bool} {i : Nat} {B : N} (h : r.rhs[i]? = some B) :
    cmI G r m i = cmB G r m i B := by simp [cmI, h]

theorem length_cmB (r : MCFGRule N T) (m : List Bool) (i : Nat) (B : N) :
    (cmB G r m i B).length = G.dim B := by simp [cmB]

theorem cmB_get {r : MCFGRule N T} {m : List Bool} {i j : Nat} {B : N} (hj : j < G.dim B) :
    (cmB G r m i B)[j]? = some (decide ((i, j) ∈ keptOcc r m)) := by
  simp [cmB, hj]

theorem newRule_rhs (r : MCFGRule N T) (m : List Bool) (i : Nat) :
    (newRule G r m).rhs[i]? = (r.rhs[i]?).map fun B => (B, cmB G r m i B) := by
  simp [newRule, List.getElem?_mapIdx]

theorem kept_scope {r : MCFGRule N T} (hr : r ∈ G.rules) {m : List Bool} {i j : Nat}
    (h : (i, j) ∈ keptOcc r m) :
    ∃ B, r.rhs[i]? = some B ∧ j < G.dim B ∧ (cmI G r m i)[j]? = some true := by
  have hs : (i, j) ∈ r.varOccurrences := (occs_select_sublist m r.yield).subset h
  obtain ⟨B, hB, hj⟩ := (G.rules_wf r hr).2.2 i j hs
  refine ⟨B, hB, hj, ?_⟩
  rw [cmI_of G hB, cmB_get G hj]
  simp [h]

end Construction

end NF

namespace NF

section Correctness

variable (G : GMCFG N T)

theorem newRule_wf {r : MCFGRule N T} (hr : r ∈ G.rules) (m : List Bool) :
    (newRule G r m).WellFormed (dim' G) := by
  have hwf := G.rules_wf r hr
  have hocc : (newRule G r m).varOccurrences =
      ((List.range r.rhs.length).filter fun i => decide (true ∉ cmI G r m i)).map (fun i => (i, 0)) ++
        (keptOcc r m).map (fun x => (x.1, fR G r m x.1 x.2)) := by
    rw [varOcc_eq]
    simp only [newRule, occs_front, pre, occC_vars, occs_map_ren, keptOcc]
  refine ⟨?_, ?_, ?_⟩
  · simp only [newRule, dim', length_front, List.length_map, length_select, List.length_range, hwf.1]
  · unfold MCFGRule.isLinear
    rw [hocc, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_on _ _ (by simp) (List.nodup_range.filter _)
    · refine nodup_map_on _ _ ?_ ((occs_select_sublist m r.yield).nodup hwf.2.1)
      rintro ⟨i, j⟩ hx ⟨i', j'⟩ hy he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      obtain ⟨_, _, _, h1⟩ := kept_scope G hr hx
      obtain ⟨_, _, _, h2⟩ := kept_scope G hr hy
      rw [cnt_inj _ h1 h2 he]
    · intro a ha b hb hab
      simp only [List.mem_map, List.mem_filter, List.mem_range] at ha hb
      obtain ⟨i, ⟨_, hi⟩, rfl⟩ := ha
      obtain ⟨⟨i', j'⟩, hx, rfl⟩ := hb
      simp only [Prod.mk.injEq] at hab
      obtain ⟨rfl, _⟩ := hab
      obtain ⟨_, _, _, h1⟩ := kept_scope G hr hx
      simp at hi
      exact hi (List.mem_of_getElem? h1)
  · intro i k
    rw [hocc, newRule_rhs]
    constructor
    · intro h
      rw [List.mem_append] at h
      rcases h with h | h
      · simp only [List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq] at h
        obtain ⟨i', ⟨hi', _⟩, rfl, rfl⟩ := h
        refine ⟨(r.rhs[i'], cmB G r m i' r.rhs[i']), by simp [hi'], ?_⟩
        exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
      · simp only [List.mem_map, Prod.mk.injEq] at h
        obtain ⟨⟨i', j⟩, hx, rfl, rfl⟩ := h
        obtain ⟨B, hB, hj, h1⟩ := kept_scope G hr hx
        refine ⟨(B, cmB G r m i' B), by simp [hB], ?_⟩
        simp only [dim', length_select, List.length_range, fR]
        rw [cmI_of G hB] at h1 ⊢
        have := cnt_lt _ _ _ h1 hj
        omega
    · rintro ⟨B', hB', hk⟩
      simp only [Option.map_eq_some_iff] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      simp only [dim', length_select, List.length_range] at hk
      have hlt : i < r.rhs.length := (List.getElem?_eq_some_iff.mp hB).1
      rw [List.mem_append]
      by_cases hc : k < cnt (cmB G r m i B) (G.dim B)
      · right
        obtain ⟨j, hj, hm, hcj⟩ := exists_of_lt_cnt _ _ _ hc
        rw [cmB_get G hj] at hm
        simp only [Option.some.injEq, decide_eq_true_eq] at hm
        simp only [List.mem_map, Prod.mk.injEq]
        exact ⟨(i, j), hm, rfl, by simp [fR, cmI_of G hB, hcj]⟩
      · left
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq]
        refine ⟨i, ⟨hlt, ?_⟩, by simp⟩
        simp only [decide_eq_true_eq, cmI_of G hB]
        intro hmem
        obtain ⟨j, hj⟩ := List.getElem_of_mem hmem
        obtain ⟨hjl, hje⟩ := hj
        have h1 : (cmB G r m i B)[j]? = some true := by simp [hjl, hje]
        rw [length_cmB] at hjl
        have := cnt_lt _ _ _ h1 hjl
        omega

end Correctness

end NF

namespace NF

section Main

variable (G : GMCFG N T)

theorem eval_new {r : MCFGRule N T} (hr : r ∈ G.rules) (m : List Bool)
    (args args' : List (List (List T)))
    (h : ∀ i, args'[i]? = (args[i]?).map (restrict (cmI G r m i))) :
    MCFG.evalYield args' (newRule G r m).yield = restrict m (MCFG.evalYield args r.yield) := by
  simp only [newRule, evalYield_front, restrict]
  have h0 : MCFG.evalComp args' (pre G r m) = [] := by
    apply evalComp_vars
    intro i hi
    simp only [List.mem_filter, decide_eq_true_eq] at hi
    simp only [piece, h i]
    cases args[i]? with
    | none => rfl
    | some t => simp [restrict, select_nil_of _ t hi.2, front]
  rw [h0]
  congr 1
  simp only [MCFG.evalYield, List.map_map]
  rw [select_map]
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp]
  apply evalComp_ren
  intro i j hv
  have hk : (i, j) ∈ keptOcc r m := by
    simp only [keptOcc, occs, List.mem_flatMap]
    exact ⟨c, hc, (mem_occC c i j).mpr hv⟩
  obtain ⟨_, _, _, h1⟩ := kept_scope G hr hk
  simp only [piece, h i, fR]
  cases args[i]? with
  | none => rfl
  | some t =>
    simp only [Option.map_some, Option.getD_some, restrict]
    rw [getD_front_nil, select_getElem? _ _ _ h1]

/-- The non-erasing grammar. -/
def toMCFG : MCFG (N × List Bool) T where
  start := (G.start, [true])
  dim := dim' G
  dim_pos := fun _ => Nat.le_max_left _ _
  dim_start := by simp [dim', G.dim_start, select]
  rules := rules' G
  rules_wf := by
    intro r' hr'
    simp only [rules', List.mem_flatMap, List.mem_map] at hr'
    obtain ⟨r, hr, m, _, rfl⟩ := hr'
    exact newRule_wf G hr m

theorem back {A' : N × List Bool} {tup' : List (List T)} (hy : (toMCFG G).Yield A' tup') :
    ∃ tup, G.Yield A'.1 tup ∧ tup' = restrict A'.2 tup := by
  refine myield_induct (G := toMCFG G)
    (fun A' tup' => ∃ tup, G.Yield A'.1 tup ∧ tup' = restrict A'.2 tup) ?_ hy
  intro r' args' hr' hyl ih
  simp only [toMCFG, rules', List.mem_flatMap, List.mem_map] at hr'
  obtain ⟨r, hr, m, _, rfl⟩ := hr'
  have hlen' : args'.length = r.rhs.length := by
    rw [MCFG.YieldList.length_eq hyl]; simp [newRule]
  obtain ⟨args, hlen, hargs⟩ := choose_list
    (fun i t' t => ∀ B, r.rhs[i]? = some B → G.Yield B t ∧ t' = restrict (cmB G r m i B) t)
    args' (by
      intro i t' ht'
      have hi : i < r.rhs.length := hlen' ▸ (List.getElem?_eq_some_iff.mp ht').1
      obtain ⟨t, h1, h2⟩ := ih i (r.rhs[i], cmB G r m i r.rhs[i]) t' (by simp [newRule_rhs, hi]) ht'
      exact ⟨t, fun B hB => by
        rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hB
        subst hB; exact ⟨h1, h2⟩⟩)
  have hget : ∀ i, args'[i]? = (args[i]?).map (restrict (cmI G r m i)) := by
    intro i
    by_cases hi : i < args'.length
    · have hi2 : i < args.length := by omega
      have hi3 : i < r.rhs.length := by omega
      obtain ⟨_, h2⟩ := hargs i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi2)
        r.rhs[i] (List.getElem?_eq_getElem hi3)
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2, h2,
        cmI_of G (List.getElem?_eq_getElem hi3)]
      rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; rfl
  have hyl' : G.YieldList r.rhs args := by
    apply gyl_of r.rhs args (by omega)
    intro i B t hB ht
    have hi : i < args'.length := by
      have := (List.getElem?_eq_some_iff.mp ht).1; omega
    exact (hargs i _ t (List.getElem?_eq_getElem hi) ht B hB).1
  exact ⟨_, GMCFG.Yield.rule hr hyl', eval_new G hr m args args' hget⟩

theorem fwd {A : N} {tup : List (List T)} (hy : G.Yield A tup) :
    ∀ m : List Bool, m.length = G.dim A → (toMCFG G).Yield (A, m) (restrict m tup) := by
  refine gyield_induct (G := G)
    (fun A tup => ∀ m : List Bool, m.length = G.dim A → (toMCFG G).Yield (A, m) (restrict m tup))
    ?_ hy
  intro r args hr hyl ih m hm
  let args' := args.mapIdx fun i t => restrict (cmI G r m i) t
  have hget : ∀ i, args'[i]? = (args[i]?).map (restrict (cmI G r m i)) := by
    intro i; simp [args', List.getElem?_mapIdx]
  have hmem : newRule G r m ∈ (toMCFG G).rules := by
    simp only [toMCFG, rules', List.mem_flatMap, List.mem_map]
    exact ⟨r, hr, m, hm ▸ mem_bools m, rfl⟩
  have hyl' : (toMCFG G).YieldList (newRule G r m).rhs args' := by
    apply myl_of
    · simp [args', newRule, gyl_length hyl]
    · rintro i ⟨B, mm⟩ t' hB ht'
      rw [newRule_rhs, Option.map_eq_some_iff] at hB
      obtain ⟨B0, hB0, he⟩ := hB
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [hget, Option.map_eq_some_iff] at ht'
      obtain ⟨t, ht, rfl⟩ := ht'
      rw [cmI_of G hB0]
      exact ih i B0 t hB0 ht _ (length_cmB G r m i B0)
  have := MCFG.Yield.rule hmem hyl'
  rw [eval_new G hr m args args' hget] at this
  exact this

end Main

end NF

/-- **Non-erasing normal form** (Seki et al. 1991, Lemma 2.2, condition (f3)).  Every
    multiple context-free grammar is equivalent to a non-erasing one. -/
theorem exists_nonerasing (G : GMCFG N T) :
    ∃ (N' : Type) (G' : MCFG N' T), ∀ w, G'.Lang w ↔ G.Lang w := by
  refine ⟨N × List Bool, NF.toMCFG G, fun w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨tup, hy, he⟩ := NF.back G h
    have hl := NF.gyield_length hy
    simp only [NF.toMCFG, G.dim_start] at hl
    match tup, hl with
    | [x], _ =>
      simp [NF.toMCFG, NF.restrict, NF.select, NF.front] at he hy
      subst he; exact hy
  · have := NF.fwd G h [true] (by simp [G.dim_start])
    simpa [MCFG.Lang, NF.toMCFG, NF.restrict, NF.select, NF.front] using this

end F2xZ
