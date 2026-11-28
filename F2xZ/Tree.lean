/-
  Tree words: the depth-first word of a binary tree in which every node is spelled by a
  code with its own run length.
-/
import F2xZ.Defs

namespace F2xZ

/-- A binary tree.  Every node carries a label `n`, the length of the run of `a`'s in its
    code; leaves carry one letter. -/
inductive Tree where
  | leaf (n : Nat) (s : Sym)
  | node (n : Nat) (l r : Tree)
  deriving Repr

namespace Tree

/-- The label of the root. -/
def label : Tree → Nat
  | leaf n _ => n
  | node n _ _ => n

/-- All labels. -/
def labels : Tree → List Nat
  | leaf n _ => [n]
  | node n l r => n :: (labels l ++ labels r)

/-- All subtrees, including the tree itself. -/
def subtrees : Tree → List Tree
  | leaf n s => [leaf n s]
  | node n l r => node n l r :: (subtrees l ++ subtrees r)

/-- Every leaf carries `t` or `T`. -/
def LeafOK : Tree → Prop
  | leaf _ s => s = Sym.t ∨ s = Sym.T
  | node _ l r => LeafOK l ∧ LeafOK r

end Tree

/-- Code of a 0-child with label `n`: `aⁿ b`. -/
def code0 (n : Nat) : List Sym := List.replicate n Sym.a ++ [Sym.b]

/-- Its inverse: `B Aⁿ`. -/
def code0' (n : Nat) : List Sym := Sym.B :: List.replicate n Sym.A

/-- Code of a 1-child with label `n`: `b aⁿ b`. -/
def code1 (n : Nat) : List Sym := Sym.b :: (List.replicate n Sym.a ++ [Sym.b])

/-- Its inverse: `B Aⁿ B`. -/
def code1' (n : Nat) : List Sym := Sym.B :: (List.replicate n Sym.A ++ [Sym.B])

namespace Tree

/-- The depth-first word of a tree, without the code of its root. -/
def body : Tree → List Sym
  | leaf _ s => [s]
  | node _ l r =>
    code0 l.label ++ body l ++ code0' l.label ++ (code1 r.label ++ body r ++ code1' r.label)

/-- The tree word: the root is entered like a 1-child. -/
def word (T : Tree) : List Sym := code1 T.label ++ T.body ++ code1' T.label

/-- Number of leaves below a node that carry the letter `x`. -/
def mu (x : Sym) (T : Tree) : Nat := T.body.count x

/-- The weight function: the label of an internal node is sent to the number of
    `x`-leaves below its 0-child; every other number to `0`. -/
def omega (x : Sym) : Tree → Nat → Int
  | leaf _ _, _ => 0
  | node n l r, k =>
    if k = n then (mu x l : Int)
    else if k ∈ labels l then omega x l k
    else omega x r k

/-- Labels are pairwise different and positive, and leaves carry `t` or `T`. -/
def Good (T : Tree) : Prop :=
  T.labels.Nodup ∧ (∀ n ∈ T.labels, 1 ≤ n) ∧ T.LeafOK

/-- `v` is `0` or the number of `x`-leaves below some node. -/
def IsVal (x : Sym) (T : Tree) (v : Int) : Prop :=
  v = 0 ∨ ∃ S ∈ T.subtrees, v = (S.mu x : Int)

/-! ### Helper lemmas: positive words and the stack -/

/-- All letters are generators (no inverse letters). -/
private def Pos (y : FW) : Prop := ∀ a ∈ y, a.2 = true

private theorem pos_nil : Pos [] := by intro a ha; cases ha

private theorem pos_append {u v : FW} (hu : Pos u) (hv : Pos v) : Pos (u ++ v) := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · exact hu a h
  · exact hv a h

private theorem pos_reverse {u : FW} (hu : Pos u) : Pos u.reverse := by
  intro a ha
  exact hu a (List.mem_reverse.1 ha)

private theorem pos_of_prefix {u v : FW} (h : u <+: v) (hv : Pos v) : Pos u := by
  intro a ha
  exact hv a (h.subset ha)

private theorem push_pos_letter {s : FW} (hs : Pos s) {a : Bool × Bool} (ha : a.2 = true) :
    FGWord.push s a = a :: s := by
  cases s with
  | nil => rfl
  | cons b s' =>
    have hb : b.2 = true := hs b (by simp)
    simp [FGWord.push, ha, hb]

private theorem foldl_push_pos : ∀ (y s : FW), Pos y → Pos s →
    y.foldl FGWord.push s = y.reverse ++ s
  | [], s, _, _ => by simp
  | a :: y, s, hy, hs => by
    have ha : a.2 = true := hy a (by simp)
    have hy' : Pos y := fun c hc => hy c (by simp [hc])
    have hs' : Pos (a :: s) := by
      intro c hc
      rcases List.mem_cons.1 hc with h | h
      · rw [h]; exact ha
      · exact hs c h
    rw [List.foldl_cons, push_pos_letter hs ha, foldl_push_pos y (a :: s) hy' hs']
    simp

private theorem foldl_inv_cancel : ∀ (c s : FW),
    (FGWord.inv c).foldl FGWord.push (c.reverse ++ s) = s
  | [], s => rfl
  | a :: c, s => by
    rw [FGWord.inv_cons, List.foldl_append, List.reverse_cons, List.append_assoc,
      foldl_inv_cancel c]
    simp [FGWord.push, FGWord.flip]

private theorem pop_prefix {c p p' : FW} (s : FW) (h : p ++ p' = FGWord.inv c) :
    FGWord.inv p' <+: c ∧
      p.foldl FGWord.push (c.reverse ++ s) = (FGWord.inv p').reverse ++ s := by
  have hc : c = FGWord.inv p' ++ FGWord.inv p := by
    rw [← FGWord.inv_append, h, FGWord.inv_inv]
  refine ⟨⟨FGWord.inv p, hc.symm⟩, ?_⟩
  have h2 := foldl_inv_cancel (FGWord.inv p) ((FGWord.inv p').reverse ++ s)
  rw [FGWord.inv_inv] at h2
  rw [hc, List.reverse_append, List.append_assoc]
  exact h2

private theorem pref_app {α : Type} {q A B : List α} (h : q <+: A ++ B) :
    q <+: A ∨ ∃ q', q = A ++ q' ∧ q' <+: B := by
  obtain ⟨t, ht⟩ := h
  rcases List.append_eq_append_iff.1 ht with ⟨a', h1, _⟩ | ⟨c', h1, h2⟩
  · exact Or.inl ⟨a', h1.symm⟩
  · exact Or.inr ⟨c', h1, ⟨t, h2.symm⟩⟩

/-! ### Helper lemmas: the automaton -/

private theorem run_append : ∀ (q : St) (u v : FW),
    run q (u ++ v) = run q u ++ run (after q u) v
  | _, [], _ => rfl
  | q, a :: u, v => by
    simp only [List.cons_append, run, after]
    split <;> simp [run_append]

private theorem after_append : ∀ (q : St) (u v : FW),
    after q (u ++ v) = after (after q u) v
  | _, [], _ => rfl
  | q, a :: u, v => by
    simp only [List.cons_append, after]
    exact after_append _ u v

private theorem run_prefix {q : St} {u v : FW} (h : u <+: v) : run q u <+: run q v := by
  obtain ⟨t, rfl⟩ := h
  rw [run_append]
  exact List.prefix_append _ _

private theorem step_neg (q : St) (b : Bool) : step q (b, false) = (.s0, none) := by
  cases q with
  | s0 => cases b <;> rfl
  | s1 n => cases n <;> cases b <;> rfl
  | s2 n => cases b <;> rfl

private theorem run_neg : ∀ (u : FW) (q : St), (∀ a ∈ u, a.2 = false) → run q u = []
  | [], _, _ => rfl
  | (b, c) :: u, q, h => by
    have hc : c = false := h (b, c) (by simp)
    subst hc
    have hu : ∀ a ∈ u, a.2 = false := fun a ha => h a (by simp [ha])
    simp only [run, step_neg]
    exact run_neg u _ hu

private theorem step_s1_la (k : Nat) : step (.s1 k) (false, true) = (.s1 (k + 1), none) := by
  cases k <;> rfl

private theorem step_s1_lb (k : Nat) (hk : 1 ≤ k) :
    step (.s1 k) (true, true) = (.s2 k, none) := by
  cases k with
  | zero => omega
  | succ k => rfl

/-- `aⁿ b` as a free word. -/
private def c0 (n : Nat) : FW := List.replicate n (false, true) ++ [(true, true)]

/-- `b aⁿ b` as a free word. -/
private def c1 (n : Nat) : FW := (true, true) :: c0 n

private theorem run_s1_c0 : ∀ (n k : Nat), 1 ≤ k + n →
    run (.s1 k) (c0 n) = [] ∧ after (.s1 k) (c0 n) = .s2 (k + n)
  | 0, k, h => by
    simp [c0, run, after, step_s1_lb k (by omega)]
  | n + 1, k, _ => by
    have ih := run_s1_c0 n (k + 1) (by omega)
    have e : c0 (n + 1) = (false, true) :: c0 n := by
      simp [c0, List.replicate_succ]
    rw [e]
    simp only [run, after, step_s1_la]
    rw [ih.1, ih.2]
    exact ⟨rfl, by congr 1; omega⟩

private theorem run_c0_s2 (m n : Nat) (hn : 1 ≤ n) :
    run (.s2 m) (c0 n) = [] ∧ after (.s2 m) (c0 n) = .s2 n := by
  cases n with
  | zero => omega
  | succ n =>
    have ih := run_s1_c0 n 1 (by omega)
    have e : c0 (n + 1) = (false, true) :: c0 n := by
      simp [c0, List.replicate_succ]
    rw [e]
    simp only [run, after, step]
    rw [ih.1, ih.2]
    exact ⟨rfl, by congr 1; omega⟩

private theorem run_c1_s2 (m n : Nat) (hn : 1 ≤ n) :
    run (.s2 m) (c1 n) = [m] ∧ after (.s2 m) (c1 n) = .s2 n := by
  have ih := run_s1_c0 n 0 (by omega)
  simp only [c1, run, after, step]
  rw [ih.1, ih.2]
  exact ⟨rfl, by congr 1; omega⟩

private theorem run_c1_s0 (n : Nat) (hn : 1 ≤ n) :
    run .s0 (c1 n) = [] ∧ after .s0 (c1 n) = .s2 n := by
  have ih := run_s1_c0 n 0 (by omega)
  simp only [c1, run, after, step]
  rw [ih.1, ih.2]
  exact ⟨rfl, by congr 1; omega⟩

private theorem pos_c0 (n : Nat) : Pos (c0 n) := by
  intro a ha
  simp only [c0, List.mem_append, List.mem_replicate, List.mem_singleton] at ha
  rcases ha with ⟨_, h⟩ | h <;> rw [h]

private theorem pos_c1 (n : Nat) : Pos (c1 n) := by
  intro a ha
  rcases List.mem_cons.1 ha with h | h
  · rw [h]
  · exact pos_c0 n a h

private theorem psi_pos (Y : FW) (hY : Pos Y) (ω : Nat → Int) :
    Psi Y ω = ((run .s0 Y).map ω).sum := by
  have h : run .s0 (FGWord.inv Y) = [] := by
    apply run_neg
    intro a ha
    simp only [FGWord.inv, List.mem_reverse, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    simp [hY b hb]
  simp [Psi, ev, occ, h]

/-! ### Helper lemmas: codes -/

private theorem proj_append (u v : List Sym) : proj (u ++ v) = proj u ++ proj v := by
  simp [proj, List.filterMap_append]

private theorem proj_code0 (n : Nat) : proj (code0 n) = c0 n := by
  simp [proj, code0, c0, List.filterMap_append,
    List.filterMap_replicate_of_some (show Sym.toFree Sym.a = some (false, true) from rfl),
    Sym.toFree]

private theorem proj_code0' (n : Nat) : proj (code0' n) = FGWord.inv (c0 n) := by
  simp [proj, code0', c0, FGWord.inv,
    List.filterMap_replicate_of_some (show Sym.toFree Sym.A = some (false, false) from rfl),
    Sym.toFree]

private theorem proj_code1 (n : Nat) : proj (code1 n) = c1 n := by
  simp [proj, code1, c1, c0, List.filterMap_append,
    List.filterMap_replicate_of_some (show Sym.toFree Sym.a = some (false, true) from rfl),
    Sym.toFree]

private theorem proj_code1' (n : Nat) : proj (code1' n) = FGWord.inv (c1 n) := by
  simp [proj, code1', c1, c0, FGWord.inv, List.filterMap_append,
    List.filterMap_replicate_of_some (show Sym.toFree Sym.A = some (false, false) from rfl),
    Sym.toFree]

private theorem count_code0 {x : Sym} (hx : x = Sym.t ∨ x = Sym.T) (n : Nat) :
    (code0 n).count x = 0 := by
  rcases hx with h | h <;> subst h <;> simp [code0, List.count_replicate]

private theorem count_code0' {x : Sym} (hx : x = Sym.t ∨ x = Sym.T) (n : Nat) :
    (code0' n).count x = 0 := by
  rcases hx with h | h <;> subst h <;> simp [code0', List.count_replicate]

private theorem count_code1 {x : Sym} (hx : x = Sym.t ∨ x = Sym.T) (n : Nat) :
    (code1 n).count x = 0 := by
  rcases hx with h | h <;> subst h <;> simp [code1, List.count_replicate]

private theorem count_code1' {x : Sym} (hx : x = Sym.t ∨ x = Sym.T) (n : Nat) :
    (code1' n).count x = 0 := by
  rcases hx with h | h <;> subst h <;> simp [code1', List.count_replicate]

private theorem count_prefix_zero {x : Sym} {q c : List Sym} (h : q <+: c)
    (hc : c.count x = 0) : q.count x = 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.count_append] at hc
  omega

private theorem proj_prefix {q c : List Sym} (h : q <+: c) : proj q <+: proj c := by
  obtain ⟨t, rfl⟩ := h
  rw [proj_append]
  exact List.prefix_append _ _

private theorem mu_node {x : Sym} (hx : x = Sym.t ∨ x = Sym.T) (n : Nat) (l r : Tree) :
    mu x (node n l r) = mu x l + mu x r := by
  simp only [mu, body, List.count_append, count_code0 hx, count_code0' hx, count_code1 hx,
    count_code1' hx]
  omega

/-! ### Helper lemmas: subtrees and the weight function -/

private theorem self_mem_subtrees (T : Tree) : T ∈ T.subtrees := by
  cases T <;> simp [subtrees]

private theorem label_mem_labels (T : Tree) : T.label ∈ T.labels := by
  cases T <;> simp [label, labels]

private theorem isVal_left {x : Sym} {n : Nat} {l r : Tree} {v : Int} (h : l.IsVal x v) :
    (node n l r).IsVal x v := by
  rcases h with h | ⟨S, hS, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨S, by simp [subtrees, hS], h⟩

private theorem isVal_right {x : Sym} {n : Nat} {l r : Tree} {v : Int} (h : r.IsVal x v) :
    (node n l r).IsVal x v := by
  rcases h with h | ⟨S, hS, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨S, by simp [subtrees, hS], h⟩

private theorem label_mem_of_subtree : ∀ (T S : Tree), S ∈ T.subtrees → S.label ∈ T.labels
  | leaf n s, S, h => by
    simp only [subtrees, List.mem_singleton] at h
    subst h
    simp [label, labels]
  | node n l r, S, h => by
    simp only [subtrees, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · subst h; simp [label, labels]
    · have := label_mem_of_subtree l S h
      simp [labels, this]
    · have := label_mem_of_subtree r S h
      simp [labels, this]

private theorem omega_node (x : Sym) : ∀ (T : Tree), T.labels.Nodup →
    ∀ m l r, node m l r ∈ T.subtrees → T.omega x m = (l.mu x : Int)
  | leaf n s, _, m, l, r, h => by
    simp [subtrees] at h
  | node n L R, hnd, m, l, r, h => by
    simp only [labels, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at hnd
    obtain ⟨⟨hnL, hnR⟩, hL, hR, hLR⟩ := hnd
    simp only [subtrees, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · injection h with h1 h2 h3
      subst h1; subst h2
      simp [omega]
    · have hm : m ∈ L.labels := label_mem_of_subtree L _ h
      have hne : m ≠ n := fun e => hnL (e ▸ hm)
      simp only [omega, hne, hm, ite_false, ite_true]
      exact omega_node x L hL m l r h
    · have hm : m ∈ R.labels := label_mem_of_subtree R _ h
      have hne : m ≠ n := fun e => hnR (e ▸ hm)
      have hmL : m ∉ L.labels := fun e => hLR m e m hm rfl
      simp only [omega, hne, hmL, ite_false]
      exact omega_node x R hR m l r h

/-! ### The body of a tree on top of a positive stack -/

private theorem body_stack : ∀ (T : Tree), T.LeafOK → ∀ s : FW, Pos s →
    (proj T.body).foldl FGWord.push s = s
  | leaf n c, hT, s, _ => by
    rcases hT with h | h <;> subst h <;> rfl
  | node n l r, hT, s, hs => by
    obtain ⟨hl, hr⟩ := hT
    simp only [body, proj_append, List.foldl_append, proj_code0, proj_code0', proj_code1,
      proj_code1']
    rw [foldl_push_pos _ _ (pos_c0 _) hs,
      body_stack l hl _ (pos_append (pos_reverse (pos_c0 _)) hs), foldl_inv_cancel,
      foldl_push_pos _ _ (pos_c1 _) hs,
      body_stack r hr _ (pos_append (pos_reverse (pos_c1 _)) hs), foldl_inv_cancel]

private theorem prefix_one_cases {u : List Nat} {n : Nat} (h : u <+: [n]) :
    u = [] ∨ u = [n] := by
  rcases List.prefix_cons_iff.1 h with h | ⟨t, h1, h2⟩
  · exact Or.inl h
  · rw [List.prefix_nil.1 h2] at h1
    exact Or.inr h1

/-- The invariant of Lemma 2.4 for the body of a subtree read on top of a positive
    stack `s`, from the automaton state `s2 T.label`. -/
private theorem body_inv (x : Sym) (hx : x = Sym.t ∨ x = Sym.T) (ω : Nat → Int) :
    ∀ (T : Tree), T.LeafOK → (∀ n ∈ T.labels, 1 ≤ n) →
      (∀ m l r, node m l r ∈ T.subtrees → ω m = (l.mu x : Int)) →
      ∀ (s : FW), Pos s → ∀ q, q <+: T.body →
        ∃ (y : FW) (δ : Int), Pos y ∧ (proj q).foldl FGWord.push s = y.reverse ++ s ∧
          T.IsVal x δ ∧ (q.count x : Int) = ((run (.s2 T.label) y).map ω).sum + δ
  | leaf n c, hT, _, _, s, _, q, hq => by
    have hpb : proj (body (leaf n c)) = [] := by
      rcases hT with h | h <;> subst h <;> rfl
    have hpq : proj q = [] := List.prefix_nil.1 (hpb ▸ proj_prefix hq)
    rcases List.prefix_cons_iff.1 hq with h | ⟨t, h1, h2⟩
    · subst h
      exact ⟨[], 0, pos_nil, rfl, Or.inl rfl, by simp [run]⟩
    · rw [List.prefix_nil.1 h2] at h1
      subst h1
      refine ⟨[], ((leaf n c).mu x : Int), pos_nil, ?_, Or.inr ⟨_, self_mem_subtrees _, rfl⟩, ?_⟩
      · rw [hpq]; rfl
      · simp [run, mu, body]
  | node n l r, hT, hpos, hω, s, hs, q, hq => by
    obtain ⟨hl, hr⟩ := hT
    have ha : 1 ≤ l.label := hpos _ (by simp [labels, label_mem_labels])
    have hb : 1 ≤ r.label := hpos _ (by simp [labels, label_mem_labels])
    have hposl : ∀ k ∈ l.labels, 1 ≤ k := fun k hk => hpos k (by simp [labels, hk])
    have hposr : ∀ k ∈ r.labels, 1 ≤ k := fun k hk => hpos k (by simp [labels, hk])
    have hωl : ∀ m l' r', node m l' r' ∈ l.subtrees → ω m = (l'.mu x : Int) :=
      fun m l' r' h => hω m l' r' (by simp [subtrees, h])
    have hωr : ∀ m l' r', node m l' r' ∈ r.subtrees → ω m = (l'.mu x : Int) :=
      fun m l' r' h => hω m l' r' (by simp [subtrees, h])
    have hωn : ω n = (l.mu x : Int) := hω n l r (by simp [subtrees])
    have hmu : mu x (node n l r) = mu x l + mu x r := mu_node hx n l r
    have R0 := run_c0_s2 n l.label ha
    have R1 := run_c1_s2 n r.label hb
    have hs0 : Pos ((c0 l.label).reverse ++ s) := pos_append (pos_reverse (pos_c0 _)) hs
    have hs1 : Pos ((c1 r.label).reverse ++ s) := pos_append (pos_reverse (pos_c1 _)) hs
    have hlmem : l ∈ (node n l r).subtrees := by simp [subtrees, self_mem_subtrees]
    have hrmem : r ∈ (node n l r).subtrees := by simp [subtrees, self_mem_subtrees]
    have c00 := count_code0 hx l.label
    have c00' := count_code0' hx l.label
    have c10 := count_code1 hx r.label
    simp only [body, List.append_assoc] at hq
    show ∃ (y : FW) (δ : Int), Pos y ∧ (proj q).foldl FGWord.push s = y.reverse ++ s ∧
          (node n l r).IsVal x δ ∧ (q.count x : Int) = ((run (.s2 n) y).map ω).sum + δ
    rcases pref_app hq with h1 | ⟨q1, rfl, hq1⟩
    · -- inside `code0 l.label`
      have hp : proj q <+: c0 l.label := proj_code0 l.label ▸ proj_prefix h1
      have hrun : run (.s2 n) (proj q) = [] := by
        have := run_prefix (q := .s2 n) hp
        rw [R0.1] at this
        exact List.prefix_nil.1 this
      refine ⟨proj q, 0, pos_of_prefix hp (pos_c0 _), foldl_push_pos _ _ (pos_of_prefix hp (pos_c0 _)) hs,
        Or.inl rfl, ?_⟩
      rw [hrun, count_prefix_zero h1 c00]; rfl
    rcases pref_app hq1 with h2 | ⟨q2, rfl, hq2⟩
    · -- inside the body of `l`
      obtain ⟨y', δ', hy', hst', hval', hcnt'⟩ := body_inv x hx ω l hl hposl hωl _ hs0 q1 h2
      refine ⟨c0 l.label ++ y', δ', pos_append (pos_c0 _) hy', ?_, isVal_left hval', ?_⟩
      · rw [proj_append, List.foldl_append, proj_code0, foldl_push_pos _ _ (pos_c0 _) hs, hst']
        simp
      · rw [run_append, R0.1, R0.2, List.count_append, c00]
        simpa using hcnt'
    rcases pref_app hq2 with h3 | ⟨q3, rfl, hq3⟩
    · -- inside `code0' l.label`
      obtain ⟨t, ht⟩ := h3
      have hpt : proj q2 ++ proj t = FGWord.inv (c0 l.label) := by
        rw [← proj_append, ht, proj_code0']
      obtain ⟨hpre, hpop⟩ := pop_prefix s hpt
      have hrun : run (.s2 n) (FGWord.inv (proj t)) = [] := by
        have := run_prefix (q := .s2 n) hpre
        rw [R0.1] at this
        exact List.prefix_nil.1 this
      refine ⟨FGWord.inv (proj t), (l.mu x : Int), pos_of_prefix hpre (pos_c0 _), ?_,
        Or.inr ⟨l, hlmem, rfl⟩, ?_⟩
      · rw [proj_append, proj_append, List.foldl_append, List.foldl_append, proj_code0,
          foldl_push_pos _ _ (pos_c0 _) hs, body_stack l hl _ hs0, hpop]
      · have hq2c : q2.count x = 0 := count_prefix_zero ⟨t, ht⟩ c00'
        rw [hrun, List.count_append, List.count_append, c00, hq2c]
        simp [mu]
    have st3 : ∀ w : List Sym, (proj (code0 l.label ++ (l.body ++ (code0' l.label ++ w)))).foldl
        FGWord.push s = (proj w).foldl FGWord.push s := by
      intro w
      rw [proj_append, proj_append, proj_append, List.foldl_append, List.foldl_append,
        List.foldl_append, proj_code0, proj_code0',
        foldl_push_pos _ _ (pos_c0 _) hs, body_stack l hl _ hs0, foldl_inv_cancel]
    have ct3 : ∀ w : List Sym, (code0 l.label ++ (l.body ++ (code0' l.label ++ w))).count x
        = l.mu x + w.count x := by
      intro w
      rw [List.count_append, List.count_append, List.count_append, c00, c00']
      simp [mu]
    rcases pref_app hq3 with h4 | ⟨q4, rfl, hq4⟩
    · -- inside `code1 r.label`
      have hp : proj q3 <+: c1 r.label := proj_code1 r.label ▸ proj_prefix h4
      have hrun : run (.s2 n) (proj q3) <+: [n] := by
        have := run_prefix (q := .s2 n) hp
        rw [R1.1] at this
        exact this
      have hq3c : q3.count x = 0 := count_prefix_zero h4 c10
      have hst : (proj (code0 l.label ++ (l.body ++ (code0' l.label ++ q3)))).foldl
          FGWord.push s = (proj q3).reverse ++ s := by
        rw [st3, foldl_push_pos _ _ (pos_of_prefix hp (pos_c1 _)) hs]
      rcases prefix_one_cases hrun with e | e
      · refine ⟨proj q3, (l.mu x : Int), pos_of_prefix hp (pos_c1 _), hst,
          Or.inr ⟨l, hlmem, rfl⟩, ?_⟩
        rw [e, ct3, hq3c]; simp
      · refine ⟨proj q3, 0, pos_of_prefix hp (pos_c1 _), hst, Or.inl rfl, ?_⟩
        rw [e, ct3, hq3c]; simp [hωn]
    rcases pref_app hq4 with h5 | ⟨q5, rfl, hq5⟩
    · -- inside the body of `r`
      obtain ⟨y', δ', hy', hst', hval', hcnt'⟩ := body_inv x hx ω r hr hposr hωr _ hs1 q4 h5
      refine ⟨c1 r.label ++ y', δ', pos_append (pos_c1 _) hy', ?_, isVal_right hval', ?_⟩
      · rw [st3, proj_append, List.foldl_append, proj_code1, foldl_push_pos _ _ (pos_c1 _) hs,
          hst']
        simp
      · rw [run_append, R1.1, R1.2, ct3, List.count_append, c10]
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil, hωn]
        omega
    · -- inside `code1' r.label`
      obtain ⟨t, ht⟩ := hq5
      have hpt : proj q5 ++ proj t = FGWord.inv (c1 r.label) := by
        rw [← proj_append, ht, proj_code1']
      obtain ⟨hpre, hpop⟩ := pop_prefix s hpt
      have hrun : run (.s2 n) (FGWord.inv (proj t)) <+: [n] := by
        have := run_prefix (q := .s2 n) hpre
        rw [R1.1] at this
        exact this
      have hq5c : q5.count x = 0 := count_prefix_zero ⟨t, ht⟩ (count_code1' hx r.label)
      have hst : (proj (code0 l.label ++ (l.body ++ (code0' l.label ++ (code1 r.label ++
          (r.body ++ q5)))))).foldl FGWord.push s = (FGWord.inv (proj t)).reverse ++ s := by
        rw [st3, proj_append, proj_append, List.foldl_append, List.foldl_append, proj_code1,
          foldl_push_pos _ _ (pos_c1 _) hs, body_stack r hr _ hs1, hpop]
      have hcnt : ((code0 l.label ++ (l.body ++ (code0' l.label ++ (code1 r.label ++
          (r.body ++ q5))))).count x : Int) = (l.mu x : Int) + (r.mu x : Int) := by
        rw [ct3, List.count_append, List.count_append, c10, hq5c]
        simp [mu]
      rcases prefix_one_cases hrun with e | e
      · refine ⟨FGWord.inv (proj t), ((node n l r).mu x : Int), pos_of_prefix hpre (pos_c1 _),
          hst, Or.inr ⟨_, self_mem_subtrees _, rfl⟩, ?_⟩
        rw [e, hcnt, hmu]; simp
      · refine ⟨FGWord.inv (proj t), (r.mu x : Int), pos_of_prefix hpre (pos_c1 _), hst,
          Or.inr ⟨r, hrmem, rfl⟩, ?_⟩
        rw [e, hcnt]; simp [hωn]

/-! ### The three theorems -/

theorem omega_isVal (x : Sym) (T : Tree) (k : Nat) : T.IsVal x (T.omega x k) := by
  induction T with
  | leaf n s => exact Or.inl rfl
  | node n l r ihl ihr =>
    simp only [omega]
    split
    · exact Or.inr ⟨l, by simp [subtrees, self_mem_subtrees], rfl⟩
    · split
      · exact isVal_left ihl
      · exact isVal_right ihr

/-- The tree word is freely trivial. -/
theorem word_trivial (T : Tree) (hT : T.LeafOK) : FGWord.stk (proj T.word) = [] := by
  simp only [word, proj_append, FGWord.stk, List.foldl_append, proj_code1, proj_code1']
  rw [foldl_push_pos _ _ (pos_c1 _) pos_nil,
    body_stack T hT _ (pos_append (pos_reverse (pos_c1 _)) pos_nil), foldl_inv_cancel]

/-- The number of `x` in a prefix of the tree word is `Psi` of the reduced image of the
    prefix, evaluated at the weight function, up to one value. -/
theorem prefix_count (T : Tree) (hT : T.Good) (x : Sym) (hx : x = Sym.t ∨ x = Sym.T)
    (p : List Sym) (hp : p <+: T.word) :
    ∃ δ : Int, T.IsVal x δ ∧
      (p.count x : Int) = Psi (FGWord.reduce (proj p)) (T.omega x) + δ := by
  obtain ⟨hnd, hpos, hok⟩ := hT
  have hL : 1 ≤ T.label := hpos _ (label_mem_labels T)
  have S0 := run_c1_s0 T.label hL
  have hs1 : Pos ((c1 T.label).reverse ++ []) := pos_append (pos_reverse (pos_c1 _)) pos_nil
  have c10 := count_code1 hx T.label
  -- it suffices to exhibit the reduced word as a positive word
  have key : ∀ (Y : FW) (δ : Int), Pos Y → (proj p).foldl FGWord.push [] = Y.reverse ++ [] →
      T.IsVal x δ → (p.count x : Int) = ((run .s0 Y).map (T.omega x)).sum + δ →
      ∃ δ : Int, T.IsVal x δ ∧
        (p.count x : Int) = Psi (FGWord.reduce (proj p)) (T.omega x) + δ := by
    intro Y δ hY hst hval hcnt
    refine ⟨δ, hval, ?_⟩
    have hred : FGWord.reduce (proj p) = Y := by
      simp [FGWord.reduce, hst]
    rw [hred, psi_pos Y hY]
    exact hcnt
  simp only [word, List.append_assoc] at hp
  rcases pref_app hp with h1 | ⟨q1, rfl, hq1⟩
  · have hpp : proj p <+: c1 T.label := proj_code1 T.label ▸ proj_prefix h1
    have hrun : run .s0 (proj p) = [] := by
      have := run_prefix (q := .s0) hpp
      rw [S0.1] at this
      exact List.prefix_nil.1 this
    refine key (proj p) 0 (pos_of_prefix hpp (pos_c1 _))
      (foldl_push_pos _ _ (pos_of_prefix hpp (pos_c1 _)) pos_nil) (Or.inl rfl) ?_
    rw [hrun, count_prefix_zero h1 c10]; rfl
  rcases pref_app hq1 with h2 | ⟨q2, rfl, hq2⟩
  · obtain ⟨y', δ', hy', hst', hval', hcnt'⟩ :=
      body_inv x hx (T.omega x) T hok hpos (omega_node x T hnd) _ hs1 q1 h2
    refine key (c1 T.label ++ y') δ' (pos_append (pos_c1 _) hy') ?_ hval' ?_
    · rw [proj_append, List.foldl_append, proj_code1, foldl_push_pos _ _ (pos_c1 _) pos_nil,
        hst']
      simp
    · rw [run_append, S0.1, S0.2, List.count_append, c10]
      simpa using hcnt'
  · obtain ⟨t, ht⟩ := hq2
    have hpt : proj q2 ++ proj t = FGWord.inv (c1 T.label) := by
      rw [← proj_append, ht, proj_code1']
    obtain ⟨hpre, hpop⟩ := pop_prefix [] hpt
    have hrun : run .s0 (FGWord.inv (proj t)) = [] := by
      have := run_prefix (q := .s0) hpre
      rw [S0.1] at this
      exact List.prefix_nil.1 this
    have hq2c : q2.count x = 0 := count_prefix_zero ⟨t, ht⟩ (count_code1' hx T.label)
    refine key (FGWord.inv (proj t)) (T.mu x : Int) (pos_of_prefix hpre (pos_c1 _)) ?_
      (Or.inr ⟨T, self_mem_subtrees T, rfl⟩) ?_
    · rw [proj_append, proj_append, List.foldl_append, List.foldl_append, proj_code1,
        foldl_push_pos _ _ (pos_c1 _) pos_nil, body_stack T hok _ hs1, hpop]
    · rw [hrun, List.count_append, List.count_append, c10, hq2c]
      simp [mu]

end Tree

end F2xZ
