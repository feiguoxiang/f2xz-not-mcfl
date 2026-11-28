/-
  The witness trees: a binary tree of depth `d` over ternary trees of depth `e` whose
  leaves carry `t`, and a ternary tree over binary trees whose leaves carry `T`.
-/
import F2xZ.Tree
import F2xZ.Arith

namespace F2xZ

/-- An injective labelling of addresses by positive integers. -/
def lbl (addr : List Bool) : Nat :=
  addr.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 1

/-- A complete binary tree of depth `d` at address `addr`, with the trees `inner` at its
    leaves. -/
def binOver (inner : List Bool → Tree) : Nat → List Bool → Tree
  | 0, addr => inner addr
  | d + 1, addr =>
    Tree.node (lbl addr) (binOver inner d (addr ++ [false])) (binOver inner d (addr ++ [true]))

/-- A complete ternary tree of depth `e`, written with binary nodes, with the trees
    `inner` at its leaves. -/
def ternOver (inner : List Bool → Tree) : Nat → List Bool → Tree
  | 0, addr => inner addr
  | e + 1, addr =>
    Tree.node (lbl addr) (ternOver inner e (addr ++ [false]))
      (Tree.node (lbl (addr ++ [true]))
        (ternOver inner e (addr ++ [true, false]))
        (ternOver inner e (addr ++ [true, true])))

/-- The witness tree for the parameters `d`, `e`. -/
def wit (d e : Nat) : Tree :=
  Tree.node (lbl [])
    (binOver (ternOver (fun addr => Tree.leaf (lbl addr) Sym.t) e) d [false])
    (ternOver (binOver (fun addr => Tree.leaf (lbl addr) Sym.T) d) e [true])

/-! ### The labelling -/

theorem lbl_snoc (a : List Bool) (b : Bool) :
    lbl (a ++ [b]) = 2 * lbl a + (if b then 1 else 0) := by
  simp [lbl, List.foldl_append]

theorem lbl_pos_rev (r : List Bool) : 1 ≤ lbl r.reverse := by
  induction r with
  | nil => simp [lbl]
  | cons b r ih => rw [List.reverse_cons, lbl_snoc]; omega

theorem lbl_pos (a : List Bool) : 1 ≤ lbl a := by
  simpa using lbl_pos_rev a.reverse

theorem lbl_inj_rev : ∀ r r' : List Bool, lbl r.reverse = lbl r'.reverse → r = r' := by
  intro r
  induction r with
  | nil =>
    intro r' h
    cases r' with
    | nil => rfl
    | cons b r' =>
      rw [List.reverse_cons, lbl_snoc] at h
      have := lbl_pos_rev r'
      have h0 : lbl ([] : List Bool).reverse = 1 := rfl
      rw [h0] at h
      omega
  | cons b r ih =>
    intro r' h
    cases r' with
    | nil =>
      rw [List.reverse_cons, lbl_snoc] at h
      have := lbl_pos_rev r
      have h0 : lbl ([] : List Bool).reverse = 1 := rfl
      rw [h0] at h
      omega
    | cons b' r' =>
      rw [List.reverse_cons, lbl_snoc, List.reverse_cons, lbl_snoc] at h
      have hb : b = b' := by
        cases b <;> cases b' <;> simp at h ⊢ <;> omega
      subst hb
      have h' : lbl r.reverse = lbl r'.reverse := by omega
      rw [ih r' h']

theorem lbl_inj {a a' : List Bool} (h : lbl a = lbl a') : a = a' := by
  have := lbl_inj_rev a.reverse a'.reverse (by simpa using h)
  simpa using this

/-! ### Labels are pairwise different -/

/-- The labels of `T` are pairwise different and each is the label of an address that
    extends `addr`. -/
def Below (addr : List Bool) (T : Tree) : Prop :=
  T.labels.Nodup ∧ ∀ n ∈ T.labels, ∃ a, n = lbl (addr ++ a)

theorem below_leaf (a : List Bool) (s : Sym) : Below a (Tree.leaf (lbl a) s) := by
  refine ⟨by simp [Tree.labels], ?_⟩
  intro n hn
  simp [Tree.labels] at hn
  exact ⟨[], by simp [hn]⟩

theorem below_node (addr : List Bool) (l r : Tree)
    (hl : Below (addr ++ [false]) l) (hr : Below (addr ++ [true]) r) :
    Below addr (Tree.node (lbl addr) l r) := by
  obtain ⟨hl1, hl2⟩ := hl
  obtain ⟨hr1, hr2⟩ := hr
  refine ⟨?_, ?_⟩
  · simp only [Tree.labels, List.nodup_cons, List.mem_append, List.nodup_append]
    refine ⟨?_, hl1, hr1, ?_⟩
    · rintro (h | h)
      · obtain ⟨a, ha⟩ := hl2 _ h
        have := congrArg List.length (lbl_inj ha)
        simp at this
      · obtain ⟨a, ha⟩ := hr2 _ h
        have := congrArg List.length (lbl_inj ha)
        simp at this
    · intro x hx y hy hxy
      obtain ⟨a, ha⟩ := hl2 _ hx
      obtain ⟨a', ha'⟩ := hr2 _ hy
      rw [ha, ha'] at hxy
      have := lbl_inj hxy
      simp at this
  · intro n hn
    simp only [Tree.labels, List.mem_cons, List.mem_append] at hn
    rcases hn with rfl | hn | hn
    · exact ⟨[], by simp⟩
    · obtain ⟨a, ha⟩ := hl2 _ hn
      exact ⟨false :: a, by simp [ha]⟩
    · obtain ⟨a, ha⟩ := hr2 _ hn
      exact ⟨true :: a, by simp [ha]⟩

theorem below_binOver (inner : List Bool → Tree) (h : ∀ a, Below a (inner a)) :
    ∀ (d : Nat) (addr : List Bool), Below addr (binOver inner d addr) := by
  intro d
  induction d with
  | zero => intro addr; exact h addr
  | succ d ih => intro addr; exact below_node addr _ _ (ih _) (ih _)

theorem below_ternOver (inner : List Bool → Tree) (h : ∀ a, Below a (inner a)) :
    ∀ (e : Nat) (addr : List Bool), Below addr (ternOver inner e addr) := by
  intro e
  induction e with
  | zero => intro addr; exact h addr
  | succ e ih =>
    intro addr
    refine below_node addr _ _ (ih _) (below_node (addr ++ [true]) _ _ ?_ ?_)
    · have := ih (addr ++ [true, false])
      simpa using this
    · have := ih (addr ++ [true, true])
      simpa using this

theorem leafOK_binOver (inner : List Bool → Tree) (h : ∀ a, (inner a).LeafOK) :
    ∀ (d : Nat) (addr : List Bool), (binOver inner d addr).LeafOK := by
  intro d
  induction d with
  | zero => intro addr; exact h addr
  | succ d ih => intro addr; exact ⟨ih _, ih _⟩

theorem leafOK_ternOver (inner : List Bool → Tree) (h : ∀ a, (inner a).LeafOK) :
    ∀ (e : Nat) (addr : List Bool), (ternOver inner e addr).LeafOK := by
  intro e
  induction e with
  | zero => intro addr; exact h addr
  | succ e ih => intro addr; exact ⟨ih _, ih _, ih _⟩

theorem wit_below (d e : Nat) : Below [] (wit d e) := by
  refine below_node [] _ _ ?_ ?_
  · exact below_binOver _ (fun a => below_ternOver _ (fun a => below_leaf a _) e a) d _
  · exact below_ternOver _ (fun a => below_binOver _ (fun a => below_leaf a _) d a) e _

theorem wit_good (d e : Nat) : (wit d e).Good := by
  obtain ⟨h1, h2⟩ := wit_below d e
  refine ⟨h1, ?_, ?_⟩
  · intro n hn
    obtain ⟨a, rfl⟩ := h2 n hn
    exact lbl_pos _
  · refine ⟨?_, ?_⟩
    · exact leafOK_binOver _ (fun a => leafOK_ternOver _ (fun a => by exact Or.inl rfl) e a) d _
    · exact leafOK_ternOver _ (fun a => leafOK_binOver _ (fun a => by exact Or.inr rfl) d a) e _

/-! ### Counting leaves -/

theorem mu_leaf (x : Sym) (n : Nat) (s : Sym) :
    Tree.mu x (Tree.leaf n s) = if s = x then 1 else 0 := by
  simp [Tree.mu, Tree.body, List.count_singleton]

theorem mu_node (x : Sym) (hx : x = Sym.t ∨ x = Sym.T) (n : Nat) (l r : Tree) :
    Tree.mu x (Tree.node n l r) = Tree.mu x l + Tree.mu x r := by
  rcases hx with rfl | rfl <;>
    simp [Tree.mu, Tree.body, code0, code0', code1, code1', List.count_append,
      List.count_replicate]

theorem word_count (x : Sym) (hx : x = Sym.t ∨ x = Sym.T) (T : Tree) :
    T.word.count x = T.mu x := by
  rcases hx with rfl | rfl <;>
    simp [Tree.word, Tree.mu, code1, code1', List.count_append,
      List.count_replicate]

theorem mu_binOver (x : Sym) (hx : x = Sym.t ∨ x = Sym.T) (inner : List Bool → Tree)
    (c : Nat) (h : ∀ a, Tree.mu x (inner a) = c) :
    ∀ (d : Nat) (addr : List Bool), Tree.mu x (binOver inner d addr) = 2 ^ d * c := by
  intro d
  induction d with
  | zero => intro addr; simpa [binOver] using h addr
  | succ d ih =>
    intro addr
    rw [binOver, mu_node x hx, ih, ih, Nat.pow_succ, Nat.mul_assoc, Nat.two_mul, Nat.mul_add]

theorem mu_ternOver (x : Sym) (hx : x = Sym.t ∨ x = Sym.T) (inner : List Bool → Tree)
    (c : Nat) (h : ∀ a, Tree.mu x (inner a) = c) :
    ∀ (e : Nat) (addr : List Bool), Tree.mu x (ternOver inner e addr) = 3 ^ e * c := by
  intro e
  induction e with
  | zero => intro addr; simpa [ternOver] using h addr
  | succ e ih =>
    intro addr
    rw [ternOver, mu_node x hx, mu_node x hx, ih, ih, ih, Nat.pow_succ, Nat.mul_assoc]
    have : 3 ^ e * (3 * c) = 3 * (3 ^ e * c) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ e) 3, Nat.mul_assoc]
    omega

theorem mu_subtree_zero (x : Sym) (hx : x = Sym.t ∨ x = Sym.T) :
    ∀ (T : Tree), Tree.mu x T = 0 → ∀ S ∈ T.subtrees, Tree.mu x S = 0 := by
  intro T
  induction T with
  | leaf n s =>
    intro h S hS
    simp [Tree.subtrees] at hS
    rw [hS]; exact h
  | node n l r ihl ihr =>
    intro h S hS
    rw [mu_node x hx] at h
    simp only [Tree.subtrees, List.mem_cons, List.mem_append] at hS
    rcases hS with rfl | hS | hS
    · rw [mu_node x hx]; exact h
    · exact ihl (by omega) S hS
    · exact ihr (by omega) S hS

theorem bin_vals (x : Sym) (hx : x = Sym.t ∨ x = Sym.T) (inner : List Bool → Tree)
    (c : Nat) (h : ∀ a, Tree.mu x (inner a) = c) :
    ∀ (d : Nat) (addr : List Bool), ∀ S ∈ (binOver inner d addr).subtrees,
      (∃ a, S ∈ (inner a).subtrees) ∨ (∃ i, i ≤ d ∧ 1 ≤ i ∧ Tree.mu x S = 2 ^ i * c) := by
  intro d
  induction d with
  | zero => intro addr S hS; exact Or.inl ⟨addr, hS⟩
  | succ d ih =>
    intro addr S hS
    simp only [binOver, Tree.subtrees, List.mem_cons, List.mem_append] at hS
    rcases hS with rfl | hS | hS
    · exact Or.inr ⟨d + 1, Nat.le_refl _, by omega,
        mu_binOver x hx inner c h (d + 1) addr⟩
    · rcases ih _ S hS with h1 | ⟨i, hi, hi1, hm⟩
      · exact Or.inl h1
      · exact Or.inr ⟨i, by omega, hi1, hm⟩
    · rcases ih _ S hS with h1 | ⟨i, hi, hi1, hm⟩
      · exact Or.inl h1
      · exact Or.inr ⟨i, by omega, hi1, hm⟩

theorem tern_vals (x : Sym) (hx : x = Sym.t ∨ x = Sym.T) (inner : List Bool → Tree)
    (c : Nat) (h : ∀ a, Tree.mu x (inner a) = c) :
    ∀ (e : Nat) (addr : List Bool), ∀ S ∈ (ternOver inner e addr).subtrees,
      (∃ a, S ∈ (inner a).subtrees) ∨ (∃ j, j ≤ e ∧ 1 ≤ j ∧ Tree.mu x S = 3 ^ j * c) ∨
        (∃ j, j < e ∧ Tree.mu x S = 2 * 3 ^ j * c) := by
  intro e
  induction e with
  | zero => intro addr S hS; exact Or.inl ⟨addr, hS⟩
  | succ e ih =>
    intro addr S hS
    have key : ∀ a, S ∈ (ternOver inner e a).subtrees →
        (∃ a, S ∈ (inner a).subtrees) ∨ (∃ j, j ≤ e + 1 ∧ 1 ≤ j ∧ Tree.mu x S = 3 ^ j * c) ∨
        (∃ j, j < e + 1 ∧ Tree.mu x S = 2 * 3 ^ j * c) := by
      intro a ha
      rcases ih a S ha with h1 | ⟨j, hj, hj1, hm⟩ | ⟨j, hj, hm⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨j, by omega, hj1, hm⟩)
      · exact Or.inr (Or.inr ⟨j, by omega, hm⟩)
    simp only [ternOver, Tree.subtrees, List.mem_cons, List.mem_append] at hS
    rcases hS with rfl | hS | rfl | hS | hS
    · exact Or.inr (Or.inl ⟨e + 1, Nat.le_refl _, by omega,
        mu_ternOver x hx inner c h (e + 1) addr⟩)
    · exact key _ hS
    · refine Or.inr (Or.inr ⟨e, by omega, ?_⟩)
      rw [mu_node x hx, mu_ternOver x hx inner c h, mu_ternOver x hx inner c h,
        Nat.mul_assoc, Nat.two_mul]
    · exact key _ hS
    · exact key _ hS

/-! ### The witness -/

theorem wit_mu_left_t (d e : Nat) (a : List Bool) :
    Tree.mu Sym.t (binOver (ternOver (fun addr => Tree.leaf (lbl addr) Sym.t) e) d a)
      = 2 ^ d * 3 ^ e := by
  rw [mu_binOver Sym.t (Or.inl rfl) _ (3 ^ e)]
  intro a
  rw [mu_ternOver Sym.t (Or.inl rfl) _ 1]
  · simp
  · intro a; simp [mu_leaf]

theorem wit_mu_right_t (d e : Nat) (a : List Bool) :
    Tree.mu Sym.t (ternOver (binOver (fun addr => Tree.leaf (lbl addr) Sym.T) d) e a) = 0 := by
  rw [mu_ternOver Sym.t (Or.inl rfl) _ 0]
  · simp
  · intro a
    rw [mu_binOver Sym.t (Or.inl rfl) _ 0]
    · simp
    · intro a; simp [mu_leaf]

theorem wit_mu_left_T (d e : Nat) (a : List Bool) :
    Tree.mu Sym.T (binOver (ternOver (fun addr => Tree.leaf (lbl addr) Sym.t) e) d a) = 0 := by
  rw [mu_binOver Sym.T (Or.inr rfl) _ 0]
  · simp
  · intro a
    rw [mu_ternOver Sym.T (Or.inr rfl) _ 0]
    · simp
    · intro a; simp [mu_leaf]

theorem wit_mu_right_T (d e : Nat) (a : List Bool) :
    Tree.mu Sym.T (ternOver (binOver (fun addr => Tree.leaf (lbl addr) Sym.T) d) e a)
      = 3 ^ e * 2 ^ d := by
  rw [mu_ternOver Sym.T (Or.inr rfl) _ (2 ^ d)]
  intro a
  rw [mu_binOver Sym.T (Or.inr rfl) _ 1]
  · simp
  · intro a; simp [mu_leaf]

theorem wit_mu_t (d e : Nat) : Tree.mu Sym.t (wit d e) = 2 ^ d * 3 ^ e := by
  rw [wit, mu_node Sym.t (Or.inl rfl), wit_mu_left_t, wit_mu_right_t]; rfl

theorem wit_mu_T (d e : Nat) : Tree.mu Sym.T (wit d e) = 3 ^ e * 2 ^ d := by
  rw [wit, mu_node Sym.T (Or.inr rfl), wit_mu_left_T, wit_mu_right_T]; simp

theorem wit_count_t (d e : Nat) : (wit d e).word.count Sym.t = 2 ^ d * 3 ^ e := by
  rw [word_count Sym.t (Or.inl rfl), wit_mu_t]

theorem wit_count_T (d e : Nat) : (wit d e).word.count Sym.T = 2 ^ d * 3 ^ e := by
  rw [word_count Sym.T (Or.inr rfl), wit_mu_T, Nat.mul_comm]

theorem wit_val_t (d e : Nat) (v : Int) (h : (wit d e).IsVal Sym.t v) : TVal d e v := by
  rcases h with h | ⟨S, hS, rfl⟩
  · exact Or.inl h
  rw [wit] at hS
  simp only [Tree.subtrees, List.mem_cons, List.mem_append] at hS
  rcases hS with rfl | hS | hS
  · refine Or.inr (Or.inl ⟨d, Nat.le_refl _, ?_⟩)
    have := wit_mu_t d e
    rw [wit] at this
    rw [this]; simp
  · rcases bin_vals Sym.t (Or.inl rfl) _ (3 ^ e) (fun a => by
        rw [mu_ternOver Sym.t (Or.inl rfl) _ 1 (fun a => by simp [mu_leaf])]; simp)
        d _ S hS with ⟨a, ha⟩ | ⟨i, hi, _, hm⟩
    · rcases tern_vals Sym.t (Or.inl rfl) _ 1 (fun a => by simp [mu_leaf]) e a S ha with
        ⟨a', ha'⟩ | ⟨j, hj, hj1, hm⟩ | ⟨j, hj, hm⟩
      · simp only [Tree.subtrees, List.mem_singleton] at ha'
        subst ha'
        rcases Nat.eq_zero_or_pos e with he | he
        · subst he
          exact Or.inr (Or.inl ⟨0, Nat.zero_le _, by simp [mu_leaf]⟩)
        · exact Or.inr (Or.inr ⟨0, he, Or.inl (by simp [mu_leaf])⟩)
      · rcases Nat.lt_or_ge j e with hlt | hge
        · exact Or.inr (Or.inr ⟨j, hlt, Or.inl (by rw [hm]; simp)⟩)
        · have : j = e := by omega
          subst this
          exact Or.inr (Or.inl ⟨0, Nat.zero_le _, by rw [hm]; simp⟩)
      · exact Or.inr (Or.inr ⟨j, hj, Or.inr (by rw [hm]; simp)⟩)
    · exact Or.inr (Or.inl ⟨i, hi, by rw [hm]; simp⟩)
  · left
    rw [mu_subtree_zero Sym.t (Or.inl rfl) _ (wit_mu_right_t d e _) S hS]; rfl

theorem wit_val_T (d e : Nat) (v : Int) (h : (wit d e).IsVal Sym.T v) : TVal' d e v := by
  rcases h with h | ⟨S, hS, rfl⟩
  · exact Or.inl h
  rw [wit] at hS
  simp only [Tree.subtrees, List.mem_cons, List.mem_append] at hS
  rcases hS with rfl | hS | hS
  · refine Or.inr (Or.inl ⟨e, Nat.le_refl _, Or.inl ?_⟩)
    have := wit_mu_T d e
    rw [wit] at this
    rw [this]; simp
  · left
    rw [mu_subtree_zero Sym.T (Or.inr rfl) _ (wit_mu_left_T d e _) S hS]; rfl
  · rcases tern_vals Sym.T (Or.inr rfl) _ (2 ^ d) (fun a => by
        rw [mu_binOver Sym.T (Or.inr rfl) _ 1 (fun a => by simp [mu_leaf])]; simp)
        e _ S hS with ⟨a, ha⟩ | ⟨j, hj, _, hm⟩ | ⟨j, hj, hm⟩
    · rcases bin_vals Sym.T (Or.inr rfl) _ 1 (fun a => by simp [mu_leaf]) d a S ha with
        ⟨a', ha'⟩ | ⟨i, hi, hi1, hm⟩
      · simp only [Tree.subtrees, List.mem_singleton] at ha'
        subst ha'
        rcases Nat.eq_zero_or_pos d with hd | hd
        · subst hd
          exact Or.inr (Or.inl ⟨0, Nat.zero_le _, Or.inl (by simp [mu_leaf])⟩)
        · exact Or.inr (Or.inr ⟨0, hd, by simp [mu_leaf]⟩)
      · rcases Nat.lt_or_ge i d with hlt | hge
        · exact Or.inr (Or.inr ⟨i, hlt, by rw [hm]; simp⟩)
        · have : i = d := by omega
          subst this
          exact Or.inr (Or.inl ⟨0, Nat.zero_le _, Or.inl (by rw [hm]; simp)⟩)
    · exact Or.inr (Or.inl ⟨j, hj, Or.inl (by rw [hm]; simp)⟩)
    · exact Or.inr (Or.inl ⟨j, by omega, Or.inr (by rw [hm]; simp)⟩)

end F2xZ
