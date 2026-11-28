/-
  Free-group words represented as lists of signed generators, together with a
  stack-based free reduction normaliser and its cancellation lemmas.
-/

namespace F2xZ

variable {P : Type}

/-- A word over the free generators `P` and their inverses (`true` = generator, `false` = inverse). -/
abbrev FGWord (P : Type) := List (P × Bool)

namespace FGWord

/-- Formal inverse of a word. -/
def inv (w : FGWord P) : FGWord P := (w.map fun x => (x.1, !x.2)).reverse

/-- Push a letter on a stack (top at the head), cancelling it against the top if the top
    is its inverse. -/
def push [DecidableEq P] (s : FGWord P) (x : P × Bool) : FGWord P :=
  match s with
  | y :: s' => if y.1 = x.1 ∧ y.2 = !x.2 then s' else x :: y :: s'
  | [] => [x]

/-- The freely reduced form of a word. -/
def reduce [DecidableEq P] (w : FGWord P) : FGWord P := (w.foldl push []).reverse

/-- Length of the freely reduced form. -/
def norm [DecidableEq P] (w : FGWord P) : Nat := (reduce w).length

/-! ### Basic theory of the normaliser -/

/-- `x` and `y` are mutually inverse letters. -/
abbrev Canc (x y : P × Bool) : Prop := x.1 = y.1 ∧ x.2 = !y.2

theorem canc_symm {x y : P × Bool} (h : Canc x y) : Canc y x := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1.symm, ?_⟩
  rw [h2]; simp

/-- A word (or stack) without adjacent mutually inverse letters. -/
def Red (s : FGWord P) : Prop :=
  ∀ (l₁ l₂ : FGWord P) (x y : P × Bool), s = l₁ ++ x :: y :: l₂ → ¬ Canc x y

theorem red_nil : Red ([] : FGWord P) := by
  intro l₁ l₂ x y h
  have := congrArg List.length h
  simp at this

theorem red_single (x : P × Bool) : Red [x] := by
  intro l₁ l₂ a b h
  have := congrArg List.length h
  simp at this
  omega

theorem red_cons_cons {x y : P × Bool} {s : FGWord P} :
    Red (x :: y :: s) ↔ ¬ Canc x y ∧ Red (y :: s) := by
  constructor
  · intro H
    refine ⟨H [] s x y rfl, ?_⟩
    intro l₁ l₂ a b h
    exact H (x :: l₁) l₂ a b (by rw [h]; rfl)
  · rintro ⟨h1, h2⟩ l₁ l₂ a b h
    cases l₁ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact h1
    | cons c l₁ =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact h2 l₁ l₂ a b h.2

theorem red_tail {x : P × Bool} {s : FGWord P} (h : Red (x :: s)) : Red s := by
  intro l₁ l₂ a b e
  exact h (x :: l₁) l₂ a b (by rw [e]; rfl)

theorem red_reverse {s : FGWord P} (h : Red s) : Red s.reverse := by
  intro l₁ l₂ a b e
  have e' : s = l₂.reverse ++ b :: a :: l₁.reverse := by
    have := congrArg List.reverse e
    simp only [List.reverse_reverse] at this
    rw [this]
    simp
  exact fun hc => h _ _ _ _ e' (canc_symm hc)

/-- The letter-wise inversion used in `inv`. -/
abbrev flip (x : P × Bool) : P × Bool := (x.1, !x.2)

theorem red_map_flip {t : FGWord P} (h : Red t) : Red (t.map flip) := by
  induction t with
  | nil => exact red_nil
  | cons x t ih =>
    cases t with
    | nil => exact red_single _
    | cons y s =>
      rw [red_cons_cons] at h
      have ih' := ih h.2
      simp only [List.map_cons] at ih' ⊢
      rw [red_cons_cons]
      refine ⟨?_, ih'⟩
      intro hc
      apply h.1
      obtain ⟨h1, h2⟩ := hc
      refine ⟨h1, ?_⟩
      simpa using h2

theorem push_cons_of_canc [DecidableEq P] {y x : P × Bool} {s : FGWord P} (h : Canc y x) :
    push (y :: s) x = s := by
  simp only [push]
  split
  · rfl
  · contradiction

theorem push_cons_of_not [DecidableEq P] {y x : P × Bool} {s : FGWord P} (h : ¬ Canc y x) :
    push (y :: s) x = x :: y :: s := by
  simp only [push]
  split
  · contradiction
  · rfl

theorem red_push [DecidableEq P] {s : FGWord P} (h : Red s) (x : P × Bool) :
    Red (push s x) := by
  cases s with
  | nil => exact red_single x
  | cons y s' =>
    by_cases hc : Canc y x
    · rw [push_cons_of_canc hc]; exact red_tail h
    · rw [push_cons_of_not hc, red_cons_cons]
      exact ⟨fun h' => hc (canc_symm h'), h⟩

theorem red_foldl [DecidableEq P] (w : FGWord P) :
    ∀ (s : FGWord P), Red s → Red (w.foldl push s) := by
  induction w with
  | nil => intro s hs; exact hs
  | cons x w ih => intro s hs; exact ih _ (red_push hs x)

/-- Pushing a letter and then its inverse onto a reduced stack gives the stack back. -/
theorem push_push [DecidableEq P] {s : FGWord P} (h : Red s) {x z : P × Bool}
    (hc : Canc x z) : push (push s x) z = s := by
  cases s with
  | nil =>
    show push [x] z = []
    exact push_cons_of_canc hc
  | cons y s' =>
    by_cases hy : Canc y x
    · rw [push_cons_of_canc hy]
      have hyz : y = z := by
        obtain ⟨a1, a2⟩ := hy
        obtain ⟨b1, b2⟩ := hc
        apply Prod.ext
        · exact a1.trans b1
        · rw [a2, b2]; simp
      subst hyz
      cases s' with
      | nil => rfl
      | cons w s'' =>
        rw [red_cons_cons] at h
        exact push_cons_of_not (fun h' => h.1 (canc_symm h'))
    · rw [push_cons_of_not hy]
      exact push_cons_of_canc hc

/-- The stack computed by the normaliser. -/
def stk [DecidableEq P] (w : FGWord P) : FGWord P := w.foldl push []

theorem reduce_eq_stk [DecidableEq P] (w : FGWord P) : reduce w = (stk w).reverse := rfl

theorem reduce_eq_iff [DecidableEq P] {u v : FGWord P} : reduce u = reduce v ↔ stk u = stk v := by
  rw [reduce_eq_stk, reduce_eq_stk, List.reverse_inj]

theorem norm_eq_len [DecidableEq P] (w : FGWord P) : norm w = (stk w).length := by
  simp [norm, reduce_eq_stk]

theorem red_stk [DecidableEq P] (w : FGWord P) : Red (stk w) := red_foldl w [] red_nil

theorem stk_append [DecidableEq P] (u v : FGWord P) : stk (u ++ v) = v.foldl push (stk u) :=
  List.foldl_append

theorem stk_nil [DecidableEq P] : stk ([] : FGWord P) = [] := rfl

theorem stk_reverse_of_red [DecidableEq P] {s : FGWord P} (h : Red s) : stk s.reverse = s := by
  induction s with
  | nil => rfl
  | cons y s' ih =>
    rw [List.reverse_cons, stk_append, ih (red_tail h)]
    show push s' y = y :: s'
    cases s' with
    | nil => rfl
    | cons w s'' =>
      rw [red_cons_cons] at h
      exact push_cons_of_not (fun h' => h.1 (canc_symm h'))

theorem foldl_push_reverse [DecidableEq P] {s : FGWord P} (hs : Red s) (t : FGWord P)
    (x : P × Bool) :
    (push t x).reverse.foldl push s = push (t.reverse.foldl push s) x := by
  cases t with
  | nil => rfl
  | cons y t' =>
    by_cases hc : Canc y x
    · rw [push_cons_of_canc hc, List.reverse_cons, List.foldl_append]
      exact (push_push (red_foldl _ _ hs) hc).symm
    · rw [push_cons_of_not hc, List.reverse_cons (a := x), List.foldl_append]
      rfl

theorem foldl_append_eq [DecidableEq P] {s : FGWord P} (hs : Red s) (v : FGWord P) :
    ∀ (t : FGWord P), (t.reverse ++ v).foldl push s = (v.foldl push t).reverse.foldl push s := by
  induction v with
  | nil => intro t; simp
  | cons x v ih =>
    intro t
    rw [List.foldl_cons, ← ih (push t x), List.foldl_append, List.foldl_append,
      List.foldl_cons, foldl_push_reverse hs]

theorem foldl_stk_reverse [DecidableEq P] {s : FGWord P} (hs : Red s) (v : FGWord P) :
    v.foldl push s = (stk v).reverse.foldl push s := by
  have := foldl_append_eq hs v []
  simp only [List.reverse_nil, List.nil_append] at this
  exact this

theorem stk_append_right [DecidableEq P] (u v : FGWord P) :
    stk (u ++ v) = stk (u ++ (stk v).reverse) := by
  rw [stk_append, stk_append, ← foldl_stk_reverse (red_stk u)]

theorem stk_append_left [DecidableEq P] (u v : FGWord P) :
    stk (u ++ v) = stk ((stk u).reverse ++ v) := by
  rw [stk_append, stk_append, stk_reverse_of_red (red_stk u)]

theorem stk_congr [DecidableEq P] {u u' v v' : FGWord P} (hu : stk u = stk u')
    (hv : stk v = stk v') : stk (u ++ v) = stk (u' ++ v') := by
  rw [stk_append_left, hu, stk_append_right, hv, ← stk_append_right, ← stk_append_left]

theorem stk_append_of_nil [DecidableEq P] (x : FGWord P) {y : FGWord P} (hy : stk y = []) :
    stk (x ++ y) = stk x := by
  rw [stk_append_right, hy]; simp

theorem stk_mid_of_nil [DecidableEq P] (x : FGWord P) {y : FGWord P} (z : FGWord P)
    (hy : stk y = []) : stk (x ++ (y ++ z)) = stk (x ++ z) := by
  rw [← List.append_assoc, stk_append_left, stk_append_of_nil x hy, ← stk_append_left]

theorem inv_nil : inv ([] : FGWord P) = [] := rfl

theorem inv_cons (x : P × Bool) (w : FGWord P) : inv (x :: w) = inv w ++ [flip x] := by
  simp [inv]

theorem inv_append (u v : FGWord P) : inv (u ++ v) = inv v ++ inv u := by
  simp [inv]

theorem inv_inv (w : FGWord P) : inv (inv w) = w := by
  simp [inv, List.map_reverse, Function.comp_def]

theorem length_inv (w : FGWord P) : (inv w).length = w.length := by
  simp [inv]

theorem stk_append_inv [DecidableEq P] (w : FGWord P) : stk (w ++ inv w) = [] := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [inv_cons]
    have e : x :: w ++ (inv w ++ [flip x]) = [x] ++ (w ++ inv w) ++ [flip x] := by simp
    rw [e, stk_append, List.foldl_cons, List.foldl_nil, stk_append_right, ih]
    show push [x] (flip x) = []
    exact push_cons_of_canc ⟨rfl, by simp⟩

theorem stk_inv_append [DecidableEq P] (w : FGWord P) : stk (inv w ++ w) = [] := by
  have := stk_append_inv (inv w)
  rwa [inv_inv] at this

theorem stk_cancel_inv_left [DecidableEq P] (x y z : FGWord P) :
    stk (x ++ (inv y ++ (y ++ z))) = stk (x ++ z) := by
  rw [← List.append_assoc (inv y)]
  exact stk_mid_of_nil x z (stk_inv_append y)

theorem stk_cancel_inv_right [DecidableEq P] (x y z : FGWord P) :
    stk (x ++ (y ++ (inv y ++ z))) = stk (x ++ z) := by
  rw [← List.append_assoc y]
  exact stk_mid_of_nil x z (stk_append_inv y)

theorem stk_inv_congr [DecidableEq P] {u v : FGWord P} (h : stk u = stk v) :
    stk (inv u) = stk (inv v) := by
  have h1 : stk (inv u ++ v) = [] := by
    rw [stk_append_right, ← h, ← stk_append_right, stk_inv_append]
  calc stk (inv u) = stk (inv u ++ (v ++ inv v)) := by
        rw [stk_append_of_nil _ (stk_append_inv v)]
    _ = stk (inv v) := by
        rw [← List.append_assoc, stk_append_left, h1]; simp

theorem stk_inv [DecidableEq P] (w : FGWord P) : stk (inv w) = inv (stk w) := by
  have h1 : stk w = stk (stk w).reverse := (stk_reverse_of_red (red_stk w)).symm
  rw [stk_inv_congr h1]
  have e : inv (stk w).reverse = ((stk w).map flip).reverse.reverse := by simp [inv]
  rw [e, stk_reverse_of_red (red_reverse (red_map_flip (red_stk w)))]
  rfl

/-! ### Cancellation between a stack and a reduced word -/

private theorem ite_of_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_of_neg {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- Number of letters cancelled when the word `w` is pushed onto the stack `s`. -/
def cl [DecidableEq P] : FGWord P → FGWord P → Nat
  | y :: s, x :: w => if y.1 = x.1 ∧ y.2 = !x.2 then cl s w + 1 else 0
  | _, _ => 0

theorem cl_cons_cons [DecidableEq P] (y x : P × Bool) (s w : FGWord P) :
    cl (y :: s) (x :: w) = if y.1 = x.1 ∧ y.2 = !x.2 then cl s w + 1 else 0 := by
  simp [cl]

theorem cl_nil_left [DecidableEq P] (w : FGWord P) : cl [] w = 0 := by
  cases w <;> simp [cl]

theorem cl_nil_right [DecidableEq P] (s : FGWord P) : cl s [] = 0 := by
  cases s <;> simp [cl]

theorem cl_le [DecidableEq P] (s : FGWord P) :
    ∀ (w : FGWord P), cl s w ≤ s.length ∧ cl s w ≤ w.length := by
  induction s with
  | nil => intro w; simp [cl_nil_left]
  | cons y s ih =>
    intro w
    cases w with
    | nil => simp [cl_nil_right]
    | cons x w =>
      rw [cl_cons_cons]
      by_cases hc : y.1 = x.1 ∧ y.2 = !x.2
      · rw [ite_of_pos hc]
        have := ih w
        simp only [List.length_cons]
        exact ⟨by omega, by omega⟩
      · rw [ite_of_neg hc]
        simp

theorem cl_head_zero [DecidableEq P] {x : P × Bool} {w : FGWord P} (hw : Red (x :: w))
    (s : FGWord P) : cl (x :: s) w = 0 := by
  cases w with
  | nil => exact cl_nil_right _
  | cons z w =>
    rw [red_cons_cons] at hw
    rw [cl_cons_cons, ite_of_neg (show ¬ (x.1 = z.1 ∧ x.2 = !z.2) from hw.1)]

theorem foldl_cl [DecidableEq P] (w : FGWord P) (hw : Red w) :
    ∀ (s : FGWord P), Red s →
      w.foldl push s = (w.drop (cl s w)).reverse ++ s.drop (cl s w) := by
  induction w with
  | nil => intro s _; simp [cl_nil_right]
  | cons x w ih =>
    intro s hs
    have hw' := red_tail hw
    cases s with
    | nil =>
      rw [List.foldl_cons]
      show w.foldl push [x] = _
      rw [ih hw' [x] (red_single x), cl_head_zero hw, cl_nil_left]
      simp
    | cons y s' =>
      by_cases hc : Canc y x
      · rw [List.foldl_cons, push_cons_of_canc hc, ih hw' s' (red_tail hs), cl_cons_cons,
          ite_of_pos (show y.1 = x.1 ∧ y.2 = !x.2 from hc)]
        simp
      · rw [List.foldl_cons, push_cons_of_not hc]
        have hs2 : Red (x :: y :: s') := red_cons_cons.2 ⟨fun h => hc (canc_symm h), hs⟩
        rw [ih hw' _ hs2, cl_head_zero hw, cl_cons_cons,
          ite_of_neg (show ¬ (y.1 = x.1 ∧ y.2 = !x.2) from hc)]
        simp

/-! ### Length bound -/

theorem length_push_le [DecidableEq P] (s : FGWord P) (x : P × Bool) :
    (push s x).length ≤ s.length + 1 := by
  cases s with
  | nil => simp [push]
  | cons y s =>
    by_cases hc : Canc y x
    · rw [push_cons_of_canc hc]; simp only [List.length_cons]; omega
    · rw [push_cons_of_not hc]; simp

theorem length_foldl_push_le [DecidableEq P] (w : FGWord P) :
    ∀ (s : FGWord P), (w.foldl push s).length ≤ s.length + w.length := by
  induction w with
  | nil => intro s; simp
  | cons x w ih =>
    intro s
    have h1 := ih (push s x)
    have h2 := length_push_le s x
    simp only [List.foldl_cons, List.length_cons]
    omega

theorem norm_le_length [DecidableEq P] (w : FGWord P) : norm w ≤ w.length := by
  rw [norm_eq_len]
  have := length_foldl_push_le w []
  simpa [stk] using this

end FGWord
end F2xZ
