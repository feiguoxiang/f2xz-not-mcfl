/-
  The counting function `Psi` is a quasimorphism on reduced words.
-/
import F2xZ.Defs

namespace F2xZ

theorem ev_nil (ω : Nat → Int) : ev [] ω = 0 := rfl

theorem ev_append (l₁ l₂ : List Nat) (ω : Nat → Int) :
    ev (l₁ ++ l₂) ω = ev l₁ ω + ev l₂ ω := by
  simp [ev, List.sum_append]

theorem Short.zero : Short 0 (fun _ => 0) :=
  ⟨[], [], by simp, fun ω => by simp [ev]⟩

theorem Short.mono {K K' : Nat} {f : Fn} (h : Short K f) (hk : K ≤ K') : Short K' f := by
  obtain ⟨ps, ns, hl, e⟩ := h
  exact ⟨ps, ns, by omega, e⟩

theorem Short.add {K K' : Nat} {f g : Fn} (hf : Short K f) (hg : Short K' g) :
    Short (K + K') (fun ω => f ω + g ω) := by
  obtain ⟨ps, ns, hl, e⟩ := hf
  obtain ⟨ps', ns', hl', e'⟩ := hg
  refine ⟨ps ++ ps', ns ++ ns', ?_, ?_⟩
  · simp only [List.length_append]; omega
  · intro ω
    show f ω + g ω = _
    rw [ev_append, ev_append, e, e']; omega

theorem Short.neg {K : Nat} {f : Fn} (hf : Short K f) : Short K (fun ω => - f ω) := by
  obtain ⟨ps, ns, hl, e⟩ := hf
  refine ⟨ns, ps, by omega, ?_⟩
  intro ω
  show - f ω = _
  rw [e]; omega

theorem Short.congr {K : Nat} {f g : Fn} (hf : Short K f) (h : ∀ ω, g ω = f ω) : Short K g := by
  obtain ⟨ps, ns, hl, e⟩ := hf
  exact ⟨ps, ns, hl, fun ω => by rw [h, e]⟩

theorem run_cons (q : St) (x : Bool × Bool) (u : FW) :
    run q (x :: u) = (step q x).2.toList ++ run (step q x).1 u := by
  rw [run]
  cases (step q x).2 <;> rfl

/-- The number of emissions is at most the length of the word. -/
theorem length_run_le (q : St) (u : FW) : (run q u).length ≤ u.length := by
  induction u generalizing q with
  | nil => simp [run]
  | cons x u ih =>
    rw [run_cons]
    have := ih (step q x).1
    cases (step q x).2 <;> simp <;> omega

/-- `Psi` of a reduced form is a short functional. -/
theorem psi_short (u : FW) : Short (2 * u.length) (Psi (FGWord.reduce u)) := by
  refine ⟨occ (FGWord.reduce u), occ (FGWord.inv (FGWord.reduce u)), ?_, fun ω => rfl⟩
  have h1 := length_run_le .s0 (FGWord.reduce u)
  have h2 := length_run_le .s0 (FGWord.inv (FGWord.reduce u))
  have h3 : (FGWord.reduce u).length ≤ u.length := FGWord.norm_le_length u
  rw [FGWord.length_inv] at h2
  unfold occ
  omega

theorem reduce_inv (u : FW) : FGWord.reduce (FGWord.inv u) = FGWord.inv (FGWord.reduce u) := by
  rw [FGWord.reduce_eq_stk, FGWord.reduce_eq_stk, FGWord.stk_inv]
  simp [FGWord.inv]

/-- Inverting a word negates `Psi`. -/
theorem psi_reduce_inv (u : FW) (ω : Nat → Int) :
    Psi (FGWord.reduce (FGWord.inv u)) ω = - Psi (FGWord.reduce u) ω := by
  rw [reduce_inv]
  unfold Psi
  rw [FGWord.inv_inv]
  omega

/-! ### Synchronisation of the automaton -/

theorem run_append (q : St) (x y : FW) :
    run q (x ++ y) = run q x ++ run (after q x) y := by
  induction x generalizing q with
  | nil => rfl
  | cons a x ih =>
    rw [List.cons_append, run_cons, run_cons, ih, after, List.append_assoc]

theorem sync_s2 (n : Nat) (y : FW) :
    ∃ pre : List Nat, pre.length ≤ 1 ∧ run (.s2 n) y = pre ++ run (.s1 0) y := by
  cases y with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons x y =>
    obtain ⟨p, s⟩ := x
    cases p <;> cases s
    · exact ⟨[], by simp, by simp [run_cons, step]⟩
    · exact ⟨[], by simp, by simp [run_cons, step]⟩
    · exact ⟨[], by simp, by simp [run_cons, step]⟩
    · exact ⟨[n], by simp, by simp [run_cons, step]⟩

theorem sync (y : FW) : ∀ q : St,
    ∃ pre : List Nat, pre.length ≤ 1 ∧ run q y = pre ++ run .s0 y := by
  induction y with
  | nil => intro q; exact ⟨[], by simp, rfl⟩
  | cons x y ih =>
    intro q
    obtain ⟨p, s⟩ := x
    cases q with
    | s0 => exact ⟨[], by simp, rfl⟩
    | s1 n =>
      cases p <;> cases s
      · exact ⟨[], by simp, by simp [run_cons, step]⟩
      · obtain ⟨pre, hl, e⟩ := ih (.s1 (n + 1))
        exact ⟨pre, hl, by simpa [run_cons, step] using e⟩
      · exact ⟨[], by simp, by simp [run_cons, step]⟩
      · cases n with
        | zero => exact ⟨[], by simp, by simp [run_cons, step]⟩
        | succ n =>
          obtain ⟨pre, hl, e⟩ := sync_s2 (n + 1) y
          exact ⟨pre, hl, by simpa [run_cons, step] using e⟩
    | s2 n =>
      cases p <;> cases s
      · exact ⟨[], by simp, by simp [run_cons, step]⟩
      · obtain ⟨pre, hl, e⟩ := ih (.s1 1)
        exact ⟨pre, hl, by simpa [run_cons, step] using e⟩
      · exact ⟨[], by simp, by simp [run_cons, step]⟩
      · exact ⟨[n], by simp, by simp [run_cons, step]⟩

theorem occ_append (x y : FW) :
    ∃ pre : List Nat, pre.length ≤ 1 ∧ occ (x ++ y) = occ x ++ pre ++ occ y := by
  obtain ⟨pre, hl, e⟩ := sync y (after .s0 x)
  refine ⟨pre, hl, ?_⟩
  unfold occ
  rw [run_append, e, List.append_assoc]

theorem ev_occ_append (x y : FW) :
    ∃ pre : List Nat, pre.length ≤ 1 ∧
      ∀ ω, ev (occ (x ++ y)) ω = ev (occ x) ω + ev pre ω + ev (occ y) ω := by
  obtain ⟨pre, hl, e⟩ := occ_append x y
  exact ⟨pre, hl, fun ω => by rw [e, ev_append, ev_append]⟩

/-! ### The shape of a reduced product -/

theorem take_cl (s : FW) : ∀ w : FW,
    w.take (FGWord.cl s w) = (s.take (FGWord.cl s w)).map FGWord.flip := by
  induction s with
  | nil => intro w; simp [FGWord.cl_nil_left]
  | cons y s ih =>
    intro w
    cases w with
    | nil => simp [FGWord.cl_nil_right]
    | cons x w =>
      rw [FGWord.cl_cons_cons]
      by_cases hc : y.1 = x.1 ∧ y.2 = !x.2
      · rw [ite_eq_left hc]
        simp only [List.take_succ_cons, List.map_cons, ← ih w]
        congr 1
        obtain ⟨x1, x2⟩ := x
        obtain ⟨y1, y2⟩ := y
        simp only at hc
        simp [FGWord.flip, hc.1, hc.2]
      · rw [ite_eq_right hc]
        simp

theorem reduce_append_split (u v : FW) :
    ∃ U1 S V2 : FW, FGWord.reduce u = U1 ++ S ∧ FGWord.reduce v = FGWord.inv S ++ V2 ∧
      FGWord.reduce (u ++ v) = U1 ++ V2 := by
  obtain ⟨k, hk⟩ : ∃ k, k = FGWord.cl (FGWord.stk u) (FGWord.reduce v) := ⟨_, rfl⟩
  refine ⟨((FGWord.stk u).drop k).reverse, ((FGWord.stk u).take k).reverse,
    (FGWord.reduce v).drop k, ?_, ?_, ?_⟩
  · rw [FGWord.reduce_eq_stk, ← List.reverse_append, List.take_append_drop]
  · have h := take_cl (FGWord.stk u) (FGWord.reduce v)
    rw [← hk] at h
    have e : FGWord.inv ((FGWord.stk u).take k).reverse
        = ((FGWord.stk u).take k).map FGWord.flip := by
      simp [FGWord.inv]
    rw [e, ← h, List.take_append_drop]
  · have hv : FGWord.Red (FGWord.reduce v) := FGWord.red_reverse (FGWord.red_stk v)
    rw [FGWord.reduce_eq_stk (u ++ v), FGWord.stk_append,
      FGWord.foldl_stk_reverse (FGWord.red_stk u) v, ← FGWord.reduce_eq_stk v,
      FGWord.foldl_cl (FGWord.reduce v) hv (FGWord.stk u) (FGWord.red_stk u), ← hk]
    simp

/-! ### The quasimorphism property -/

theorem psi_split (U1 S V2 : FW) :
    Short 6 (fun ω => Psi (U1 ++ V2) ω - Psi (U1 ++ S) ω - Psi (FGWord.inv S ++ V2) ω) := by
  obtain ⟨p1, l1, e1⟩ := ev_occ_append U1 V2
  obtain ⟨p2, l2, e2⟩ := ev_occ_append (FGWord.inv V2) (FGWord.inv U1)
  obtain ⟨p3, l3, e3⟩ := ev_occ_append U1 S
  obtain ⟨p4, l4, e4⟩ := ev_occ_append (FGWord.inv S) (FGWord.inv U1)
  obtain ⟨p5, l5, e5⟩ := ev_occ_append (FGWord.inv S) V2
  obtain ⟨p6, l6, e6⟩ := ev_occ_append (FGWord.inv V2) S
  refine ⟨p1 ++ p4 ++ p6, p2 ++ p3 ++ p5, ?_, ?_⟩
  · simp only [List.length_append]; omega
  · intro ω
    show Psi (U1 ++ V2) ω - Psi (U1 ++ S) ω - Psi (FGWord.inv S ++ V2) ω = _
    unfold Psi
    rw [FGWord.inv_append U1 V2, FGWord.inv_append U1 S, FGWord.inv_append (FGWord.inv S) V2,
      FGWord.inv_inv, e1, e2, e3, e4, e5, e6, ev_append, ev_append, ev_append, ev_append]
    omega

/-- The quasimorphism property: `Psi` of a product differs from the sum by a short
    functional. -/
theorem psi_reduce_append (u v : FW) :
    Short 6 (fun ω => Psi (FGWord.reduce (u ++ v)) ω
      - Psi (FGWord.reduce u) ω - Psi (FGWord.reduce v) ω) := by
  obtain ⟨U1, S, V2, hu, hv, huv⟩ := reduce_append_split u v
  rw [hu, hv, huv]
  exact psi_split U1 S V2

end F2xZ
