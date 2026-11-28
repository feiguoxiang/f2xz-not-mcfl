/-
  From a context whose filling with two different tuples gives freely trivial words to a
  bound on the `Psi`-increments over the holes.
-/
import F2xZ.Brooks
import F2xZ.Context

namespace F2xZ

/-! ### Small facts about `proj`, `reduce` and `Psi` -/

theorem tele_proj_append (u v : List Sym) : proj (u ++ v) = proj u ++ proj v := by
  simp [proj, List.filterMap_append]

theorem tele_length_proj_le (u : List Sym) : (proj u).length ≤ u.length :=
  List.length_filterMap_le _ _

theorem tele_reduce_congr {u v : FW} (h : FGWord.stk u = FGWord.stk v) :
    FGWord.reduce u = FGWord.reduce v :=
  FGWord.reduce_eq_iff.2 h

theorem tele_psi_nil (ω : Nat → Int) : Psi [] ω = 0 := by
  simp [Psi, occ, run, ev, FGWord.inv]

/-- Three applications of the quasimorphism property and one inversion. -/
theorem tele_psi_three (E a h c : FW) :
    Short (18 + 2 * h.length)
      (fun ω => Psi (FGWord.reduce (((E ++ a) ++ h) ++ FGWord.inv c)) ω
        - Psi (FGWord.reduce E) ω - Psi (FGWord.reduce a) ω + Psi (FGWord.reduce c) ω) := by
  have s1 := psi_reduce_append ((E ++ a) ++ h) (FGWord.inv c)
  have s2 := psi_reduce_append (E ++ a) h
  have s3 := psi_reduce_append E a
  have s4 := psi_short h
  refine ((((s1.add s2).add s3).add s4).mono (K' := 18 + 2 * h.length) (by omega)).congr ?_
  intro ω
  have := psi_reduce_inv c ω
  omega

/-! ### The cuts of a context -/

/-- The sum of the `Psi`-increments over a list of cuts. -/
def cutSum (cuts : List (List Sym × List Sym)) : Fn := fun ω =>
  (cuts.map (fun pu =>
    Psi (FGWord.reduce (proj (pu.1 ++ pu.2))) ω - Psi (FGWord.reduce (proj pu.1)) ω)).sum

/-- The cuts of the filling of `c` with `tup`, read after the prefix `p`: for every hole
    the prefix before it and its content. -/
def cutsOf (tup : List (List Sym)) : List Sym → List CAtom → List (List Sym × List Sym)
  | _, [] => []
  | p, .lit s :: c => cutsOf tup (p ++ [s]) c
  | p, .hole j :: c => (p, tup.getD j []) :: cutsOf tup (p ++ tup.getD j []) c

theorem cutsOf_snd (tup : List (List Sym)) : ∀ (c : List CAtom) (p : List Sym),
    (cutsOf tup p c).map (fun pu => pu.2) = (holes c).map (fun j => tup.getD j []) := by
  intro c
  induction c with
  | nil => intro p; rfl
  | cons x c ih =>
    intro p
    cases x with
    | lit s => exact ih _
    | hole j =>
      show tup.getD j [] :: (cutsOf tup (p ++ tup.getD j []) c).map (fun pu => pu.2) = _
      rw [ih]; rfl

theorem cutsOf_prefix (tup : List (List Sym)) : ∀ (c : List CAtom) (p : List Sym),
    ∀ pu ∈ cutsOf tup p c, (pu.1 ++ pu.2) <+: p ++ fill tup c := by
  intro c
  induction c with
  | nil => intro p pu h; cases h
  | cons x c ih =>
    intro p pu h
    cases x with
    | lit s =>
      have := ih (p ++ [s]) pu h
      have e : p ++ fill tup (CAtom.lit s :: c) = (p ++ [s]) ++ fill tup c := by
        simp [fill]
      rw [e]; exact this
    | hole j =>
      have e : p ++ fill tup (CAtom.hole j :: c) = (p ++ tup.getD j []) ++ fill tup c := by
        simp [fill]
      rw [e]
      rcases List.mem_cons.1 h with h | h
      · subst h
        exact List.prefix_append _ _
      · exact ih _ pu h

/-- The telescoping step, for the part `c` of the context that is still to be read. -/
theorem tele_aux (tup tup' : List (List Sym)) : ∀ (c : List CAtom) (p p' : List Sym),
    Short (18 * (holes c).length + 2 * ((holes c).map (fun j => (tup'.getD j []).length)).sum)
      (fun ω =>
        Psi (FGWord.reduce (proj (p' ++ fill tup' c) ++ FGWord.inv (proj (p ++ fill tup c)))) ω
          - Psi (FGWord.reduce (proj p' ++ FGWord.inv (proj p))) ω
          + cutSum (cutsOf tup p c) ω) := by
  intro c
  induction c with
  | nil =>
    intro p p'
    refine Short.zero.congr ?_
    intro ω
    simp [fill, cutsOf, cutSum]
  | cons x c ih =>
    intro p p'
    cases x with
    | lit s =>
      have h := ih (p ++ [s]) (p' ++ [s])
      have e : FGWord.reduce (proj (p' ++ [s]) ++ FGWord.inv (proj (p ++ [s])))
          = FGWord.reduce (proj p' ++ FGWord.inv (proj p)) := by
        apply tele_reduce_congr
        rw [tele_proj_append, tele_proj_append, FGWord.inv_append, List.append_assoc]
        exact FGWord.stk_cancel_inv_right _ _ _
      have e1 : p' ++ fill tup' (CAtom.lit s :: c) = (p' ++ [s]) ++ fill tup' c := by
        simp [fill]
      have e2 : p ++ fill tup (CAtom.lit s :: c) = (p ++ [s]) ++ fill tup c := by
        simp [fill]
      rw [e] at h
      rw [e1, e2]
      exact h
    | hole j =>
      have h := ih (p ++ tup.getD j []) (p' ++ tup'.getD j [])
      have e1 : p' ++ fill tup' (CAtom.hole j :: c) = (p' ++ tup'.getD j []) ++ fill tup' c := by
        simp [fill]
      have e2 : p ++ fill tup (CAtom.hole j :: c) = (p ++ tup.getD j []) ++ fill tup c := by
        simp [fill]
      rw [e1, e2]
      -- the step over the hole
      have h3 := tele_psi_three (proj p' ++ FGWord.inv (proj p)) (proj p) (proj (tup'.getD j []))
        (proj (p ++ tup.getD j []))
      have e : FGWord.reduce (proj (p' ++ tup'.getD j []) ++ FGWord.inv (proj (p ++ tup.getD j [])))
          = FGWord.reduce ((((proj p' ++ FGWord.inv (proj p)) ++ proj p) ++ proj (tup'.getD j []))
              ++ FGWord.inv (proj (p ++ tup.getD j []))) := by
        apply tele_reduce_congr
        rw [tele_proj_append p']
        refine FGWord.stk_congr (FGWord.stk_congr ?_ rfl) rfl
        have := FGWord.stk_cancel_inv_left (proj p') (proj p) []
        simp only [List.append_nil] at this
        rw [List.append_assoc]
        exact this.symm
      rw [← e] at h3
      have hlen := tele_length_proj_le (tup'.getD j [])
      refine ((h.add h3).mono (K' := 18 * (holes (CAtom.hole j :: c)).length
        + 2 * ((holes (CAtom.hole j :: c)).map (fun j => (tup'.getD j []).length)).sum) ?_).congr ?_
      · simp only [holes, List.length_cons, List.map_cons, List.sum_cons]
        omega
      · intro ω
        simp only [cutsOf, cutSum, List.map_cons, List.sum_cons]
        omega

/-! ### Sums over a permutation of `List.range m` -/

theorem tele_map_getD_range (tup : List (List Sym)) :
    (List.range tup.length).map (fun j => tup.getD j []) = tup := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [h2]

theorem tele_sum_holes {m : Nat} (ctx : List CAtom) (tup : List (List Sym))
    (hperm : (holes ctx).Perm (List.range m)) (hl : tup.length = m) (f : List Sym → Nat) :
    ((holes ctx).map (fun j => f (tup.getD j []))).sum = (tup.map f).sum := by
  subst hl
  rw [(hperm.map _).sum_nat]
  have : (List.range tup.length).map (fun j => f (tup.getD j []))
      = ((List.range tup.length).map (fun j => tup.getD j [])).map f := by
    rw [List.map_map]; rfl
  rw [this, tele_map_getD_range]

/-- Let `ctx` be a context with one hole for each of `m` components, and let `tup`, `tup'`
    be two tuples whose fillings are freely trivial.  Then the holes of the filling with
    `tup` are described by pairs `(p, u)` (prefix before the hole, content of the hole),
    and the sum of the increments of `Psi` over the holes is a short functional, with
    length bounded in terms of `m` and the size of `tup'`. -/
theorem telescope (ctx : List CAtom) (m : Nat) (tup tup' : List (List Sym))
    (hperm : (holes ctx).Perm (List.range m)) (hl : tup.length = m) (hl' : tup'.length = m)
    (h1 : FGWord.stk (proj (fill tup ctx)) = [])
    (h2 : FGWord.stk (proj (fill tup' ctx)) = []) :
    ∃ cuts : List (List Sym × List Sym),
      cuts.length = m ∧
      (∀ pu ∈ cuts, (pu.1 ++ pu.2) <+: fill tup ctx) ∧
      (∀ x : Sym, (cuts.map (fun pu => pu.2.count x)).sum = cnt x tup) ∧
      Short (18 * m + 2 * (tup'.map List.length).sum)
        (fun ω => (cuts.map (fun pu =>
          Psi (FGWord.reduce (proj (pu.1 ++ pu.2))) ω
            - Psi (FGWord.reduce (proj pu.1)) ω)).sum) := by
  have hsnd := cutsOf_snd tup ctx []
  refine ⟨cutsOf tup [] ctx, ?_, ?_, ?_, ?_⟩
  · have := congrArg List.length hsnd
    simp only [List.length_map] at this
    rw [this, hperm.length_eq, List.length_range]
  · intro pu h
    have := cutsOf_prefix tup ctx [] pu h
    simpa using this
  · intro x
    have e : (cutsOf tup [] ctx).map (fun pu => pu.2.count x)
        = ((cutsOf tup [] ctx).map (fun pu => pu.2)).map (List.count x) := by
      rw [List.map_map]; rfl
    rw [e, hsnd, List.map_map]
    exact tele_sum_holes ctx tup hperm hl (List.count x)
  · have h := tele_aux tup tup' ctx [] []
    have hK : 18 * (holes ctx).length
        + 2 * ((holes ctx).map (fun j => (tup'.getD j []).length)).sum
        = 18 * m + 2 * (tup'.map List.length).sum := by
      rw [tele_sum_holes ctx tup' hperm hl' List.length, hperm.length_eq, List.length_range]
    rw [hK] at h
    refine h.congr ?_
    intro ω
    have e0 : FGWord.reduce (proj (fill tup' ctx) ++ FGWord.inv (proj (fill tup ctx))) = [] := by
      have : FGWord.stk (proj (fill tup' ctx) ++ FGWord.inv (proj (fill tup ctx))) = [] := by
        rw [FGWord.stk_append_left, h2, List.reverse_nil, List.nil_append, FGWord.stk_inv, h1]
        rfl
      rw [FGWord.reduce_eq_stk, this]; rfl
    have e3 : FGWord.reduce (proj ([] : List Sym) ++ FGWord.inv (proj [])) = [] := rfl
    simp only [List.nil_append, e0] at e3 ⊢
    rw [e3, tele_psi_nil]
    simp [cutSum]

end F2xZ
