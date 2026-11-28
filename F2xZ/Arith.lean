/-
  The arithmetic at the end of the proof: a short sum of powers of two cannot be close to
  a short sum of powers of three, at the scale `2^d * 3^e`.
-/
namespace F2xZ

/-- Sizes of subtrees of the left witness tree: `0`, or `2^i * 3^e` with `i ≤ d`,
    or `3^j` or `2 * 3^j` with `j < e`. -/
def TVal (d e : Nat) (v : Int) : Prop :=
  v = 0 ∨ (∃ i : Nat, i ≤ d ∧ v = (2 : Int) ^ i * (3 : Int) ^ e) ∨
    (∃ j : Nat, j < e ∧ (v = (3 : Int) ^ j ∨ v = 2 * (3 : Int) ^ j))

/-- Sizes of subtrees of the right witness tree: `0`, or `3^j * 2^d` or `2 * 3^j * 2^d`
    with `j ≤ e`, or `2^i` with `i < d`. -/
def TVal' (d e : Nat) (v : Int) : Prop :=
  v = 0 ∨ (∃ j : Nat, j ≤ e ∧ (v = (3 : Int) ^ j * (2 : Int) ^ d ∨ v = 2 * (3 : Int) ^ j * (2 : Int) ^ d)) ∨
    (∃ i : Nat, i < d ∧ v = (2 : Int) ^ i)

/-- `x` is a sum of at most `K` numbers, each of which satisfies `P` up to sign. -/
def SumOf (K : Nat) (P : Int → Prop) (x : Int) : Prop :=
  ∃ l : List Int, l.length ≤ K ∧ (∀ y ∈ l, P y ∨ P (-y)) ∧ l.sum = x

/-! ### Powers -/

theorem two_pow_pos (n : Nat) : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)

theorem three_pow_pos (n : Nat) : (0 : Int) < 3 ^ n := Int.pow_pos (by decide)

theorem lt_two_pow_int (n : Nat) : (n : Int) < 2 ^ n := by
  have h : ((n : Nat) : Int) < ((2 ^ n : Nat) : Int) := Int.ofNat_lt.mpr Nat.lt_two_pow_self
  rw [Int.natCast_pow] at h
  exact h

theorem two_pow_le_three_pow (n : Nat) : (2 : Int) ^ n ≤ 3 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have := two_pow_pos n
    omega

theorem pow_le_pow {a : Int} (ha : 1 < a) {m n : Nat} (h : m ≤ n) : a ^ m ≤ a ^ n := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact Int.le_of_lt (Int.pow_lt_pow_of_lt ha h)
  · subst h; exact Int.le_refl _

/-- An odd multiple is divisible by `2^U` only if the number itself is. -/
theorem two_pow_dvd_of_three_mul (U : Nat) : ∀ x : Int, (2 : Int) ^ U ∣ 3 * x → (2 : Int) ^ U ∣ x := by
  induction U with
  | zero => intro x _; simp
  | succ U ih =>
    intro x ⟨k, hk⟩
    rw [Int.pow_succ] at hk ⊢
    have h3 : 3 * ((2 : Int) ^ U * k - x) = (2 : Int) ^ U * k := by grind
    obtain ⟨j, hj⟩ := ih ((2 : Int) ^ U * k - x) ⟨k, h3⟩
    refine ⟨j, ?_⟩
    grind

theorem two_pow_dvd_of_three_pow_mul (U V : Nat) :
    ∀ x : Int, (2 : Int) ^ U ∣ 3 ^ V * x → (2 : Int) ^ U ∣ x := by
  induction V with
  | zero => intro x h; simpa using h
  | succ V ih =>
    intro x h
    rw [Int.pow_succ, Int.mul_assoc] at h
    exact two_pow_dvd_of_three_mul U x (ih _ h)

/-! ### Abstract terms -/

/-- What we use about a term `± 2^i`, `i ≤ d`, relative to `P = 2^d`. -/
def PA (P t : Int) : Prop :=
  ∀ U : Nat, P ∣ 2 ^ U * t ∨ (-P ≤ 2 * (2 ^ U * t) ∧ 2 * (2 ^ U * t) ≤ P)

/-- What we use about a term `± 3^j` or `± 2 * 3^j`, `j ≤ e`, relative to `T = 3^e`. -/
def PB (T t : Int) : Prop :=
  ∀ U : Nat, T ∣ 3 ^ U * t ∨ (-(2 * T) ≤ 3 * (3 ^ U * t) ∧ 3 * (3 ^ U * t) ≤ 2 * T)

theorem pa_neg {P t : Int} (h : PA P t) : PA P (-t) := by
  intro U
  rcases h U with h | h
  · left; rw [Int.mul_neg]; exact Int.dvd_neg.mpr h
  · right; rw [Int.mul_neg]; omega

theorem pb_neg {T t : Int} (h : PB T t) : PB T (-t) := by
  intro U
  rcases h U with h | h
  · left; rw [Int.mul_neg]; exact Int.dvd_neg.mpr h
  · right; rw [Int.mul_neg]; omega

theorem pa_pow (d i : Nat) (_hi : i ≤ d) : PA (2 ^ d) (2 ^ i) := by
  intro U
  by_cases h : d ≤ U + i
  · left
    refine ⟨2 ^ (U + i - d), ?_⟩
    rw [← Int.pow_add, ← Int.pow_add]
    congr 1; omega
  · right
    have h1 : (2 : Int) ^ (U + i + 1) ≤ 2 ^ d := pow_le_pow (by decide) (by omega)
    rw [Int.pow_succ, Int.pow_add] at h1
    have h2 : 0 < (2 : Int) ^ U * 2 ^ i := Int.mul_pos (two_pow_pos U) (two_pow_pos i)
    have := two_pow_pos d
    omega

theorem pb_pow (e j : Nat) (_hj : j ≤ e) : PB (3 ^ e) (3 ^ j) ∧ PB (3 ^ e) (2 * 3 ^ j) := by
  have key : ∀ U : Nat, (e ≤ U + j ∧ (3 : Int) ^ U * 3 ^ j = 3 ^ e * 3 ^ (U + j - e)) ∨
      (0 < (3 : Int) ^ U * 3 ^ j ∧ 3 * ((3 : Int) ^ U * 3 ^ j) ≤ 3 ^ e) := by
    intro U
    by_cases h : e ≤ U + j
    · left
      refine ⟨h, ?_⟩
      rw [← Int.pow_add, ← Int.pow_add]
      congr 1; omega
    · right
      have h1 : (3 : Int) ^ (U + j + 1) ≤ 3 ^ e := pow_le_pow (by decide) (by omega)
      rw [Int.pow_succ, Int.pow_add] at h1
      have h2 : 0 < (3 : Int) ^ U * 3 ^ j := Int.mul_pos (three_pow_pos U) (three_pow_pos j)
      exact ⟨h2, by omega⟩
  have hT := three_pow_pos e
  constructor
  · intro U
    rcases key U with ⟨_, h⟩ | ⟨h, h'⟩
    · left; exact ⟨_, h⟩
    · right; omega
  · intro U
    rw [Int.mul_left_comm]
    rcases key U with ⟨_, h⟩ | ⟨h, h'⟩
    · left; exact ⟨2 * 3 ^ (U + j - e), by rw [h, Int.mul_left_comm]⟩
    · right; omega

/-! ### Lists -/

theorem exists_remove {l : List Int} {t : Int} (h : t ∈ l) :
    ∃ l' : List Int, l'.length + 1 = l.length ∧ l'.sum + t = l.sum ∧ ∀ y ∈ l', y ∈ l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨l, by simp, by rw [List.sum_cons]; omega, fun y hy => List.mem_cons_of_mem _ hy⟩
    · obtain ⟨l', h1, h2, h3⟩ := ih h
      refine ⟨a :: l', by simp; omega, by rw [List.sum_cons, List.sum_cons]; omega, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h3 y hy)

theorem dvd_mul_sum (W P : Int) (l : List Int) (h : ∀ t ∈ l, P ∣ W * t) : P ∣ W * l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, Int.mul_add]
    exact Int.dvd_add (h a List.mem_cons_self) (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

/-- Split a list of terms into the multiples of `S` (with cofactor satisfying `R`) and a
    remainder of size at most `S` per term. -/
theorem split_gen (R : Int → Prop) (S : Int) (hS : 0 ≤ S) (l : List Int)
    (h : ∀ y ∈ l, (∃ t, R t ∧ y = t * S) ∨ (-S ≤ y ∧ y ≤ S)) :
    ∃ (lA : List Int) (s : Int), lA.length ≤ l.length ∧ (∀ t ∈ lA, R t) ∧
      l.sum = lA.sum * S + s ∧ -((l.length : Int) * S) ≤ s ∧ s ≤ (l.length : Int) * S := by
  induction l with
  | nil => exact ⟨[], 0, by simp, by simp, by simp, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨lA, s, h1, h2, h3, h4, h5⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hlen : (((a :: l).length : Nat) : Int) * S = (l.length : Int) * S + S := by
      rw [List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]
    rw [hlen, List.sum_cons]
    rcases h a List.mem_cons_self with ⟨t, ht, rfl⟩ | ⟨ha1, ha2⟩
    · refine ⟨t :: lA, s, by simp; omega, ?_, ?_, by omega, by omega⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ht
        · exact h2 y hy
      · rw [List.sum_cons, Int.add_mul]; omega
    · exact ⟨lA, a + s, by simp; omega, h2, by omega, by omega, by omega⟩

/-! ### The core lemma -/

theorem mul_between (a b t : Int) (ha : 0 ≤ a) (hab : a ≤ b) :
    (0 ≤ a * t ∧ a * t ≤ b * t) ∨ (b * t ≤ a * t ∧ a * t ≤ 0) := by
  by_cases ht : 0 ≤ t
  · left
    exact ⟨Int.mul_nonneg ha ht, Int.mul_le_mul_of_nonneg_right hab ht⟩
  · right
    have h1 : 0 ≤ a * (-t) := Int.mul_nonneg ha (by omega)
    have h2 : a * (-t) ≤ b * (-t) := Int.mul_le_mul_of_nonneg_right hab (by omega)
    rw [Int.mul_neg] at h1 h2
    rw [Int.mul_neg] at h2
    omega

theorem perturb (N Q' X δ M : Int) (hQ : 0 ≤ Q')
    (ih : ∀ M', -M' ≤ X - δ → X - δ ≤ M' → N ≤ Q' * M')
    (h1 : -N ≤ 4 * (Q' * δ)) (h2 : 4 * (Q' * δ) ≤ N) (hM1 : -M ≤ X) (hM2 : X ≤ M) :
    N ≤ 2 * (Q' * M) := by
  have hM0 : 0 ≤ M := by omega
  have hQM := Int.mul_nonneg hQ hM0
  by_cases hδ : 0 ≤ δ
  · have := ih (M + δ) (by omega) (by omega)
    rw [Int.mul_add] at this
    omega
  · have := ih (M - δ) (by omega) (by omega)
    rw [Int.mul_sub] at this
    omega

/-- Case (i): all terms are divisible after scaling. -/
theorem core_good (U : Nat) (P T A B c M : Int) (hP : 0 < P) (hT : 0 < T) (hc : 1 ≤ c)
    (hA : P ∣ 2 ^ U * A) (hB : T ∣ 3 ^ U * B)
    (h1 : P ≤ c * A) (h2 : c * A ≤ (c - 1) * P)
    (hM1 : -M ≤ A * T - B * P) (hM2 : A * T - B * P ≤ M) :
    P * T ≤ 2 ^ U * 3 ^ U * M := by
  obtain ⟨A1, hA1⟩ := hA
  obtain ⟨B1, hB1⟩ := hB
  have hW := two_pow_pos U
  have hV := three_pow_pos U
  have hD : (3 : Int) ^ U * A1 - 2 ^ U * B1 ≠ 0 := by
    intro h0
    have hdvd : (2 : Int) ^ U ∣ 3 ^ U * A1 := ⟨B1, by omega⟩
    obtain ⟨A2, hA2⟩ := two_pow_dvd_of_three_pow_mul U U A1 hdvd
    have hAeq : A = P * A2 := by
      apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hW)
      rw [hA1, hA2]; exact Int.mul_left_comm _ _ _
    rw [hAeq] at h1 h2
    have e1 : c * (P * A2) = P * (c * A2) := Int.mul_left_comm _ _ _
    have e2 : (c - 1) * P = P * (c - 1) := Int.mul_comm _ _
    rw [e1] at h1 h2
    rw [e2] at h2
    have g1 : 1 ≤ c * A2 := Int.le_of_mul_le_mul_left (by rw [Int.mul_one]; exact h1) hP
    have g2 : c * A2 ≤ c - 1 := Int.le_of_mul_le_mul_left h2 hP
    by_cases hneg : A2 ≤ 0
    · have := Int.mul_le_mul_of_nonneg_left hneg (show 0 ≤ c by omega)
      rw [Int.mul_zero] at this
      omega
    · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ A2 by omega) (show 0 ≤ c by omega)
      rw [Int.mul_one] at this
      omega
  have key : (2 : Int) ^ U * 3 ^ U * (A * T - B * P) = P * T * (3 ^ U * A1 - 2 ^ U * B1) := by
    grind
  have hN : 0 ≤ P * T := Int.le_of_lt (Int.mul_pos hP hT)
  have hWV : 0 ≤ (2 : Int) ^ U * 3 ^ U := Int.le_of_lt (Int.mul_pos hW hV)
  have b1 := Int.mul_le_mul_of_nonneg_left hM2 hWV
  have b2 := Int.mul_le_mul_of_nonneg_left hM1 hWV
  rw [Int.mul_neg] at b2
  rw [key] at b1 b2
  by_cases hpos : 1 ≤ (3 : Int) ^ U * A1 - 2 ^ U * B1
  · have := Int.mul_le_mul_of_nonneg_left hpos hN
    rw [Int.mul_one] at this
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show (3 : Int) ^ U * A1 - 2 ^ U * B1 ≤ -1 by omega) hN
    rw [Int.mul_neg, Int.mul_one] at this
    omega

/-- Case (ii): a small term of `A` is removed. -/
theorem core_stepA (P T A B t c Q' W M : Int) (hP : 0 < P) (hT : 0 < T) (hc : 1 ≤ c)
    (hQ' : 1 ≤ Q') (hW : 4 * Q' + 2 * c ≤ W)
    (hs1 : -P ≤ 2 * (W * t)) (hs2 : 2 * (W * t) ≤ P)
    (h1 : P ≤ c * A) (h2 : c * A ≤ (c - 1) * P)
    (ih : P ≤ 2 * c * (A - t) → 2 * c * (A - t) ≤ (2 * c - 1) * P →
        ∀ M', -M' ≤ (A - t) * T - B * P → (A - t) * T - B * P ≤ M' → P * T ≤ Q' * M')
    (hM1 : -M ≤ A * T - B * P) (hM2 : A * T - B * P ≤ M) :
    P * T ≤ 2 * (Q' * M) := by
  have m1 := mul_between (2 * c) W t (by omega) (by omega)
  have m2 := mul_between (4 * Q') W t (by omega) (by omega)
  have e1 : 2 * c * (A - t) = 2 * (c * A) - 2 * c * t := by grind
  have e2 : (2 * c - 1) * P = 2 * ((c - 1) * P) + P := by grind
  have e3 : (A - t) * T - B * P = (A * T - B * P) - t * T := by grind
  have ih' := ih (by omega) (by omega)
  rw [e3] at ih'
  have b1 : (2 * (4 * Q' * t)) * T ≤ P * T := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have b2 : (-P) * T ≤ (2 * (4 * Q' * t)) * T := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have e4 : (2 * (4 * Q' * t)) * T = 8 * (Q' * (t * T)) := by grind
  have e5 : (-P) * T = -(P * T) := Int.neg_mul _ _
  rw [e4] at b1 b2
  rw [e5] at b2
  have hN : 0 ≤ P * T := Int.le_of_lt (Int.mul_pos hP hT)
  exact perturb (P * T) Q' (A * T - B * P) (t * T) M (by omega) ih' (by omega) (by omega) hM1 hM2

/-- Case (iii): a small term of `B` is removed. -/
theorem core_stepB (P T A B t c Q' W V M : Int) (hP : 0 < P) (hT : 0 < T) (hc : 1 ≤ c)
    (hQ' : 1 ≤ Q') (hW : 4 * Q' + 2 * c ≤ W) (hWV : W ≤ V)
    (hs1 : -(2 * T) ≤ 3 * (V * t)) (hs2 : 3 * (V * t) ≤ 2 * T)
    (h1 : P ≤ c * A) (h2 : c * A ≤ (c - 1) * P)
    (ih : P ≤ 2 * c * A → 2 * c * A ≤ (2 * c - 1) * P →
        ∀ M', -M' ≤ A * T - (B - t) * P → A * T - (B - t) * P ≤ M' → P * T ≤ Q' * M')
    (hM1 : -M ≤ A * T - B * P) (hM2 : A * T - B * P ≤ M) :
    P * T ≤ 2 * (Q' * M) := by
  have m2 := mul_between (4 * Q') V t (by omega) (by omega)
  have e1 : 2 * c * A = 2 * (c * A) := Int.mul_assoc _ _ _
  have e2 : (2 * c - 1) * P = 2 * ((c - 1) * P) + P := by grind
  have e3 : A * T - (B - t) * P = (A * T - B * P) - (-(t * P)) := by grind
  have ih' := ih (by omega) (by omega)
  rw [e3] at ih'
  have b1 : (4 * Q' * t) * P ≤ T * P := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have b2 : (-T) * P ≤ (4 * Q' * t) * P := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have e4 : (4 * Q' * t) * P = -(4 * (Q' * (-(t * P)))) := by grind
  have e5 : (-T) * P = -(P * T) := by grind
  have e6 : T * P = P * T := Int.mul_comm _ _
  rw [e4] at b1 b2
  rw [e5] at b2
  rw [e6] at b1
  exact perturb (P * T) Q' (A * T - B * P) (-(t * P)) M (by omega) ih' (by omega) (by omega) hM1 hM2

theorem core (n : Nat) : ∀ c : Int, 1 ≤ c → ∃ Q : Int, 1 ≤ Q ∧ ∀ (P T : Int), 0 < P → 0 < T →
    ∀ lA lB : List Int, lA.length + lB.length ≤ n →
      (∀ t ∈ lA, PA P t) → (∀ t ∈ lB, PB T t) →
      P ≤ c * lA.sum → c * lA.sum ≤ (c - 1) * P →
      ∀ M : Int, -M ≤ lA.sum * T - lB.sum * P → lA.sum * T - lB.sum * P ≤ M →
        P * T ≤ Q * M := by
  induction n with
  | zero =>
    intro c hc
    refine ⟨1, by decide, ?_⟩
    intro P T hP hT lA lB hlen _ _ h1 _ M _ _
    have : lA = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp at h1
    omega
  | succ n ih =>
    intro c hc
    obtain ⟨Q', hQ', ihQ⟩ := ih (2 * c) (by omega)
    obtain ⟨U, hU⟩ : ∃ U : Nat, 4 * Q' + 2 * c ≤ (2 : Int) ^ U :=
      ⟨(4 * Q' + 2 * c).toNat, by have := lt_two_pow_int (4 * Q' + 2 * c).toNat; omega⟩
    have hW := two_pow_pos U
    have hV := three_pow_pos U
    have hWV := two_pow_le_three_pow U
    have hWVpos := Int.mul_pos hW hV
    refine ⟨2 ^ U * 3 ^ U + 2 * Q', by omega, ?_⟩
    intro P T hP hT lA lB hlen hPA hPB h1 h2 M hM1 hM2
    have hM0 : 0 ≤ M := by omega
    have hQM : 0 ≤ Q' * M := Int.mul_nonneg (by omega) hM0
    have hWVM : 0 ≤ (2 : Int) ^ U * 3 ^ U * M := Int.mul_nonneg (by omega) hM0
    rw [Int.add_mul, Int.mul_assoc 2 Q' M]
    by_cases hA : ∀ t ∈ lA, P ∣ 2 ^ U * t
    · by_cases hB : ∀ t ∈ lB, T ∣ 3 ^ U * t
      · have := core_good U P T lA.sum lB.sum c M hP hT hc (dvd_mul_sum _ _ _ hA)
          (dvd_mul_sum _ _ _ hB) h1 h2 hM1 hM2
        omega
      · obtain ⟨t, ht⟩ := Classical.not_forall.mp hB
        obtain ⟨htm, htd⟩ := Classical.not_imp.mp ht
        have hs := (hPB t htm U).resolve_left htd
        obtain ⟨lB', hl1, hl2, hl3⟩ := exists_remove htm
        have e : lB'.sum = lB.sum - t := by omega
        have ih' := ihQ P T hP hT lA lB' (by omega) hPA (fun y hy => hPB y (hl3 y hy))
        rw [e] at ih'
        have := core_stepB P T lA.sum lB.sum t c Q' (2 ^ U) (3 ^ U) M hP hT hc hQ' hU hWV
          hs.1 hs.2 h1 h2 ih' hM1 hM2
        omega
    · obtain ⟨t, ht⟩ := Classical.not_forall.mp hA
      obtain ⟨htm, htd⟩ := Classical.not_imp.mp ht
      have hs := (hPA t htm U).resolve_left htd
      obtain ⟨lA', hl1, hl2, hl3⟩ := exists_remove htm
      have e : lA'.sum = lA.sum - t := by omega
      have ih' := ihQ P T hP hT lA' lB (by omega) (fun y hy => hPA y (hl3 y hy)) hPB
      rw [e] at ih'
      have := core_stepA P T lA.sum lB.sum t c Q' (2 ^ U) M hP hT hc hQ' hU
        hs.1 hs.2 h1 h2 ih' hM1 hM2
      omega

/-! ### Splitting the two sums -/

theorem tval_split (d e : Nat) (v : Int) (h : TVal d e v) :
    (∃ t, PA (2 ^ d) t ∧ v = t * 3 ^ e) ∨ (-(3 : Int) ^ e ≤ v ∧ v ≤ 3 ^ e) := by
  have hT := three_pow_pos e
  rcases h with rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, h⟩
  · right; omega
  · left; exact ⟨_, pa_pow d i hi, rfl⟩
  · right
    have h1 : (3 : Int) ^ (j + 1) ≤ 3 ^ e := pow_le_pow (by decide) (by omega)
    rw [Int.pow_succ] at h1
    have := three_pow_pos j
    rcases h with rfl | rfl <;> omega

theorem tval_split' (d e : Nat) (y : Int) (h : TVal d e y ∨ TVal d e (-y)) :
    (∃ t, PA (2 ^ d) t ∧ y = t * 3 ^ e) ∨ (-(3 : Int) ^ e ≤ y ∧ y ≤ 3 ^ e) := by
  rcases h with h | h
  · exact tval_split d e y h
  · rcases tval_split d e (-y) h with ⟨t, ht, hy⟩ | h
    · left
      refine ⟨-t, pa_neg ht, ?_⟩
      rw [Int.neg_mul]; omega
    · right; omega

theorem tval'_split (d e : Nat) (v : Int) (h : TVal' d e v) :
    (∃ t, PB (3 ^ e) t ∧ v = t * 2 ^ d) ∨ (-(2 : Int) ^ d ≤ v ∧ v ≤ 2 ^ d) := by
  have hP := two_pow_pos d
  rcases h with rfl | ⟨j, hj, h⟩ | ⟨i, hi, rfl⟩
  · right; omega
  · left
    rcases h with rfl | rfl
    · exact ⟨_, (pb_pow e j hj).1, rfl⟩
    · exact ⟨_, (pb_pow e j hj).2, rfl⟩
  · right
    have h1 : (2 : Int) ^ i ≤ 2 ^ d := pow_le_pow (by decide) (by omega)
    have := two_pow_pos i
    omega

theorem tval'_split' (d e : Nat) (y : Int) (h : TVal' d e y ∨ TVal' d e (-y)) :
    (∃ t, PB (3 ^ e) t ∧ y = t * 2 ^ d) ∨ (-(2 : Int) ^ d ≤ y ∧ y ≤ 2 ^ d) := by
  rcases h with h | h
  · exact tval'_split d e y h
  · rcases tval'_split d e (-y) h with ⟨t, ht, hy⟩ | h
    · left
      refine ⟨-t, pb_neg ht, ?_⟩
      rw [Int.neg_mul]; omega
    · right; omega

/-! ### The conclusion -/

theorem step3 (P T A s c K ℓ : Int) (hP : 0 < P) (hT : 0 < T) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hℓ : ℓ = A * T + s) (hs1 : -(K * T) ≤ s) (hs2 : s ≤ K * T)
    (hbig : 12 * (K * (c + 1)) ≤ P)
    (h1 : P * T ≤ c * ℓ) (h2 : 3 * ℓ ≤ 2 * (P * T)) :
    P ≤ (2 * c + 4) * A ∧ (2 * c + 4) * A ≤ (2 * c + 4 - 1) * P := by
  subst hℓ
  have hKc : 0 ≤ K * c := Int.mul_nonneg hK hc
  have e0 : K * (c + 1) = K * c + K := by rw [Int.mul_add, Int.mul_one]
  rw [e0] at hbig
  -- (a) P ≤ c * A + K * c
  have a1 := Int.mul_le_mul_of_nonneg_left hs2 hc
  have a2 : c * (A * T + s) = c * A * T + c * s := by grind
  have a3 : c * (K * T) = K * c * T := by grind
  have a4 : P * T ≤ (c * A + K * c) * T := by rw [Int.add_mul]; omega
  have ha : P ≤ c * A + K * c := Int.le_of_mul_le_mul_right a4 hT
  -- (b) 3 * A ≤ 2 * P + 3 * K
  have b1 : 3 * A * T = 3 * (A * T) := Int.mul_assoc _ _ _
  have b2 : (2 * P + 3 * K) * T = 2 * (P * T) + 3 * (K * T) := by grind
  have b3 : 3 * A * T ≤ (2 * P + 3 * K) * T := by omega
  have hb : 3 * A ≤ 2 * P + 3 * K := Int.le_of_mul_le_mul_right b3 hT
  -- consequences
  have hA : 0 < A := by
    by_cases hneg : A ≤ 0
    · have := Int.mul_le_mul_of_nonneg_left hneg hc
      rw [Int.mul_zero] at this
      omega
    · omega
  have c1 := Int.mul_le_mul_of_nonneg_left hb hc
  have c2 : c * (3 * A) = 3 * (c * A) := by grind
  have c3 : c * (2 * P + 3 * K) = 2 * (c * P) + 3 * (K * c) := by grind
  have c4 := Int.mul_le_mul_of_nonneg_left (show 12 * K ≤ P by omega) hc
  have c5 : c * (12 * K) = 12 * (K * c) := by grind
  have c6 : 0 ≤ c * P := Int.mul_nonneg hc (by omega)
  have e1 : (2 * c + 4) * A = 2 * (c * A) + 4 * A := by grind
  have e2 : (2 * c + 4 - 1) * P = 2 * (c * P) + 3 * P := by grind
  rw [e1, e2]
  constructor <;> omega

theorem final_contra (P T Q K C : Int) (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hP : 3 * (Q * (K + C + 1)) < P) (hT : 3 * (Q * (K + C + 1)) < T)
    (h : P * T ≤ Q * (C + K * T + K * P)) : False := by
  have hR : 0 ≤ Q * (K + C + 1) := Int.mul_nonneg hQ (by omega)
  have hT1 : 1 ≤ T := by omega
  have hP0 : 0 ≤ P := by omega
  have a1 := Int.mul_le_mul_of_nonneg_left hT1 hC
  rw [Int.mul_one] at a1
  have a2 : 0 ≤ C * P := Int.mul_nonneg hC hP0
  have a3 : (K + C + 1) * (T + P) = K * T + K * P + C * T + C * P + T + P := by grind
  have a4 : C + K * T + K * P ≤ (K + C + 1) * (T + P) := by omega
  have a5 := Int.mul_le_mul_of_nonneg_left a4 hQ
  have a6 : Q * ((K + C + 1) * (T + P)) = Q * (K + C + 1) * T + Q * (K + C + 1) * P := by grind
  have b1 := Int.mul_le_mul_of_nonneg_right (show 3 * (Q * (K + C + 1)) + 1 ≤ P by omega)
    (show 0 ≤ T by omega)
  have b2 := Int.mul_le_mul_of_nonneg_left (show 3 * (Q * (K + C + 1)) + 1 ≤ T by omega) hP0
  have b3 : (3 * (Q * (K + C + 1)) + 1) * T = 3 * (Q * (K + C + 1) * T) + T := by grind
  have b4 : P * (3 * (Q * (K + C + 1)) + 1) = 3 * (Q * (K + C + 1) * P) + P := by grind
  have b5 : 0 ≤ Q * (K + C + 1) * T := Int.mul_nonneg hR (by omega)
  omega

/-- For `d` and `e` large there are no `ℓ`, `ρ` which are short sums of the two kinds,
    differ by at most `C`, and with `ℓ` between a fixed fraction and two thirds of
    `2^d * 3^e`. -/
theorem arith_final (K c C : Nat) :
    ∃ D0 : Nat, ∀ d e : Nat, D0 ≤ d → D0 ≤ e → ∀ ℓ ρ : Int,
      SumOf K (TVal d e) ℓ → SumOf K (TVal' d e) ρ →
      ℓ - ρ ≤ C → ρ - ℓ ≤ C →
      (2 : Int) ^ d * (3 : Int) ^ e ≤ c * ℓ →
      3 * ℓ ≤ 2 * ((2 : Int) ^ d * (3 : Int) ^ e) → False := by
  obtain ⟨Q, hQ, hcore⟩ := core (2 * K) (2 * (c : Int) + 4) (by omega)
  have hR : 0 ≤ Q * ((K : Int) + C + 1) := Int.mul_nonneg (by omega) (by omega)
  have hKc : 0 ≤ (K : Int) * ((c : Int) + 1) := Int.mul_nonneg (by omega) (by omega)
  refine ⟨(12 * ((K : Int) * ((c : Int) + 1)) + 3 * (Q * ((K : Int) + C + 1))).toNat, ?_⟩
  intro d e hd he ℓ ρ hℓ hρ hC1 hC2 h1 h2
  obtain ⟨l, hlen, hl, hsum⟩ := hℓ
  obtain ⟨r, hrlen, hr, hrsum⟩ := hρ
  have hP := two_pow_pos d
  have hT := three_pow_pos e
  obtain ⟨lA, s, hA1, hA2, hA3, hA4, hA5⟩ :=
    split_gen (PA (2 ^ d)) (3 ^ e) (Int.le_of_lt hT) l (fun y hy => tval_split' d e y (hl y hy))
  obtain ⟨lB, s', hB1, hB2, hB3, hB4, hB5⟩ :=
    split_gen (PB (3 ^ e)) (2 ^ d) (Int.le_of_lt hP) r (fun y hy => tval'_split' d e y (hr y hy))
  have hdP := lt_two_pow_int d
  have heT : (e : Int) < 3 ^ e := Int.lt_of_lt_of_le (lt_two_pow_int e) (two_pow_le_three_pow e)
  generalize (2 : Int) ^ d = P at *
  generalize (3 : Int) ^ e = T at *
  rw [hsum] at hA3
  rw [hrsum] at hB3
  have l1 : (l.length : Int) * T ≤ (K : Int) * T :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have l2 : (r.length : Int) * P ≤ (K : Int) * P :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hc' := step3 P T lA.sum s c K ℓ hP hT (by omega) (by omega) hA3 (by omega) (by omega)
    (by omega) h1 h2
  have := hcore P T hP hT lA lB (by omega) hA2 hB2 hc'.1 hc'.2
    ((C : Int) + K * T + K * P) (by omega) (by omega)
  exact final_contra P T Q K C (by omega) (by omega) (by omega) (by omega) (by omega) this

end F2xZ
