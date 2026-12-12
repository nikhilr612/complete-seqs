def hello := "world"

def RepresentableBySeq (a : Nat -> Nat) (m : Nat) : Prop :=
  ∃ (indices : List Nat), indices.Nodup ∧ (indices.map a).sum = m

def SumComplete (a : Nat -> Nat) : Prop :=
  ∀ (m : Nat), RepresentableBySeq a m

theorem ZeroAlwaysRepresentable : ∀ (a : Nat -> Nat), RepresentableBySeq a 0 := by
  intro a
  let indices: List Nat := []
  have nodoubleuse : indices.Nodup := List.nodup_nil
  have sumzero : (indices.map a).sum = 0 := List.sum_nil
  exact ⟨indices, nodoubleuse, sumzero⟩

-- #check @List.pairwise_singleton
-- #check @List.sum_singleton

example (a : Nat → Nat) (i : Nat) : RepresentableBySeq a (a i) := by
  let indices: List Nat := [i]
  have nodoubleuse : indices.Nodup := List.pairwise_singleton (· ≠ ·) i
  have sumone : (indices.map a).sum = a i := List.sum_singleton
  exact ⟨indices, nodoubleuse, sumone⟩

def GreedySumComplete (a : Nat → Nat) : Prop :=
  ∀ n > 0, ∃ (m : Nat), (a m) ≤ n ∧ n < 2 * (a m)

-- this kind of sequence always contains a 1
example (a : Nat → Nat) (h_greedy_property : GreedySumComplete a) :
  ∃ (m : Nat), a m = 1 := by
  have unity_is_bounded : ∃ (m : Nat), a m ≤ 1 ∧ 1 < 2 * (a m) := h_greedy_property 1 (Nat.zero_lt_one)
  obtain ⟨m, h_upper_bound, h_lower_bound⟩ := unity_is_bounded
  have h_atleast_unity: 1 ≤ a m := by omega
  exact ⟨m, Nat.le_antisymm h_upper_bound h_atleast_unity⟩

-- each term picked out by a list of indices is at most their sum
theorem TermLeSum (a : Nat → Nat) (l : List Nat) : ∀ i ∈ l, a i ≤ (l.map a).sum := by
  induction l with
  | nil => grind
  | cons x xs ih => grind

theorem GreedySumCompleteImpliesSumComplete (a : Nat → Nat) :
    GreedySumComplete a → SumComplete a := by
    intro h_greedy_property n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases Nat.eq_zero_or_pos n with
      | inl h_zero =>
        rw [h_zero]
        exact ZeroAlwaysRepresentable a
      | inr h_pos =>
          obtain ⟨m, h_le, h_ge⟩ := h_greedy_property n h_pos
          let n' := n - a m
          obtain ⟨indices, nodup, sum⟩ := ih n' (by omega)
          let new_indices: List Nat := m :: indices
          have new_sum : (new_indices.map a).sum = n := by
            rw [List.map_cons, List.sum_cons, sum]
            omega
          have new_nodup : new_indices.Nodup := by
            have terms_are_smaller : ∀ i ∈ indices, a i < a m := by
              intro i hi
              have h_term_le_sum := TermLeSum a indices i hi
              omega
            grind
          exact ⟨new_indices, new_nodup, new_sum⟩

theorem ConsecutiveElementIntervalsCoverIntegersInMonotonicSequences
  (a : Nat → Nat) (h_monotone : ∀ n, a n < a (n + 1)) :
  ∀ n ≥ a 0, ∃ m, a m ≤ n ∧ n < a (m + 1) := by
  intro n h_pos
  obtain ⟨d, rfl⟩ : ∃ d, n = a 0 + d := ⟨n - a 0, by omega⟩
  induction d with
  | zero =>
    simp
    exact ⟨0, by omega, h_monotone 0⟩
  | succ d ih =>
    obtain ⟨m', h_lower, h_upper⟩ := ih (by omega)
    cases Nat.lt_or_ge (a 0 + (d + 1)) (a (m' + 1)) with
    | inl h_lt =>
      have older_m_works : a m' ≤ a 0 + (d + 1) ∧ a 0 + (d + 1) < a (m' + 1) := by
        exact ⟨by omega, h_lt⟩
      exact ⟨m', older_m_works⟩
    | inr h_ge =>
      have next_m'_bounds : a 0 + (d + 1) < a ((m' + 1) + 1) :=
        have spec_monotone := h_monotone (m' + 1)
        by omega
      exact ⟨m' + 1, by omega, next_m'_bounds⟩

-- a sequence starting at 1 that increases, but at most doubles, at each step is sum-complete
theorem IncreasingAtMostDoubleImpliesSumComplete
  (a : Nat → Nat) (h_start : a 0 = 1)
  (h_monotone : ∀ n, a n < a (n + 1))
  (h_at_most_doubles : ∀ n, a (n + 1) ≤ 2 * a n) :
  SumComplete a := by
  apply GreedySumCompleteImpliesSumComplete
  intro n h_pos
  obtain ⟨m, h_lower, h_upper⟩ :=
    ConsecutiveElementIntervalsCoverIntegersInMonotonicSequences a h_monotone n (by omega)
  have h_ge : n < 2 * a m := by
    have h_double := h_at_most_doubles m
    omega
  exact ⟨m, h_lower, h_ge⟩

def fib : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n + 2 => fib (n + 1) + fib n

theorem fib_pos (n : Nat) : 0 < fib n := by
  induction n using fib.induct <;> grind [fib]

theorem fib_lt_succ (n : Nat) : fib n < fib (n + 1) := by
  induction n using fib.induct <;> grind [fib, fib_pos]

theorem fib_le_double (n : Nat) : fib (n + 1) <= 2 * fib n := by
  induction n using fib.induct <;> grind [fib]

theorem fib_sum_complete : SumComplete fib :=
  IncreasingAtMostDoubleImpliesSumComplete fib rfl fib_lt_succ fib_le_double

def powers2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * powers2 n

theorem powers2_pos (n : Nat) : 0 < powers2 n := by
  induction n using powers2.induct <;> grind [powers2]

theorem powers2_lt_succ (n : Nat) : powers2 n < powers2 (n + 1) := by
  induction n using powers2.induct <;> grind [powers2, powers2_pos]

theorem powers2_le_double (n : Nat) : powers2 (n + 1) <= 2 * powers2 n := by
  induction n using powers2.induct <;> grind [powers2]

theorem powers2_sum_complete : SumComplete powers2 :=
  IncreasingAtMostDoubleImpliesSumComplete powers2 rfl powers2_lt_succ powers2_le_double
