import CompleteSeqs.Basic

/-!
# Brown's criterion (sufficiency)

If every term is at most one more than the sum of the terms before it, then every number up to
that sum is a sum of distinct earlier terms. With positive terms the sums grow without bound,
so the sequence is sum-complete. Unlike the greedy results, nothing here assumes the sequence is
sorted.
-/

-- the sum of the first `k` terms: a 0 + a 1 + ... + a (k - 1)
def partialSum (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => partialSum a k + a k

-- `m` is a sum of distinct terms of `a` whose indices are all below `k`
def RepresentableBelow (a : Nat → Nat) (k m : Nat) : Prop :=
  ∃ (indices : List Nat), indices.Nodup ∧ (∀ i ∈ indices, i < k) ∧ (indices.map a).sum = m

-- every number up to the k-th partial sum is a sum of distinct terms among the first k
theorem BrownRepresentableBelow
  (a : Nat → Nat) (h_brown : ∀ k, a k ≤ partialSum a k + 1) :
  ∀ k, ∀ m ≤ partialSum a k, RepresentableBelow a k m := by
  intro k
  induction k with
  | zero =>
    intro m h_le
    have h_zero : m = 0 := by simp [partialSum] at h_le; omega
    exact ⟨[], List.nodup_nil, by simp, by simp [h_zero]⟩
  | succ k ih =>
    intro m h_le
    simp only [partialSum] at h_le
    cases Nat.lt_or_ge m (a k) with
    | inl h_term_too_big =>
      -- a k does not fit, but then the earlier terms already reach m
      have h_brown_k := h_brown k
      obtain ⟨indices, h_nodup, h_below, h_sum⟩ := ih m (by omega)
      exact ⟨indices, h_nodup, fun i hi => by have := h_below i hi; omega, h_sum⟩
    | inr h_term_fits =>
      -- take a k; the remainder (the defect) is reachable by the earlier terms
      obtain ⟨indices, h_nodup, h_below, h_sum⟩ := ih (m - a k) (by omega)
      have h_new_nodup : (k :: indices).Nodup := by
        refine List.pairwise_cons.mpr ⟨?_, h_nodup⟩
        intro i hi
        have := h_below i hi
        omega
      have h_new_below : ∀ i ∈ k :: indices, i < k + 1 := by
        intro i hi
        cases List.mem_cons.mp hi with
        | inl h_eq => omega
        | inr h_mem => have := h_below i h_mem; omega
      have h_new_sum : ((k :: indices).map a).sum = m := by
        rw [List.map_cons, List.sum_cons, h_sum]
        omega
      exact ⟨k :: indices, h_new_nodup, h_new_below, h_new_sum⟩

-- with positive terms, the first k terms sum to at least k
theorem PartialSumAtLeastIndex
  (a : Nat → Nat) (h_pos : ∀ n, 0 < a n) : ∀ k, k ≤ partialSum a k := by
  intro k
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
    have := h_pos k
    simp only [partialSum]
    omega

-- Brown's criterion, sufficiency
theorem BrownImpliesSumComplete
  (a : Nat → Nat) (h_pos : ∀ n, 0 < a n)
  (h_brown : ∀ k, a k ≤ partialSum a k + 1) :
  SumComplete a := by
  intro m
  obtain ⟨indices, h_nodup, _, h_sum⟩ :=
    BrownRepresentableBelow a h_brown m m (PartialSumAtLeastIndex a h_pos m)
  exact ⟨indices, h_nodup, h_sum⟩
