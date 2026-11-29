/-!
# Longest common subsequence

`lcs a b` is the length of a longest common subsequence of the lists `a` and `b`.
The definition is the textbook recursion; `lcs_spec_exists` and `length_le_lcs` show it
is the maximum length of a common sublist.
-/

namespace Stats.Sequences

variable {α : Type} [DecidableEq α]

/-- Length of a longest common subsequence of two lists. -/
def lcs : List α → List α → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs =>
    if a = b then lcs as bs + 1 else max (lcs as (b :: bs)) (lcs (a :: as) bs)
termination_by a b => a.length + b.length

@[simp] theorem lcs_nil_left (b : List α) : lcs [] b = 0 := by
  rw [lcs]

@[simp] theorem lcs_nil_right (a : List α) : lcs a [] = 0 := by
  cases a <;> rw [lcs]

theorem lcs_cons_cons (a b : α) (as bs : List α) :
    lcs (a :: as) (b :: bs) =
      if a = b then lcs as bs + 1 else max (lcs as (b :: bs)) (lcs (a :: as) bs) := by
  rw [lcs]

omit [DecidableEq α] in
private theorem sublist_tail_of_cons_sublist_cons {x a : α} {c l : List α}
    (h : (x :: c).Sublist (a :: l)) : c.Sublist l := by
  cases h with
  | cons _ h => exact (List.sublist_cons_self x c).trans h
  | cons_cons _ h => exact h

/-- Every common sublist is at most `lcs a b` long. -/
theorem length_le_lcs (a b : List α) :
    ∀ c : List α, c.Sublist a → c.Sublist b → c.length ≤ lcs a b := by
  induction a generalizing b with
  | nil => intro c ha _; simp [List.sublist_nil.mp ha]
  | cons a as iha =>
    induction b with
    | nil => intro c _ hb; simp [List.sublist_nil.mp hb]
    | cons b bs ihb =>
      intro c ha hb
      rw [lcs_cons_cons]
      cases c with
      | nil => simp
      | cons x cs =>
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte]
          have := iha bs cs (sublist_tail_of_cons_sublist_cons ha)
            (sublist_tail_of_cons_sublist_cons hb)
          simpa using this
        · simp only [hab, ↓reduceIte]
          cases ha with
          | cons _ ha' =>
            exact Nat.le_trans (iha (b :: bs) _ ha' hb) (Nat.le_max_left _ _)
          | cons_cons _ ha' =>
            cases hb with
            | cons _ hb' =>
              exact Nat.le_trans (ihb _ (List.Sublist.cons_cons _ ha') hb') (Nat.le_max_right _ _)
            | cons_cons _ _ => exact absurd rfl hab

/-- Some common sublist has length exactly `lcs a b`. -/
theorem lcs_spec_exists (a b : List α) :
    ∃ c : List α, c.Sublist a ∧ c.Sublist b ∧ c.length = lcs a b := by
  induction a generalizing b with
  | nil => exact ⟨[], List.Sublist.refl _, List.nil_sublist _, by simp⟩
  | cons a as iha =>
    induction b with
    | nil => exact ⟨[], List.nil_sublist _, List.Sublist.refl _, by simp⟩
    | cons b bs ihb =>
      rw [lcs_cons_cons]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        obtain ⟨c, h1, h2, h3⟩ := iha bs
        exact ⟨a :: c, h1.cons_cons a, h2.cons_cons a, by simp [h3]⟩
      · simp only [hab, ↓reduceIte]
        by_cases hle : lcs as (b :: bs) ≤ lcs (a :: as) bs
        · obtain ⟨c, h1, h2, h3⟩ := ihb
          exact ⟨c, h1, h2.cons b, by rw [h3, Nat.max_eq_right hle]⟩
        · obtain ⟨c, h1, h2, h3⟩ := iha (b :: bs)
          exact ⟨c, h1.cons a, h2, by rw [h3, Nat.max_eq_left (by omega)]⟩

end Stats.Sequences
