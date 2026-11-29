import Stats.Sequences.LCS.Defs

/-! # Deterministic properties of `lcs` -/

namespace Stats.Sequences

variable {α : Type} [DecidableEq α]

theorem lcs_comm (a b : List α) : lcs a b = lcs b a := by
  apply Nat.le_antisymm
  · obtain ⟨c, h1, h2, h3⟩ := lcs_spec_exists a b
    exact h3 ▸ length_le_lcs b a c h2 h1
  · obtain ⟨c, h1, h2, h3⟩ := lcs_spec_exists b a
    exact h3 ▸ length_le_lcs a b c h2 h1

theorem lcs_le_length_left (a b : List α) : lcs a b ≤ a.length := by
  obtain ⟨c, h1, _, h3⟩ := lcs_spec_exists a b
  exact h3 ▸ h1.length_le

theorem lcs_le_length_right (a b : List α) : lcs a b ≤ b.length := by
  obtain ⟨c, _, h2, h3⟩ := lcs_spec_exists a b
  exact h3 ▸ h2.length_le

/-- `lcs` is monotone in its first argument under the sublist order. -/
theorem lcs_mono_left {a a' : List α} (h : a.Sublist a') (b : List α) :
    lcs a b ≤ lcs a' b := by
  obtain ⟨c, h1, h2, h3⟩ := lcs_spec_exists a b
  exact h3 ▸ length_le_lcs a' b c (h1.trans h) h2

/-- `lcs` is monotone in its second argument under the sublist order. -/
theorem lcs_mono_right (a : List α) {b b' : List α} (h : b.Sublist b') :
    lcs a b ≤ lcs a b' := by
  rw [lcs_comm a b, lcs_comm a b']
  exact lcs_mono_left h a

/-- Superadditivity under concatenation. -/
theorem lcs_append_append_ge (a a' b b' : List α) :
    lcs a b + lcs a' b' ≤ lcs (a ++ a') (b ++ b') := by
  obtain ⟨c, h1, h2, h3⟩ := lcs_spec_exists a b
  obtain ⟨c', h1', h2', h3'⟩ := lcs_spec_exists a' b'
  have := length_le_lcs (a ++ a') (b ++ b') (c ++ c') (h1.append h1') (h2.append h2')
  simpa [h3, h3'] using this

/-- Deleting one letter lowers `lcs` by at most one. -/
theorem lcs_le_lcs_erase_add_one (a₁ a₂ b : List α) (x : α) :
    lcs (a₁ ++ x :: a₂) b ≤ lcs (a₁ ++ a₂) b + 1 := by
  obtain ⟨c, h1, h2, h3⟩ := lcs_spec_exists (a₁ ++ x :: a₂) b
  obtain ⟨c₁, c₂, rfl, hc₁, hc₂⟩ := List.sublist_append_iff.mp h1
  rw [← h3]
  cases hc₂ with
  | cons _ hc₂' =>
    exact Nat.le_succ_of_le (length_le_lcs _ b _ (hc₁.append hc₂') h2)
  | cons_cons _ hc₂' =>
    rename_i r
    have hsub : (c₁ ++ r).Sublist (c₁ ++ x :: r) :=
      (List.Sublist.refl c₁).append (List.sublist_cons_self x r)
    have := length_le_lcs (a₁ ++ a₂) b (c₁ ++ r) (hc₁.append hc₂') (hsub.trans h2)
    simp only [List.length_append, List.length_cons] at this ⊢
    omega

/-- Changing one letter moves `lcs` by at most one. -/
theorem lcs_change_one (a₁ a₂ b : List α) (x y : α) :
    lcs (a₁ ++ x :: a₂) b ≤ lcs (a₁ ++ y :: a₂) b + 1 := by
  have h1 := lcs_le_lcs_erase_add_one a₁ a₂ b x
  have h2 : lcs (a₁ ++ a₂) b ≤ lcs (a₁ ++ y :: a₂) b :=
    lcs_mono_left ((List.Sublist.refl a₁).append (List.sublist_cons_self y a₂)) b
  omega

end Stats.Sequences
