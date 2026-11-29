import Stats.Sequences.RowAutomaton.Sound
import Stats.Sequences.LowerBound.Binary

/-!
# A kernel-checkable form of row-automaton certificates

The potential is given by a lookup function `g` on keys. The key of a state `(x, t, d)` is
the window `t` (complemented when `x = 1`, which is a symmetry of the automaton) followed by
the arm `d`. A stored value `w` encodes the potential `w / 4` and the move `w % 4` (1 row,
2 column, 3 diagonal); 0 means the state is absent.

`rowStepOK` checks one stored state with `x = 0`; `rowCert_of_check` turns the checks of all
stored states into a `RowCert`. `Fast.lean` supplies `g` from a packed trie and the kernel
check that implies `rowStepOK`.
-/

namespace Stats.Sequences

private theorem fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 := by revert c; decide

/-! ### Complement symmetry -/

/-- The other letter. -/
def flipLetter (a : Fin 2) : Fin 2 := 1 - a

private theorem comp_comp (a : Fin 2) : flipLetter (flipLetter a) = a := by revert a; decide
private theorem comp_inj_iff (a b : Fin 2) : flipLetter a = flipLetter b ↔ a = b := by revert a b; decide

private theorem map_comp_comp (t : List (Fin 2)) : (t.map flipLetter).map flipLetter = t := by
  induction t with
  | nil => rfl
  | cons a t ih => simp [comp_comp, ih]

theorem rowAux_comp (x : Fin 2) (cap off : Nat) : ∀ (t d : List (Fin 2)) (Tp Rp k : Nat),
    rowAux (flipLetter x) cap off (t.map flipLetter) d Tp Rp k = rowAux x cap off t d Tp Rp k := by
  intro t
  induction t with
  | nil => intro d Tp Rp k; cases d <;> rfl
  | cons tj t ih =>
    intro d Tp Rp k
    cases d with
    | nil => rfl
    | cons dj d => simp only [List.map_cons, rowAux, comp_inj_iff, ih]

theorem row_comp (cap : Nat) (x : Fin 2) (t d : List (Fin 2)) :
    row cap (flipLetter x) (t.map flipLetter) d = row cap x t d := rowAux_comp x cap 0 t d 0 0 0

theorem diagRew_comp (x t1 d1 : Fin 2) : diagRew (flipLetter x) (flipLetter t1) d1 = diagRew x t1 d1 := by
  simp only [diagRew, comp_inj_iff]

theorem diagArm_comp (cap : Nat) (x t1 : Fin 2) (t' : List (Fin 2)) (d1 : Fin 2) (d' : List (Fin 2)) :
    diagArm cap (flipLetter x) (flipLetter t1) (t'.map flipLetter) d1 d' = diagArm cap x t1 t' d1 d' := by
  simp only [diagArm, diagRew_comp, rowAux_comp]

/-- A move of `(x, t, d)` gives a move of the complemented state. -/
theorem step_comp {cap S R : Nat} {mem : Fin 2 → List (Fin 2) → List (Fin 2) → Prop}
    {u : Fin 2 → List (Fin 2) → List (Fin 2) → Nat}
    (hm : ∀ x t d, mem (flipLetter x) (t.map flipLetter) d ↔ mem x t d)
    (hu : ∀ x t d, u (flipLetter x) (t.map flipLetter) d = u x t d)
    {x : Fin 2} {t d : List (Fin 2)} (h : Step cap S R mem u x t d) :
    Step cap S R mem u (flipLetter x) (t.map flipLetter) d := by
  have hm' : ∀ x t d, mem x (t.map flipLetter) d ↔ mem (flipLetter x) t d := fun x t d => by
    simpa [comp_comp] using hm (flipLetter x) t d
  have hu' : ∀ x t d, u x (t.map flipLetter) d = u (flipLetter x) t d := fun x t d => by
    simpa [comp_comp] using hu (flipLetter x) t d
  have c0 : flipLetter 0 = 1 := rfl
  have c1 : flipLetter 1 = 0 := rfl
  have hsnoc : ∀ (t' : List (Fin 2)) (y : Fin 2), t'.map flipLetter ++ [y] = (t' ++ [flipLetter y]).map flipLetter :=
    fun t' y => by simp [comp_comp]
  rcases h with ⟨hmem, hc⟩ | ⟨t1, t', d1, d', rfl, rfl, hmem, hc⟩ |
      ⟨t1, t', d1, d', rfl, rfl, hmem, hc⟩
  · refine Or.inl ⟨fun x' => ?_, ?_⟩
    · rw [row_comp, hm']; exact hmem _
    · rw [row_comp, hu, hu', hu', c0, c1]; omega
  · refine Or.inr (Or.inl ⟨flipLetter t1, t'.map flipLetter, d1, d', rfl, rfl, fun y => ?_, ?_⟩)
    · rw [hsnoc, hm]; exact hmem _
    · rw [hu, hsnoc, hsnoc, hu, hu, c0, c1]; omega
  · refine Or.inr (Or.inr ⟨flipLetter t1, t'.map flipLetter, d1, d', rfl, rfl, fun x' y => ?_, ?_⟩)
    · rw [diagArm_comp, hsnoc, hm']; exact hmem _ _
    · rw [hu, diagArm_comp, diagRew_comp, hsnoc, hsnoc, hu', hu', hu', hu', c0, c1]; omega

/-! ### The check of one stored state -/

/-- Path of the state `(x, t, d)`. -/
def keyOf (x : Fin 2) (t d : List (Fin 2)) : List (Fin 2) := (if x = 0 then t else t.map flipLetter) ++ d

/-- The states stored by a lookup function `g`, with windows of length `b`. -/
def memOf (b : Nat) (g : List (Fin 2) → Nat) (x : Fin 2) (t d : List (Fin 2)) : Prop :=
  t.length = b ∧ g (keyOf x t d) ≠ 0

/-- The potential stored by a lookup function `g`. -/
def uOf (g : List (Fin 2) → Nat) (x : Fin 2) (t d : List (Fin 2)) : Nat := g (keyOf x t d) / 4

/-- Check of the stored state with path `key` (so `x = 0`) and stored value `w`. -/
def rowStepOK (b cap S R K : Nat) (g : List (Fin 2) → Nat) (key : List (Fin 2)) (w : Nat) : Bool :=
  decide (w / 4 + R ≤ K) &&
  match w % 4 with
  | 1 =>
    let t := key.take b
    let d' := row cap 0 t (key.drop b)
    let w0 := g (t ++ d')
    let w1 := g (t.map flipLetter ++ d')
    w0 != 0 && (w1 != 0 && decide (2 * (w / 4 + R) ≤ w0 / 4 + w1 / 4))
  | 2 =>
    (match key.take b, key.drop b with
    | _ :: t', d1 :: d' =>
      let w0 := g ((t' ++ [0]) ++ (d' ++ [0]))
      let w1 := g ((t' ++ [1]) ++ (d' ++ [0]))
      w0 != 0 && (w1 != 0 && decide (2 * (w / 4 + R) ≤ 2 * S * d1.val + (w0 / 4 + w1 / 4)))
    | _, _ => false)
  | 3 =>
    (match key.take b, key.drop b with
    | t1 :: t', d1 :: d' =>
      let dd := diagArm cap 0 t1 t' d1 d'
      let w00 := g ((t' ++ [0]) ++ dd)
      let w01 := g ((t' ++ [1]) ++ dd)
      let w10 := g ((t' ++ [0]).map flipLetter ++ dd)
      let w11 := g ((t' ++ [1]).map flipLetter ++ dd)
      w00 != 0 && (w01 != 0 && (w10 != 0 && (w11 != 0 &&
        decide (4 * (w / 4 + 2 * R) ≤
          4 * S * diagRew 0 t1 d1 + ((w00 / 4 + w01 / 4) + (w10 / 4 + w11 / 4))))))
    | _, _ => false)
  | _ => false

variable {b cap S R K : Nat} {g : List (Fin 2) → Nat}

private theorem forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ y, P y := fun y => by
  rcases fin2_cases y with rfl | rfl <;> assumption

private theorem step_zero {t d : List (Fin 2)} (ht : t.length = b)
    (h : rowStepOK b cap S R K g (t ++ d) (g (t ++ d)) = true) :
    Step cap S R (memOf b g) (uOf g) 0 t d := by
  have ek : ∀ t d, keyOf 0 t d = t ++ d := fun _ _ => rfl
  have ek1 : ∀ t d, keyOf 1 t d = t.map flipLetter ++ d := fun _ _ => rfl
  have e1 : (t ++ d).take b = t := by rw [← ht]; exact List.take_left
  have e2 : (t ++ d).drop b = d := by rw [← ht]; exact List.drop_left
  unfold rowStepOK at h
  rw [e1, e2] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, h⟩ := h
  split at h
  · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    obtain ⟨n0, n1, hc⟩ := h
    exact Or.inl ⟨forall_fin2 ⟨ht, n0⟩ ⟨ht, n1⟩, hc⟩
  · split at h
    · rename_i t1 t' d1 d' _
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
      obtain ⟨n0, n1, hc⟩ := h
      have hl : ∀ y : Fin 2, (t' ++ [y]).length = b := fun y => by simpa using ht
      exact Or.inr (Or.inl ⟨t1, t', d1, d', rfl, rfl, forall_fin2 ⟨hl 0, n0⟩ ⟨hl 1, n1⟩, hc⟩)
    · exact absurd h (by simp)
  · split at h
    · rename_i t1 t' d1 d' _
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
      obtain ⟨n00, n01, n10, n11, hc⟩ := h
      have hl : ∀ y : Fin 2, (t' ++ [y]).length = b := fun y => by simpa using ht
      exact Or.inr (Or.inr ⟨t1, t', d1, d', rfl, rfl,
        forall_fin2 (forall_fin2 ⟨hl 0, n00⟩ ⟨hl 1, n01⟩) (forall_fin2 ⟨hl 0, n10⟩ ⟨hl 1, n11⟩), hc⟩)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- All stored states pass `rowStepOK`: the stored potential is a certificate. -/
theorem rowCert_of_check
    (h : ∀ key, g key ≠ 0 → rowStepOK b cap S R K g key (g key) = true) :
    RowCert cap S R K (memOf b g) (uOf g) := by
  have hkey : ∀ x t d, keyOf (flipLetter x) (t.map flipLetter) d = keyOf x t d := fun x t d => by
    rcases fin2_cases x with rfl | rfl
    · show (t.map flipLetter).map flipLetter ++ d = t ++ d
      rw [map_comp_comp]
    · rfl
  have hm : ∀ x t d, memOf b g (flipLetter x) (t.map flipLetter) d ↔ memOf b g x t d := fun x t d => by
    simp only [memOf, hkey, List.length_map]
  have hu : ∀ x t d, uOf g (flipLetter x) (t.map flipLetter) d = uOf g x t d := fun x t d => by
    simp only [uOf, hkey]
  have h0 : ∀ t d, memOf b g 0 t d → Step cap S R (memOf b g) (uOf g) 0 t d :=
    fun t d hmem => step_zero hmem.1 (h _ hmem.2)
  refine ⟨fun x t d hmem => ?_, fun x t d hmem => ?_⟩
  · have := h _ hmem.2
    unfold rowStepOK at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  · rcases fin2_cases x with rfl | rfl
    · exact h0 t d hmem
    · have := step_comp hm hu (h0 (t.map flipLetter) d ((hm 0 (t.map flipLetter) d).mp (by
        rw [map_comp_comp]; exact hmem)))
      rw [map_comp_comp] at this
      exact this

/-- Every window with a flat arm is stored. -/
theorem start_of_check
    (h : allStr2 b (fun t => g (t ++ List.replicate b 0) != 0) = true) :
    ∀ x t, t.length = b → memOf b g x t (List.replicate b 0) := by
  have hs := allStr_spec ((allStr2_eq b _).symm.trans h)
  intro x t ht
  rcases fin2_cases x with rfl | rfl
  · exact ⟨ht, by simpa [keyOf] using hs t ht⟩
  · exact ⟨ht, by simpa [keyOf] using hs (t.map flipLetter) (by simpa using ht)⟩

end Stats.Sequences
