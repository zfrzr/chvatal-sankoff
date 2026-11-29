import Stats.Sequences.RowAutomaton.Check

/-!
# A fast kernel check of row-automaton certificates

`rowStepOK` works on lists of letters. Here an arm and a window are natural numbers with the
first letter in the lowest bit, and everything the kernel evaluates (`Trie.sub`, `getLeaf`,
`slotsAll`, `allA`, `allB`, `stepF`) is written with recursors and the functions `Nat.add`,
`Nat.land`, … that the kernel computes on literals.

* The potential is stored in a binary trie whose path is the arm (`b` levels) followed by the
  first `bk` letters of the window, first letter first. A leaf is one number holding, `wb`
  bits each, the values for the `2 ^ kk` choices of the last `kk` window letters (`slotN`),
  where `bk + kk = b`; the window `t` is in the leaf at `t % 2 ^ bk`, slot `t / 2 ^ bk`
  (`lookT`). `gen_lean.py` takes `kk` = `PACK`, by default `min b 8`.
* The row move is computed on whole words (`rawRow`): with `V` the complement of the arm and
  `M` the positions where the window has the letter 0, the complement of the new arm is
  `(V + (V &&& M)) ||| (V - (V &&& M))`. The cap keeps the lowest `cap` one bits (`keepLow`).
* All successors of a move share one new arm and lie in at most two leaves below it. Each
  lookup names its leaf by terms that are the same for all states of the current leaf and by
  literals (`litrec`), so the kernel walks the trie once per leaf and evaluation, not once
  per state.
* A check is a number that is 0 on success; the checks of a chunk are added up, which needs
  no branching.

`rowStepOK_of_stepF` shows that `stepF` implies `rowStepOK` for the lookup function `gList`,
so `rowCert_of_check` applies unchanged.
-/

namespace Stats.Sequences

private theorem fin2_cases' (c : Fin 2) : c = 0 ∨ c = 1 := by revert c; decide

/-! ### Bits -/

private theorem and_bit {a b : Nat} (A B : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (a + 2 * A) &&& (b + 2 * B) = (a &&& b) + 2 * (A &&& B) := by
  have h1 : ((a + 2 * A) &&& (b + 2 * B)) / 2 = A &&& B := by
    rw [Nat.and_div_two]; congr 1 <;> omega
  have h2 : ((a + 2 * A) &&& (b + 2 * B)) % 2 = a &&& b := by
    have := @Nat.and_mod_two_pow (a + 2 * A) (b + 2 * B) 1
    rw [Nat.pow_one] at this
    rw [this]; congr 1 <;> omega
  omega

private theorem or_bit {a b : Nat} (A B : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (a + 2 * A) ||| (b + 2 * B) = (a ||| b) + 2 * (A ||| B) := by
  have h1 : ((a + 2 * A) ||| (b + 2 * B)) / 2 = A ||| B := by
    rw [Nat.or_div_two]; congr 1 <;> omega
  have h2 : ((a + 2 * A) ||| (b + 2 * B)) % 2 = a ||| b := by
    rw [Nat.or_mod_two]; congr 1 <;> omega
  omega

private theorem bit_le_cases {a : Nat} (h : a ≤ 1) : a = 0 ∨ a = 1 := by omega

private theorem mod_bit {a : Nat} (Y P : Nat) (ha : a ≤ 1) (hP : 0 < P) :
    (a + 2 * Y) % (2 * P) = a + 2 * (Y % P) := by
  have h1 := Nat.div_add_mod Y P
  have h2 : Y % P < P := Nat.mod_lt _ hP
  have e : a + 2 * Y = (a + 2 * (Y % P)) + (2 * P) * (Y / P) := by
    rw [Nat.mul_assoc]; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-! ### Lists as numbers -/

/-- Value of a list of bits, first letter lowest. -/
def enc : List (Fin 2) → Nat
  | [] => 0
  | c :: cs => c.val + 2 * enc cs

@[simp] theorem enc_nil : enc [] = 0 := rfl
@[simp] theorem enc_cons (c : Fin 2) (cs : List (Fin 2)) : enc (c :: cs) = c.val + 2 * enc cs := rfl

theorem enc_lt (l : List (Fin 2)) : enc l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons c cs ih => simp only [enc_cons, List.length_cons, Nat.pow_succ]; omega

theorem enc_append (l m : List (Fin 2)) : enc (l ++ m) = enc l + 2 ^ l.length * enc m := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    simp only [List.cons_append, enc_cons, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, Nat.mul_comm (2 ^ cs.length) 2, Nat.mul_assoc]; omega

theorem enc_flip (l : List (Fin 2)) : enc (l.map flipLetter) = 2 ^ l.length - 1 - enc l := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    have := enc_lt cs
    simp only [List.map_cons, enc_cons, ih, List.length_cons, Nat.pow_succ]
    rcases fin2_cases' c with rfl | rfl
    · show 1 + _ = _; simp only [Fin.val_zero]; omega
    · show 0 + _ = _; simp only [Fin.val_one]; omega

theorem enc_replicate_zero (n : Nat) : enc (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-! ### The row move without the cap, and the cap -/

/-- The steps of the new row before capping; `δ` is the new row minus the old row at the
previous position. -/
def ubits : List (Fin 2) → List (Fin 2) → Nat → List (Fin 2)
  | tj :: t, dj :: d, δ =>
    (if δ = 0 ∧ (dj = 1 ∨ tj = 0) then 1 else 0) ::
      ubits t d (if dj = 1 then 0 else if δ = 1 ∨ tj = 0 then 1 else 0)
  | _, _, _ => []

/-- Keep the first `c` steps. -/
def keepFirst : Nat → List (Fin 2) → List (Fin 2)
  | _, [] => []
  | c, a :: l => if a = 1 ∧ 0 < c then 1 :: keepFirst (c - 1) l else 0 :: keepFirst c l

private theorem row_step_facts (tj dj : Fin 2) {Tp Rp : Nat} (h1 : Tp ≤ Rp) (h2 : Rp ≤ Tp + 1) :
    max (max Rp (Tp + dj.val)) (Tp + if (0 : Fin 2) = tj then 1 else 0) =
      Rp + (if Rp - Tp = 0 ∧ (dj = 1 ∨ tj = 0) then 1 else 0) ∧
    Rp + (if Rp - Tp = 0 ∧ (dj = 1 ∨ tj = 0) then 1 else 0) - (Tp + dj.val) =
      (if dj = 1 then 0 else if Rp - Tp = 1 ∨ tj = 0 then 1 else 0) ∧
    Tp + dj.val ≤ Rp + (if Rp - Tp = 0 ∧ (dj = 1 ∨ tj = 0) then 1 else 0) ∧
    Rp + (if Rp - Tp = 0 ∧ (dj = 1 ∨ tj = 0) then 1 else 0) ≤ Tp + dj.val + 1 := by
  rcases (by omega : Rp = Tp ∨ Rp = Tp + 1) with rfl | rfl <;>
    rcases fin2_cases' tj with rfl | rfl <;> rcases fin2_cases' dj with rfl | rfl <;>
    simp <;> omega

theorem rowAux_eq (cap off : Nat) : ∀ (t d : List (Fin 2)) (Tp Rp k : Nat),
    Tp ≤ Rp → Rp ≤ Tp + 1 → off ≤ Rp → k = min (Rp - off) cap →
    rowAux 0 cap off t d Tp Rp k = keepFirst (cap - k) (ubits t d (Rp - Tp)) := by
  intro t
  induction t with
  | nil => intro d Tp Rp k _ _ _ _; cases d <;> rfl
  | cons tj t ih =>
    intro d Tp Rp k h1 h2 h3 hk
    cases d with
    | nil => rfl
    | cons dj d =>
      obtain ⟨hRc, hδ, hT, hT'⟩ := row_step_facts tj dj h1 h2
      simp only [rowAux, ubits, keepFirst, hRc]
      by_cases hr : Rp - Tp = 0 ∧ (dj = 1 ∨ tj = 0)
      · simp only [hr, and_self, ↓reduceIte, true_and] at hδ hT hT' ⊢
        by_cases hc : k < cap
        · have hb : k < min (Rp + 1 - off) cap := by omega
          simp only [hb, ↓reduceIte, Fin.val_one, show 0 < cap - k by omega]
          rw [ih d _ _ _ hT hT' (by omega) (by omega), hδ]
          rfl
        · have hb : ¬ k < min (Rp + 1 - off) cap := by omega
          simp only [hb, ↓reduceIte, Fin.val_zero, show ¬ 0 < cap - k by omega, Nat.add_zero]
          rw [ih d _ _ _ hT hT' (by omega) (by omega), hδ]
      · simp only [hr, ↓reduceIte, Nat.add_zero] at hδ hT hT' ⊢
        have hb : ¬ k < min (Rp - off) cap := by omega
        simp only [hb, ↓reduceIte, Fin.val_zero, Nat.add_zero, false_and,
          show ¬ ((0 : Fin 2) = 1) by decide]
        rw [ih d _ _ _ hT hT' (by omega) (by omega), hδ]

theorem length_rowAux (x : Fin 2) (cap off : Nat) : ∀ (t d : List (Fin 2)) (Tp Rp k : Nat),
    (rowAux x cap off t d Tp Rp k).length = min t.length d.length := by
  intro t
  induction t with
  | nil => intro d Tp Rp k; cases d <;> simp [rowAux]
  | cons tj t ih =>
    intro d Tp Rp k
    cases d with
    | nil => simp [rowAux]
    | cons dj d => simp only [rowAux, List.length_cons, ih]; omega

/-- The new row before capping, on words of `n` bits. -/
def rawRowC (n t d δ : Nat) : Nat :=
  2 ^ n - 1 - ((2 ^ n - 1 - d + ((2 ^ n - 1 - d) &&& (2 ^ n - 1 - t)) + δ) |||
    (2 ^ n - 1 - d - ((2 ^ n - 1 - d) &&& (2 ^ n - 1 - t)))) % 2 ^ n

private theorem bit_table {a c δ : Nat} (ha : a ≤ 1) (hc : c ≤ 1) (hδ : δ ≤ 1) :
    1 - ((((1 - c) + ((1 - c) &&& (1 - a)) + δ) % 2) ||| ((1 - c) - ((1 - c) &&& (1 - a)))) =
      (if δ = 0 ∧ (c = 1 ∨ a = 0) then 1 else 0) ∧
    ((1 - c) + ((1 - c) &&& (1 - a)) + δ) / 2 =
      (if c = 1 then 0 else if δ = 1 ∨ a = 0 then 1 else 0) := by
  rcases bit_le_cases ha with rfl | rfl <;> rcases bit_le_cases hc with rfl | rfl <;>
    rcases bit_le_cases hδ with rfl | rfl <;> decide

private theorem rawRowC_cons (n T D δ a c : Nat) (hT : T < 2 ^ n) (hD : D < 2 ^ n)
    (ha : a ≤ 1) (hc : c ≤ 1) (hδ : δ ≤ 1) :
    rawRowC (n + 1) (a + 2 * T) (c + 2 * D) δ =
      (if δ = 0 ∧ (c = 1 ∨ a = 0) then 1 else 0) +
        2 * rawRowC n T D (if c = 1 then 0 else if δ = 1 ∨ a = 0 then 1 else 0) := by
  obtain ⟨tb1, tb2⟩ := bit_table ha hc hδ
  unfold rawRowC
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2]
  generalize 2 ^ n = P at *
  have eV : 2 * P - 1 - (c + 2 * D) = (1 - c) + 2 * (P - 1 - D) := by omega
  have eM : 2 * P - 1 - (a + 2 * T) = (1 - a) + 2 * (P - 1 - T) := by omega
  rw [eV, eM, and_bit _ _ (by omega) (by omega)]
  generalize hV : P - 1 - D = V
  generalize hU : V &&& (P - 1 - T) = U
  have hUV : U ≤ V := hU ▸ Nat.and_le_left
  generalize hu : (1 - c) &&& (1 - a) = u at *
  have hu1 : u ≤ 1 - c := hu ▸ Nat.and_le_left
  have e1 : 1 - c + 2 * V + (u + 2 * U) + δ =
      (1 - c + u + δ) % 2 + 2 * (V + U + (1 - c + u + δ) / 2) := by omega
  have e2 : 1 - c + 2 * V - (u + 2 * U) = (1 - c - u) + 2 * (V - U) := by omega
  rw [e1, e2, or_bit _ _ (by omega) (by omega)]
  have hor : ((1 - c + u + δ) % 2 ||| (1 - c - u)) ≤ 1 := by
    have : ((1 - c + u + δ) % 2 ||| (1 - c - u)) < 2 ^ 1 :=
      Nat.or_lt_two_pow (by omega) (by omega)
    omega
  rw [mod_bit _ _ hor (by omega), tb2]
  have hY := Nat.mod_lt ((V + U + (if c = 1 then 0 else if δ = 1 ∨ a = 0 then 1 else 0)) |||
    (V - U)) (show 0 < P by omega)
  generalize ((V + U + (if c = 1 then 0 else if δ = 1 ∨ a = 0 then 1 else 0)) ||| (V - U)) % P = Y at *
  omega

theorem enc_ubits : ∀ (t d : List (Fin 2)) (δ : Nat), t.length = d.length → δ ≤ 1 →
    enc (ubits t d δ) = rawRowC t.length (enc t) (enc d) δ := by
  intro t
  induction t with
  | nil => intro d δ h _; cases d <;> simp_all [ubits, rawRowC]
  | cons tj t ih =>
    intro d δ h hδ
    cases d with
    | nil => simp at h
    | cons dj d =>
      have hl : t.length = d.length := by simpa using h
      have hd := enc_lt d
      rw [← hl] at hd
      simp only [ubits, enc_cons, List.length_cons]
      rw [rawRowC_cons _ _ _ _ _ _ (enc_lt t) hd (by omega) (by omega) hδ,
        ih d _ hl (by split <;> (try split) <;> omega)]
      have e1 : (dj = 1) ↔ dj.val = 1 := by
        rcases fin2_cases' dj with rfl | rfl <;> decide
      have e2 : (tj = 0) ↔ tj.val = 0 := by
        rcases fin2_cases' tj with rfl | rfl <;> decide
      simp only [e1, e2]
      congr 1
      split <;> rfl

/-- Clear the lowest one bit `c` times. Evaluated by the kernel. -/
noncomputable def clrN (c y : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun y => y)
    (fun _ ih y => ih (Nat.land y (Nat.sub y 1))) c y

/-- Keep the lowest `c` one bits. Evaluated by the kernel. -/
noncomputable def keepLow (c y : Nat) : Nat := Nat.sub y (clrN c y)

@[simp] theorem clrN_zero (y : Nat) : clrN 0 y = y := rfl
theorem clrN_succ (c y : Nat) : clrN (c + 1) y = clrN c (y &&& (y - 1)) := rfl
theorem keepLow_eq (c y : Nat) : keepLow c y = y - clrN c y := rfl

private theorem clrN_le (c : Nat) : ∀ y, clrN c y ≤ y := by
  induction c with
  | zero => intro y; exact Nat.le_refl _
  | succ c ih => intro y; rw [clrN_succ]; exact Nat.le_trans (ih _) Nat.and_le_left

private theorem clr_even (y : Nat) : (2 * y) &&& (2 * y - 1) = 2 * (y &&& (y - 1)) := by
  cases y with
  | zero => simp
  | succ y =>
    have := and_bit (a := 0) (b := 1) (y + 1) y (by omega) (by omega)
    rw [show 2 * (y + 1) - 1 = 1 + 2 * y by omega, show y + 1 - 1 = y by omega]
    simpa using this

private theorem clr_odd (y : Nat) : (1 + 2 * y) &&& (1 + 2 * y - 1) = 2 * y := by
  have := and_bit (a := 1) (b := 0) y y (by omega) (by omega)
  rw [show 1 + 2 * y - 1 = 0 + 2 * y by omega, this]
  simp

private theorem clrN_even (c : Nat) : ∀ y, clrN c (2 * y) = 2 * clrN c y := by
  induction c with
  | zero => intro y; rfl
  | succ c ih => intro y; rw [clrN_succ, clrN_succ, clr_even, ih]

theorem enc_keepFirst : ∀ (l : List (Fin 2)) (c : Nat), enc (keepFirst c l) = keepLow c (enc l) := by
  intro l
  induction l with
  | nil => intro c; simp [keepFirst, keepLow_eq]
  | cons a l ih =>
    intro c
    have hle := clrN_le c (enc l)
    rcases fin2_cases' a with rfl | rfl
    · simp only [keepFirst, show ¬ ((0 : Fin 2) = 1) by decide, false_and, ↓reduceIte, enc_cons,
        ih, keepLow_eq, Fin.val_zero, Nat.zero_add, clrN_even]
      omega
    · cases c with
      | zero =>
        simp only [keepFirst, Nat.lt_irrefl, and_false, ↓reduceIte, enc_cons, ih, keepLow_eq,
          clrN_zero, Fin.val_zero, Fin.val_one]
        omega
      | succ c =>
        have hle' := clrN_le c (enc l)
        simp only [keepFirst, Nat.zero_lt_succ, and_self, ↓reduceIte, enc_cons, ih, keepLow_eq,
          Fin.val_one, Nat.add_sub_cancel, clrN_succ, clr_odd, clrN_even]
        omega

/-- The new row before capping, on words below `mask + 1`. Evaluated by the kernel. With `V`
the complement of the arm and `U` its part where the window has the letter 0, the complement
of the result is `(V + U) ||| (V - U)`. -/
noncomputable def rawRow (mask t d : Nat) : Nat :=
  Nat.sub mask (Nat.land
    (Nat.lor (Nat.add (Nat.sub mask d) (Nat.land (Nat.sub mask d) (Nat.sub mask t)))
      (Nat.sub (Nat.sub mask d) (Nat.land (Nat.sub mask d) (Nat.sub mask t)))) mask)

theorem rawRow_eq (b t d : Nat) : rawRow (2 ^ b - 1) t d = rawRowC b t d 0 := by
  show 2 ^ b - 1 - (((2 ^ b - 1 - d + ((2 ^ b - 1 - d) &&& (2 ^ b - 1 - t))) |||
    (2 ^ b - 1 - d - ((2 ^ b - 1 - d) &&& (2 ^ b - 1 - t)))) &&& (2 ^ b - 1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem enc_row (cap : Nat) (t d : List (Fin 2)) (h : t.length = d.length) :
    enc (row cap 0 t d) = keepLow cap (rawRow (2 ^ t.length - 1) (enc t) (enc d)) := by
  rw [row, rowAux_eq cap 0 t d 0 0 0 (Nat.le_refl _) (by omega) (Nat.le_refl _) (by simp),
    enc_keepFirst, enc_ubits t d _ h (by omega), rawRow_eq]
  rfl

theorem enc_diag (cap : Nat) (t1 d1 : Fin 2) (t' d' : List (Fin 2)) (h : t'.length = d'.length) :
    diagRew 0 t1 d1 = rawRow (2 ^ (t'.length + 1) - 1) (enc (t1 :: t')) (enc (d1 :: d')) % 2 ∧
    enc (diagArm cap 0 t1 t' d1 d') =
      keepLow cap (rawRow (2 ^ (t'.length + 1) - 1) (enc (t1 :: t')) (enc (d1 :: d')) / 2) := by
  have hr : diagRew 0 t1 d1 = if d1 = 1 ∨ t1 = 0 then 1 else 0 := by
    rcases fin2_cases' t1 with rfl | rfl <;> rcases fin2_cases' d1 with rfl | rfl <;> decide
  have hd1 : diagRew 0 t1 d1 - d1.val = (if d1 = 1 then 0 else if t1 = 0 then 1 else 0) := by
    rcases fin2_cases' t1 with rfl | rfl <;> rcases fin2_cases' d1 with rfl | rfl <;> decide
  have h1 : d1.val ≤ diagRew 0 t1 d1 := Nat.le_max_left _ _
  have h2 : diagRew 0 t1 d1 ≤ d1.val + 1 := by
    rcases fin2_cases' t1 with rfl | rfl <;> rcases fin2_cases' d1 with rfl | rfl <;> decide
  have hu : enc (ubits (t1 :: t') (d1 :: d') 0) =
      (if d1 = 1 ∨ t1 = 0 then 1 else 0) +
        2 * enc (ubits t' d' (if d1 = 1 then 0 else if t1 = 0 then 1 else 0)) := by
    simp only [ubits, enc_cons, true_and, Nat.zero_ne_one, false_or]
    congr 1
    split <;> rfl
  have hraw : rawRow (2 ^ (t'.length + 1) - 1) (enc (t1 :: t')) (enc (d1 :: d')) =
      enc (ubits (t1 :: t') (d1 :: d') 0) := by
    rw [rawRow_eq, enc_ubits (t1 :: t') (d1 :: d') 0 (by simpa using h) (by omega)]
    rfl
  have hr1 : (if d1 = 1 ∨ t1 = 0 then 1 else 0 : Nat) ≤ 1 := by split <;> omega
  rw [hraw, hu, ← hr]
  rw [← hr] at hr1
  refine ⟨by omega, ?_⟩
  rw [show (diagRew 0 t1 d1 + 2 * enc (ubits t' d' (if d1 = 1 then 0 else if t1 = 0 then 1 else 0))) / 2
    = enc (ubits t' d' (if d1 = 1 then 0 else if t1 = 0 then 1 else 0)) by omega]
  rw [diagArm, rowAux_eq cap _ t' d' _ _ 0 h1 h2 (Nat.le_refl _) (by simp), enc_append,
    enc_keepFirst, hd1]
  simp

/-! ### Recursors -/

private theorem nrec {α : Type} (a c : α) (n : Nat) :
    Nat.rec (motive := fun _ => α) a (fun _ _ => c) n = if n = 0 then a else c := by
  cases n <;> rfl

private theorem brec (a : Bool) (c : Bool) : Bool.rec false a c = (c && a) := by
  cases c <;> rfl

/-- Feeding a value to `f` through the recursor. For the kernel this makes the argument a
literal, so that equal arguments give the same term and the result of `f` is looked up
instead of being computed again. -/
private theorem litrec {α : Type} (f : Nat → α) (x : Nat) :
    Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f (Nat.succ n)) x = f x := by
  cases x <;> rfl

/-! ### Packed leaves and the trie

The trie is addressed by the arm (`b` levels, first step first) and then by the first `bk`
letters of the window. A leaf holds the values for the `2 ^ kk` choices of the remaining window
letters in one number, `wb` bits each; `bk + kk = b`. -/

/-- Slot `i` of a packed leaf `v` with slots of `wb` bits. -/
def slotN (wb v i : Nat) : Nat := (v >>> (i * wb)) % 2 ^ wb

theorem slotN_zero (wb i : Nat) : slotN wb 0 i = 0 := by simp [slotN]

private theorem slotN_mod (wb v m i : Nat) (h : (i + 1) * wb ≤ m) :
    slotN wb (v % 2 ^ m) i = slotN wb v i := by
  obtain ⟨c, rfl⟩ : ∃ c, m = i * wb + (wb + c) := ⟨m - (i + 1) * wb, by rw [Nat.add_mul] at h ⊢; omega⟩
  unfold slotN
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.pow_add,
    Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private theorem slotN_shift (wb v h i : Nat) : slotN wb (v >>> (h * wb)) i = slotN wb v (h + i) := by
  unfold slotN
  rw [← Nat.shiftRight_add, ← Nat.add_mul]

/-- The subtrie reached by the lowest `n` bits of `k`, lowest first; an empty leaf if the trie
ends before. Evaluated by the kernel. -/
noncomputable def Trie.sub (n : Nat) : Trie → Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Trie) (fun t _ => t)
    (fun _ ih t k => Trie.rec (motive := fun _ => Trie) (fun _ => Trie.leaf 0)
      (fun z o _ _ => Nat.rec (motive := fun _ => Trie) (ih z (Nat.div k 2))
        (fun _ _ => ih o (Nat.div k 2)) (Nat.mod k 2)) t) n

theorem Trie.sub_node (n : Nat) (z o : Trie) (k : Nat) :
    Trie.sub (n + 1) (.node z o) k = if k % 2 = 0 then Trie.sub n z (k / 2) else Trie.sub n o (k / 2) :=
  nrec (Trie.sub n z (k / 2)) (Trie.sub n o (k / 2)) (k % 2)

theorem Trie.sub_leaf_zero (n k : Nat) : Trie.sub n (.leaf 0) k = .leaf 0 := by cases n <;> rfl

/-- The packed leaf at the path given by the lowest `n` bits of `k`, lowest first; 0 if the
trie has no leaf at depth `n` there. Evaluated by the kernel. -/
noncomputable def getLeaf (n : Nat) : Trie → Nat → Nat :=
  Nat.rec (motive := fun _ => Trie → Nat → Nat)
    (fun t _ => Trie.rec (motive := fun _ => Nat) (fun v => v) (fun _ _ _ _ => 0) t)
    (fun _ ih t k => Trie.rec (motive := fun _ => Nat) (fun _ => 0)
      (fun z o _ _ => Nat.rec (motive := fun _ => Nat) (ih z (Nat.div k 2))
        (fun _ _ => ih o (Nat.div k 2)) (Nat.mod k 2)) t) n

theorem getLeaf_succ_node (n : Nat) (z o : Trie) (k : Nat) :
    getLeaf (n + 1) (.node z o) k = if k % 2 = 0 then getLeaf n z (k / 2) else getLeaf n o (k / 2) :=
  nrec (getLeaf n z (k / 2)) (getLeaf n o (k / 2)) (k % 2)

theorem getLeaf_leaf_zero (n k : Nat) : getLeaf n (.leaf 0) k = 0 := by cases n <;> rfl

/-- The sum of `g (i % 2) i value` over the lowest `2 ^ (n + 2)` slots of `v`, where the slots
are numbered from the even number `t0` on; `M = 2 ^ wb`. Four slots are handled without
recursion. Evaluated by the kernel. -/
noncomputable def slotsAll (wb M : Nat) (g : Nat → Nat → Nat → Nat) : Nat → Nat → Nat → Nat :=
  fun n => Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun v t0 =>
      Nat.add
        (Nat.add (g 0 t0 (Nat.mod v M)) (g 1 (Nat.add t0 1) (Nat.mod (Nat.shiftRight v wb) M)))
        (Nat.add (g 0 (Nat.add t0 2) (Nat.mod (Nat.shiftRight (Nat.shiftRight v wb) wb) M))
          (g 1 (Nat.add t0 3)
            (Nat.mod (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight v wb) wb) wb) M))))
    (fun n ih v t0 =>
      Nat.add (ih (Nat.mod v (Nat.pow 2 (Nat.mul (Nat.pow 2 (Nat.add n 2)) wb))) t0)
        (ih (Nat.shiftRight v (Nat.mul (Nat.pow 2 (Nat.add n 2)) wb))
          (Nat.add t0 (Nat.pow 2 (Nat.add n 2))))) n

private theorem slotsAll_zero (wb : Nat) (g : Nat → Nat → Nat → Nat) (v t0 : Nat) :
    slotsAll wb (2 ^ wb) g 0 v t0 =
      (g 0 t0 (v % 2 ^ wb) + g 1 (t0 + 1) ((v >>> wb) % 2 ^ wb)) +
      (g 0 (t0 + 2) (((v >>> wb) >>> wb) % 2 ^ wb) +
        g 1 (t0 + 3) ((((v >>> wb) >>> wb) >>> wb) % 2 ^ wb)) := rfl

private theorem slotsAll_succ (wb M : Nat) (g : Nat → Nat → Nat → Nat) (n v t0 : Nat) :
    slotsAll wb M g (n + 1) v t0 = slotsAll wb M g n (v % 2 ^ (2 ^ (n + 2) * wb)) t0 +
      slotsAll wb M g n (v >>> (2 ^ (n + 2) * wb)) (t0 + 2 ^ (n + 2)) := rfl

theorem slotsAll_spec (wb : Nat) (g : Nat → Nat → Nat → Nat) : ∀ (n v t0 : Nat), t0 % 2 = 0 →
    slotsAll wb (2 ^ wb) g n v t0 = 0 →
    ∀ i, i < 2 ^ (n + 2) → g ((t0 + i) % 2) (t0 + i) (slotN wb v i) = 0 := by
  intro n
  induction n with
  | zero =>
    intro v t0 ht0 h i hi
    rw [slotsAll_zero] at h
    obtain ⟨h01, h23⟩ := Nat.add_eq_zero_iff.mp h
    obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.mp h01
    obtain ⟨h2, h3⟩ := Nat.add_eq_zero_iff.mp h23
    have e0 : slotN wb v 0 = v % 2 ^ wb := by simp [slotN]
    have e1 : slotN wb v 1 = (v >>> wb) % 2 ^ wb := by simp [slotN]
    have e2 : slotN wb v 2 = ((v >>> wb) >>> wb) % 2 ^ wb := by
      simp only [slotN, ← Nat.shiftRight_add]; congr 2; omega
    have e3 : slotN wb v 3 = (((v >>> wb) >>> wb) >>> wb) % 2 ^ wb := by
      simp only [slotN, ← Nat.shiftRight_add]; congr 2; omega
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [e0, show (t0 + 0) % 2 = 0 by omega]; exact h0
    · rw [e1, show (t0 + 1) % 2 = 1 by omega]; exact h1
    · rw [e2, show (t0 + 2) % 2 = 0 by omega]; exact h2
    · rw [e3, show (t0 + 3) % 2 = 1 by omega]; exact h3
  | succ n ih =>
    intro v t0 ht0 h i hi
    rw [slotsAll_succ] at h
    obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.mp h
    have hpw : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [Nat.pow_add]; omega
    by_cases hlt : i < 2 ^ (n + 2)
    · have := ih _ _ ht0 h0 i hlt
      rw [slotN_mod wb v _ i (Nat.mul_le_mul_right wb hlt)] at this
      exact this
    · have := ih _ _ (show (t0 + 2 ^ (n + 2)) % 2 = 0 by omega) h1 (i - 2 ^ (n + 2))
        (by rw [Nat.pow_succ] at hi; omega)
      rw [slotN_shift, show 2 ^ (n + 2) + (i - 2 ^ (n + 2)) = i by omega,
        show t0 + 2 ^ (n + 2) + (i - 2 ^ (n + 2)) = t0 + i by omega] at this
      exact this

/-- The sum of `f a (i % 2) i value` over the leaves at depth `n` of a subtrie and their slots
`i`; the path `j` has the number `a = pre + wt * j`, and a leaf has `2 ^ (nk + 2)` slots.
Evaluated by the kernel. -/
noncomputable def allB (wb M nk : Nat) (f : Nat → Nat → Nat → Nat → Nat) (n : Nat) :
    Trie → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Trie → Nat → Nat → Nat)
    (fun t pre _ => Trie.rec (motive := fun _ => Nat) (fun v => slotsAll wb M (f pre) nk v 0)
      (fun _ _ _ _ => 0) t)
    (fun _ ih t pre wt => Trie.rec (motive := fun _ => Nat) (fun _ => 0)
      (fun z o _ _ => Nat.add (ih z pre (Nat.mul wt 2)) (ih o (Nat.add pre wt) (Nat.mul wt 2))) t) n

/-- The sum of `allB` for `F d` over the subtries at depth `n`, which have depth `bk`; the path
`k` has the arm `d = pre + wt * k`. Evaluated by the kernel. -/
noncomputable def allA (wb M nk bk : Nat) (F : Nat → Nat → Nat → Nat → Nat → Nat) (n : Nat) :
    Trie → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Trie → Nat → Nat → Nat)
    (fun t pre _ => allB wb M nk (F pre) bk t 0 1)
    (fun _ ih t pre wt => Trie.rec (motive := fun _ => Nat) (fun _ => 0)
      (fun z o _ _ => Nat.add (ih z pre (Nat.mul wt 2)) (ih o (Nat.add pre wt) (Nat.mul wt 2))) t) n

/-- `f` vanishes at every leaf of the subtrie `tr` of depth `n` and every slot. -/
def ChunkB (kk wb : Nat) (f : Nat → Nat → Nat → Nat → Nat) (n : Nat) (tr : Trie) (pre wt : Nat) :
    Prop :=
  ∀ j, j < 2 ^ n → ∀ i, i < 2 ^ kk → f (pre + wt * j) (i % 2) i (slotN wb (getLeaf n tr j) i) = 0

/-- `F` vanishes at every arm of the subtrie `tr` of depth `n`, every leaf below and every
slot. -/
def ChunkA (bk kk wb : Nat) (F : Nat → Nat → Nat → Nat → Nat → Nat) (n : Nat) (tr : Trie)
    (pre wt : Nat) : Prop :=
  ∀ k, k < 2 ^ n → ChunkB kk wb (F (pre + wt * k)) bk (Trie.sub n tr k) 0 1

private theorem key_even (pre wt k : Nat) (h : k % 2 = 0) :
    pre + wt * 2 * (k / 2) = pre + wt * k := by
  obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
  rw [show 2 * q / 2 = q by omega, Nat.mul_assoc]

private theorem key_odd (pre wt k : Nat) (h : ¬ k % 2 = 0) :
    pre + wt + wt * 2 * (k / 2) = pre + wt * k := by
  obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
  rw [show (2 * q + 1) / 2 = q by omega, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
  omega

section Chunks

variable {bk kk wb : Nat}

theorem chunkB_node {f : Nat → Nat → Nat → Nat → Nat} {n : Nat} {z o : Trie} {pre wt : Nat}
    (h0 : ChunkB kk wb f n z pre (wt * 2)) (h1 : ChunkB kk wb f n o (pre + wt) (wt * 2)) :
    ChunkB kk wb f (n + 1) (.node z o) pre wt := by
  intro j hj i hi
  have hj2 : j / 2 < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
  rw [getLeaf_succ_node]
  by_cases hb : j % 2 = 0
  · simp only [hb, ↓reduceIte]
    have := h0 _ hj2 i hi
    rw [key_even pre wt j hb] at this
    exact this
  · simp only [hb, ↓reduceIte]
    have := h1 _ hj2 i hi
    rw [key_odd pre wt j hb] at this
    exact this

theorem chunkB_empty {f : Nat → Nat → Nat → Nat → Nat} (hf : ∀ a p i, f a p i 0 = 0)
    (n pre wt : Nat) : ChunkB kk wb f n (.leaf 0) pre wt := by
  intro j _ i _
  rw [getLeaf_leaf_zero, slotN_zero]
  exact hf _ _ _

theorem chunkB_of_all {f : Nat → Nat → Nat → Nat → Nat} {M nk : Nat} (hM : M = 2 ^ wb)
    (hnk : nk + 2 = kk) (hf : ∀ a p i, f a p i 0 = 0) : ∀ (n : Nat) (tr : Trie) (pre wt : Nat),
    allB wb M nk f n tr pre wt = 0 → ChunkB kk wb f n tr pre wt := by
  subst hM hnk
  intro n
  induction n with
  | zero =>
    intro tr pre wt h
    cases tr with
    | leaf v =>
      intro j hj i hi
      obtain rfl : j = 0 := by simpa using hj
      have h' : slotsAll wb (2 ^ wb) (f pre) nk v 0 = 0 := h
      have := slotsAll_spec wb (f pre) nk v 0 rfl h' i hi
      simp only [Nat.zero_add] at this
      rw [Nat.mul_zero, Nat.add_zero]
      exact this
    | node z o =>
      intro j _ i _
      rw [show getLeaf 0 (.node z o) j = 0 from rfl, slotN_zero]
      exact hf _ _ _
  | succ n ih =>
    intro tr pre wt h
    cases tr with
    | leaf v =>
      intro j _ i _
      rw [show getLeaf (n + 1) (.leaf v) j = 0 from rfl, slotN_zero]
      exact hf _ _ _
    | node z o =>
      have h' : allB wb (2 ^ wb) nk f n z pre (wt * 2) +
          allB wb (2 ^ wb) nk f n o (pre + wt) (wt * 2) = 0 := h
      obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.mp h'
      exact chunkB_node (ih _ _ _ h0) (ih _ _ _ h1)

variable {F : Nat → Nat → Nat → Nat → Nat → Nat}

theorem chunkA_node {n : Nat} {z o : Trie} {pre wt : Nat}
    (h0 : ChunkA bk kk wb F n z pre (wt * 2)) (h1 : ChunkA bk kk wb F n o (pre + wt) (wt * 2)) :
    ChunkA bk kk wb F (n + 1) (.node z o) pre wt := by
  intro k hk
  have hk2 : k / 2 < 2 ^ n := by rw [Nat.pow_succ] at hk; omega
  rw [Trie.sub_node]
  by_cases hb : k % 2 = 0
  · simp only [hb, ↓reduceIte]
    have := h0 _ hk2
    rw [key_even pre wt k hb] at this
    exact this
  · simp only [hb, ↓reduceIte]
    have := h1 _ hk2
    rw [key_odd pre wt k hb] at this
    exact this

theorem chunkA_empty (hF : ∀ d a p i, F d a p i 0 = 0) (n pre wt : Nat) :
    ChunkA bk kk wb F n (.leaf 0) pre wt := by
  intro k _
  rw [Trie.sub_leaf_zero]
  exact chunkB_empty (hF _) _ _ _

theorem chunkA_leaf {tr : Trie} {pre wt : Nat} (h : ChunkB kk wb (F pre) bk tr 0 1) :
    ChunkA bk kk wb F 0 tr pre wt := by
  intro k hk
  obtain rfl : k = 0 := by simpa using hk
  rw [Nat.mul_zero, Nat.add_zero]
  exact h

theorem chunkA_of_all {M nk : Nat} (hM : M = 2 ^ wb) (hnk : nk + 2 = kk)
    (hF : ∀ d a p i, F d a p i 0 = 0) : ∀ (n : Nat) (tr : Trie) (pre wt : Nat),
    allA wb M nk bk F n tr pre wt = 0 → ChunkA bk kk wb F n tr pre wt := by
  intro n
  induction n with
  | zero =>
    intro tr pre wt h
    exact chunkA_leaf (chunkB_of_all hM hnk (hF pre) bk tr 0 1 h)
  | succ n ih =>
    intro tr pre wt h
    cases tr with
    | leaf v =>
      intro k _
      rw [show Trie.sub (n + 1) (.leaf v) k = .leaf 0 from rfl]
      exact chunkB_empty (hF _) _ _ _
    | node z o =>
      have h' : allA wb M nk bk F n z pre (wt * 2) +
          allA wb M nk bk F n o (pre + wt) (wt * 2) = 0 := h
      obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.mp h'
      exact chunkA_node (ih _ _ _ h0) (ih _ _ _ h1)

end Chunks

/-- `p` at `pre + wt * i` for all `i < 2 ^ n`. Evaluated by the kernel. -/
noncomputable def allPow (p : Nat → Bool) : Nat → Nat → Nat → Bool :=
  fun n => Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun pre _ => p pre)
    (fun _ ih pre wt => Bool.rec false (ih (Nat.add pre wt) (Nat.mul wt 2)) (ih pre (Nat.mul wt 2))) n

theorem allPow_spec (p : Nat → Bool) : ∀ (n pre wt : Nat), allPow p n pre wt = true →
    ∀ i, i < 2 ^ n → p (pre + wt * i) = true := by
  intro n
  induction n with
  | zero =>
    intro pre wt h i hi
    obtain rfl : i = 0 := by simpa using hi
    exact h
  | succ n ih =>
    intro pre wt h i hi
    have h' : (allPow p n pre (wt * 2) && allPow p n (pre + wt) (wt * 2)) = true := by
      rw [← brec]; exact h
    simp only [Bool.and_eq_true] at h'
    have hi2 : i / 2 < 2 ^ n := by rw [Nat.pow_succ] at hi; omega
    by_cases hb : i % 2 = 0
    · have := ih _ _ h'.1 _ hi2
      rw [key_even pre wt i hb] at this
      exact this
    · have := ih _ _ h'.2 _ hi2
      rw [key_odd pre wt i hb] at this
      exact this

/-! ### Splitting a window

A window `τ` is stored at the trie path `a = τ % L` and the slot `c = τ / L`, where
`L = 2 ^ bk`. The windows of the successors of a state are again of this form. -/

private theorem split_core (Lh c2 e par a : Nat) (hp : par ≤ 1) (ha : a < Lh + Lh) :
    a / 2 + par * Lh < Lh + Lh ∧
    a / 2 + par * Lh + (Lh + Lh) * c2 = (a + (Lh + Lh) * (c2 + c2 + par)) / 2 ∧
    a / 2 + par * Lh + (Lh + Lh) * (c2 + (c2 + 1 + e)) =
      (a + (Lh + Lh) * (c2 + c2 + par)) / 2 + (Lh + Lh) * (c2 + 1 + e) ∧
    (Lh + Lh - 1 - a) + (Lh + Lh) * ((c2 + 1 + e) + (c2 + 1 + e) - 1 - (c2 + c2 + par)) =
      (Lh + Lh) * ((c2 + 1 + e) + (c2 + 1 + e)) - 1 - (a + (Lh + Lh) * (c2 + c2 + par)) ∧
    (Lh + Lh - 1 - (a / 2 + par * Lh)) + (Lh + Lh) * ((c2 + 1 + e) + (c2 + 1 + e) - 1 - c2) =
      (Lh + Lh) * ((c2 + 1 + e) + (c2 + 1 + e)) - 1 - (a + (Lh + Lh) * (c2 + c2 + par)) / 2 ∧
    (Lh + Lh - 1 - (a / 2 + par * Lh)) + (Lh + Lh) * ((c2 + 1 + e) - 1 - c2) =
      (Lh + Lh) * (c2 + 1 + e) - 1 - (a + (Lh + Lh) * (c2 + c2 + par)) / 2 := by
  have e2 : (c2 + 1 + e) + (c2 + 1 + e) - 1 - c2 = c2 + e + e + 1 := by omega
  have e3 : (c2 + 1 + e) - 1 - c2 = e := by omega
  rcases (by omega : par = 0 ∨ par = 1) with rfl | rfl
  · have e1 : (c2 + 1 + e) + (c2 + 1 + e) - 1 - (c2 + c2 + 0) = e + e + 1 := by omega
    rw [e1, e2, e3]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.zero_mul, Nat.add_zero]
    generalize Lh * c2 = q
    generalize Lh * e = r
    omega
  · have e1 : (c2 + 1 + e) + (c2 + 1 + e) - 1 - (c2 + c2 + 1) = e + e := by omega
    rw [e1, e2, e3]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    generalize Lh * c2 = q
    generalize Lh * e = r
    omega

/-- The facts about the split of a window `τ < 2 ^ b`, with `H = 2 ^ (b - 1)`. -/
structure Split (L Lh Lm Ih Im mask H τ : Nat) : Prop where
  lo : τ % L < L
  eq : τ % L + L * (τ / L) = τ
  half_lt : τ % L / 2 + τ / L % 2 * Lh < L
  half0 : τ % L / 2 + τ / L % 2 * Lh + L * (τ / L / 2) = τ / 2
  half1 : τ % L / 2 + τ / L % 2 * Lh + L * (τ / L / 2 + Ih) = τ / 2 + H
  flip_lt : Lm - τ % L < L
  flip : (Lm - τ % L) + L * (Im - τ / L) = mask - τ
  hflip_lt : Lm - (τ % L / 2 + τ / L % 2 * Lh) < L
  hflip0 : (Lm - (τ % L / 2 + τ / L % 2 * Lh)) + L * (Im - τ / L / 2) = mask - τ / 2
  hflip1 : (Lm - (τ % L / 2 + τ / L % 2 * Lh)) + L * (Ih - 1 - τ / L / 2) = H - 1 - τ / 2

private theorem split {b bk kk L Lh Lm Ih Im mask τ : Nat} (hk : bk + kk = b) (hkk : 0 < kk)
    (hL : L = 2 ^ bk) (hLh : Lh = L / 2) (hLm : Lm = L - 1) (hIh : Ih = 2 ^ (kk - 1))
    (hIm : Im = 2 ^ kk - 1) (hmask : mask = 2 ^ b - 1) (hτ : τ < 2 ^ b) :
    Split L Lh Lm Ih Im mask (2 ^ (b - 1)) τ ∧ τ / L < 2 ^ kk := by
  have hkk2 : 2 ^ kk = Ih + Ih := by
    rw [hIh, show kk = kk - 1 + 1 by omega, Nat.pow_succ]; simp; omega
  have hLpos : 0 < L := hL ▸ Nat.pow_pos (by omega)
  have hb : 2 ^ b = L * (Ih + Ih) := by rw [← hk, Nat.pow_add, hL, hkk2]
  have hH : 2 ^ (b - 1) = L * Ih := by
    rw [show b - 1 = bk + (kk - 1) by omega, Nat.pow_add, hL, hIh]
  have hc : τ / L < Ih + Ih := Nat.div_lt_of_lt_mul (hb ▸ hτ)
  have hlo : τ % L < L := Nat.mod_lt _ hLpos
  have heq : τ % L + L * (τ / L) = τ := Nat.mod_add_div τ L
  have main : τ % L / 2 + τ / L % 2 * Lh < L ∧
      τ % L / 2 + τ / L % 2 * Lh + L * (τ / L / 2) = τ / 2 ∧
      τ % L / 2 + τ / L % 2 * Lh + L * (τ / L / 2 + Ih) = τ / 2 + 2 ^ (b - 1) ∧
      (Lm - τ % L) + L * (Im - τ / L) = mask - τ ∧
      (Lm - (τ % L / 2 + τ / L % 2 * Lh)) + L * (Im - τ / L / 2) = mask - τ / 2 ∧
      (Lm - (τ % L / 2 + τ / L % 2 * Lh)) + L * (Ih - 1 - τ / L / 2) = 2 ^ (b - 1) - 1 - τ / 2 := by
    rw [hmask, hH, hb, hIm, hkk2, hLm]
    cases bk with
    | zero =>
      have hL1 : L = 1 := by simpa using hL
      subst hL1
      have hLh0 : Lh = 0 := by simpa using hLh
      subst hLh0
      simp only [Nat.mod_one, Nat.div_one, Nat.one_mul, Nat.zero_div, Nat.mul_zero, Nat.add_zero,
        Nat.zero_add] at hc ⊢
      exact ⟨by omega, trivial, trivial, by omega, by omega, by omega⟩
    | succ n =>
      have hL2 : L = 2 ^ n + 2 ^ n := by rw [hL, Nat.pow_succ]; omega
      have hLh2 : Lh = 2 ^ n := by rw [hLh, hL2]; omega
      generalize 2 ^ n = P at hL2 hLh2
      subst hLh2
      generalize hcd : τ / L = c at *
      generalize had : τ % L = a at *
      obtain ⟨c2, par, hp, rfl⟩ : ∃ c2 par, par ≤ 1 ∧ c = c2 + c2 + par :=
        ⟨c / 2, c % 2, by omega, by omega⟩
      have d2 : (c2 + c2 + par) / 2 = c2 := by omega
      have m2 : (c2 + c2 + par) % 2 = par := by omega
      obtain ⟨e, rfl⟩ : ∃ e, Ih = c2 + 1 + e := ⟨Ih - 1 - c2, by omega⟩
      rw [d2, m2, ← heq]
      subst hL2
      exact split_core Lh c2 e par a hp hlo
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := main
  exact ⟨⟨hlo, heq, m1, m2, m3, by omega, m4, by omega, m5, m6⟩, hkk2 ▸ hc⟩

/-! ### The check of one stored state

`stepF` is 0 if the state with arm `d`, window `tlo + L * i` and stored value `w` is absent
(`w = 0`) or passes the check; `par` is `i % 2`. Every condition is a number that must vanish;
they are added up. The constants are `M = 2 ^ wb`, `mask = 2 ^ b - 1`, `L = 2 ^ bk`,
`Lh = L / 2`, `Lm = L - 1`, `Ih = 2 ^ (kk - 1)` and `Im = 2 ^ kk - 1`, and `keep` is
`keepLow cap` (an instance supplies it without recursion).

The arguments `d`, `tlo` and `par` are the same terms for all states of a leaf. A lookup is
written so that the leaf it needs is named by such terms and literals only; the kernel then
finds the leaf in its cache instead of walking the trie. -/

/-- Slot `c` of the leaf at the path `a` of the subtrie `st` of an arm. Evaluated by the
kernel. -/
noncomputable def look3 (bk wb M : Nat) (st : Trie) (a c : Nat) : Nat :=
  Nat.mod (Nat.shiftRight (getLeaf bk st a) (Nat.mul c wb)) M

/-- Stored value of the state with arm `d` and window `t`. -/
noncomputable def lookT (b bk wb M L : Nat) (T : Trie) (d t : Nat) : Nat :=
  look3 bk wb M (Trie.sub b T d) (t % L) (t / L)

private theorem look3_split {b bk wb M L : Nat} {T : Trie} {d a : Nat} (c : Nat) (ha : a < L) :
    look3 bk wb M (Trie.sub b T d) a c = lookT b bk wb M L T d (a + L * c) := by
  have hL : 0 < L := by omega
  unfold lookT
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ hL,
    Nat.div_eq_of_lt ha, Nat.zero_add]

noncomputable def rowFin (R w w0 w1 : Nat) : Nat :=
  Nat.add (Nat.add (Nat.sub 1 w0) (Nat.sub 1 w1))
    (Nat.sub (Nat.mul 2 (Nat.add (Nat.shiftRight w 2) R))
      (Nat.add (Nat.shiftRight w0 2) (Nat.shiftRight w1 2)))

noncomputable def colFin (S R d w w0 w1 : Nat) : Nat :=
  Nat.add (Nat.add (Nat.sub 1 w0) (Nat.sub 1 w1))
    (Nat.sub (Nat.mul 2 (Nat.add (Nat.shiftRight w 2) R))
      (Nat.add (Nat.mul (Nat.mul 2 S) (Nat.mod d 2))
        (Nat.add (Nat.shiftRight w0 2) (Nat.shiftRight w1 2))))

noncomputable def diagFin (S R w rew w00 w01 w10 w11 : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.sub 1 w00) (Nat.sub 1 w01)) (Nat.add (Nat.sub 1 w10) (Nat.sub 1 w11)))
    (Nat.sub (Nat.mul 4 (Nat.add (Nat.shiftRight w 2) (Nat.mul 2 R)))
      (Nat.add (Nat.mul (Nat.mul 4 S) rew)
        (Nat.add (Nat.add (Nat.shiftRight w00 2) (Nat.shiftRight w01 2))
          (Nat.add (Nat.shiftRight w10 2) (Nat.shiftRight w11 2)))))

/-- The row move with the new arm `d'`. -/
noncomputable def rowAt (b bk R wb M Lm Im : Nat) (T : Trie) (tlo i w d' : Nat) : Nat :=
  rowFin R w (look3 bk wb M (Trie.sub b T d') tlo i)
    (look3 bk wb M (Trie.sub b T d') (Nat.sub Lm tlo) (Nat.sub Im i))

noncomputable def rowMv (b bk R wb M mask L Lm Im : Nat) (keep : Nat → Nat) (T : Trie)
    (d tlo i w : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (rowAt b bk R wb M Lm Im T tlo i w 0)
    (fun n _ => rowAt b bk R wb M Lm Im T tlo i w (Nat.succ n))
    (keep (rawRow mask (Nat.add tlo (Nat.mul L i)) d))

noncomputable def colMv (b bk S R wb M Lh Ih : Nat) (T : Trie) (d tlo par i w : Nat) : Nat :=
  colFin S R d w
    (look3 bk wb M (Trie.sub b T (Nat.div d 2)) (Nat.add (Nat.div tlo 2) (Nat.mul par Lh))
      (Nat.div i 2))
    (look3 bk wb M (Trie.sub b T (Nat.div d 2)) (Nat.add (Nat.div tlo 2) (Nat.mul par Lh))
      (Nat.add (Nat.div i 2) Ih))

/-- The diagonal move with the new arm `dd`, where `r` is the uncapped new row. -/
noncomputable def diagAt (b bk S R wb M Lh Lm Ih Im : Nat) (T : Trie) (tlo par i w r dd : Nat) :
    Nat :=
  diagFin S R w (Nat.mod r 2)
    (look3 bk wb M (Trie.sub b T dd) (Nat.add (Nat.div tlo 2) (Nat.mul par Lh)) (Nat.div i 2))
    (look3 bk wb M (Trie.sub b T dd) (Nat.add (Nat.div tlo 2) (Nat.mul par Lh))
      (Nat.add (Nat.div i 2) Ih))
    (look3 bk wb M (Trie.sub b T dd) (Nat.sub Lm (Nat.add (Nat.div tlo 2) (Nat.mul par Lh)))
      (Nat.sub Im (Nat.div i 2)))
    (look3 bk wb M (Trie.sub b T dd) (Nat.sub Lm (Nat.add (Nat.div tlo 2) (Nat.mul par Lh)))
      (Nat.sub (Nat.sub Ih 1) (Nat.div i 2)))

noncomputable def diagMv (b bk S R wb M mask L Lh Lm Ih Im : Nat) (keep : Nat → Nat) (T : Trie)
    (d tlo par i w : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat)
    (diagAt b bk S R wb M Lh Lm Ih Im T tlo par i w (rawRow mask (Nat.add tlo (Nat.mul L i)) d) 0)
    (fun n _ => diagAt b bk S R wb M Lh Lm Ih Im T tlo par i w
      (rawRow mask (Nat.add tlo (Nat.mul L i)) d) (Nat.succ n))
    (keep (Nat.div (rawRow mask (Nat.add tlo (Nat.mul L i)) d) 2))

/-- Check of the state with arm `d`, window `tlo + L * i` and stored value `w`. Evaluated by
the kernel. -/
noncomputable def stepF (b bk S R K wb M mask L Lh Lm Ih Im : Nat) (keep : Nat → Nat) (T : Trie)
    (d tlo par i w : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) w (fun m _ =>
    Nat.add (Nat.sub (Nat.add (Nat.shiftRight w 2) R) K)
      (Nat.rec (motive := fun _ => Nat) (rowMv b bk R wb M mask L Lm Im keep T d tlo i w)
        (fun m _ =>
          Nat.rec (motive := fun _ => Nat) (colMv b bk S R wb M Lh Ih T d tlo par i w) (fun m _ =>
            Nat.rec (motive := fun _ => Nat)
              (diagMv b bk S R wb M mask L Lh Lm Ih Im keep T d tlo par i w)
              (fun _ _ => 1) m) m) m))
    (Nat.mod w 4)

theorem stepF_zero (b bk S R K wb M mask L Lh Lm Ih Im : Nat) (keep : Nat → Nat) (T : Trie)
    (d tlo par i : Nat) : stepF b bk S R K wb M mask L Lh Lm Ih Im keep T d tlo par i 0 = 0 := rfl

/-- The lookup on state paths (window, then arm) given by a lookup on arm and window. -/
def gList (b : Nat) (g : Nat → Nat → Nat) (key : List (Fin 2)) : Nat :=
  if key.length = 2 * b then g (enc (key.drop b)) (enc (key.take b)) else 0

variable {b bk kk cap S R K wb M mask L Lh Lm Ih Im : Nat} {keep : Nat → Nat} {T : Trie}

theorem gList_append {g : Nat → Nat → Nat} {t d : List (Fin 2)} (ht : t.length = b)
    (hd : d.length = b) : gList b g (t ++ d) = g (enc d) (enc t) := by
  have e1 : (t ++ d).take b = t := by rw [← ht]; exact List.take_left
  have e2 : (t ++ d).drop b = d := by rw [← ht]; exact List.drop_left
  have hl : (t ++ d).length = 2 * b := by simp [ht, hd]; omega
  simp only [gList, hl, ↓reduceIte, e1, e2]

private theorem shr2 (w : Nat) : Nat.shiftRight w 2 = w / 4 := Nat.shiftRight_eq_div_pow w 2

private theorem rowFin_spec {w w0 w1 : Nat} (h : rowFin R w w0 w1 = 0) :
    w0 ≠ 0 ∧ w1 ≠ 0 ∧ 2 * (w / 4 + R) ≤ w0 / 4 + w1 / 4 := by
  unfold rowFin at h
  rw [shr2, shr2, shr2] at h
  have h' : (1 - w0) + (1 - w1) + (2 * (w / 4 + R) - (w0 / 4 + w1 / 4)) = 0 := h
  omega

private theorem colFin_spec {d w w0 w1 : Nat} (h : colFin S R d w w0 w1 = 0) :
    w0 ≠ 0 ∧ w1 ≠ 0 ∧ 2 * (w / 4 + R) ≤ 2 * S * (d % 2) + (w0 / 4 + w1 / 4) := by
  unfold colFin at h
  rw [shr2, shr2, shr2] at h
  have h' : (1 - w0) + (1 - w1) +
      (2 * (w / 4 + R) - (2 * S * (d % 2) + (w0 / 4 + w1 / 4))) = 0 := h
  generalize 2 * S * (d % 2) = q at *
  omega

private theorem diagFin_spec {w rew w00 w01 w10 w11 : Nat}
    (h : diagFin S R w rew w00 w01 w10 w11 = 0) :
    w00 ≠ 0 ∧ w01 ≠ 0 ∧ w10 ≠ 0 ∧ w11 ≠ 0 ∧
      4 * (w / 4 + 2 * R) ≤ 4 * S * rew + ((w00 / 4 + w01 / 4) + (w10 / 4 + w11 / 4)) := by
  unfold diagFin at h
  rw [shr2, shr2, shr2, shr2, shr2] at h
  have h' : ((1 - w00) + (1 - w01)) + ((1 - w10) + (1 - w11)) +
      (4 * (w / 4 + 2 * R) - (4 * S * rew + ((w00 / 4 + w01 / 4) + (w10 / 4 + w11 / 4)))) = 0 := h
  generalize 4 * S * rew = q at *
  omega

private theorem enc_snoc (l : List (Fin 2)) (y : Fin 2) :
    enc (l ++ [y]) = enc l + 2 ^ l.length * y.val := by
  rw [enc_append]; simp

/-- The moves in terms of `lookT` at whole windows, for a state with window `τ`. -/
private theorem rowAt_eq {H τ : Nat} (sp : Split L Lh Lm Ih Im mask H τ) (w d' : Nat) :
    rowAt b bk R wb M Lm Im T (τ % L) (τ / L) w d' =
      rowFin R w (lookT b bk wb M L T d' τ) (lookT b bk wb M L T d' (mask - τ)) := by
  unfold rowAt
  rw [look3_split (b := b) (T := T) (d := d') (τ / L) sp.lo,
    look3_split (b := b) (T := T) (d := d') (Nat.sub Im (τ / L))
      (show Nat.sub Lm (τ % L) < L from sp.flip_lt), sp.eq]
  rw [show Nat.sub Lm (τ % L) + L * Nat.sub Im (τ / L) = mask - τ from sp.flip]

private theorem colMv_eq {H τ : Nat} (sp : Split L Lh Lm Ih Im mask H τ) (d w : Nat) :
    colMv b bk S R wb M Lh Ih T d (τ % L) (τ / L % 2) (τ / L) w =
      colFin S R d w (lookT b bk wb M L T (d / 2) (τ / 2)) (lookT b bk wb M L T (d / 2) (τ / 2 + H)) := by
  unfold colMv
  rw [look3_split (b := b) (T := T) (d := Nat.div d 2) (Nat.div (τ / L) 2)
      (show Nat.add (Nat.div (τ % L) 2) (Nat.mul (τ / L % 2) Lh) < L from sp.half_lt),
    look3_split (b := b) (T := T) (d := Nat.div d 2) (Nat.add (Nat.div (τ / L) 2) Ih)
      (show Nat.add (Nat.div (τ % L) 2) (Nat.mul (τ / L % 2) Lh) < L from sp.half_lt)]
  rw [show Nat.add (Nat.div (τ % L) 2) (Nat.mul (τ / L % 2) Lh) + L * Nat.div (τ / L) 2 = τ / 2
      from sp.half0,
    show Nat.add (Nat.div (τ % L) 2) (Nat.mul (τ / L % 2) Lh) + L * Nat.add (Nat.div (τ / L) 2) Ih =
      τ / 2 + H from sp.half1]
  rfl

private theorem diagAt_eq {H τ : Nat} (sp : Split L Lh Lm Ih Im mask H τ) (w r dd : Nat) :
    diagAt b bk S R wb M Lh Lm Ih Im T (τ % L) (τ / L % 2) (τ / L) w r dd =
      diagFin S R w (r % 2) (lookT b bk wb M L T dd (τ / 2)) (lookT b bk wb M L T dd (τ / 2 + H))
        (lookT b bk wb M L T dd (mask - τ / 2)) (lookT b bk wb M L T dd (H - 1 - τ / 2)) := by
  unfold diagAt
  rw [look3_split (b := b) (T := T) (d := dd) (Nat.div (τ / L) 2)
      (show Nat.add (Nat.div (τ % L) 2) (Nat.mul (τ / L % 2) Lh) < L from sp.half_lt),
    look3_split (b := b) (T := T) (d := dd) (Nat.add (Nat.div (τ / L) 2) Ih)
      (show Nat.add (Nat.div (τ % L) 2) (Nat.mul (τ / L % 2) Lh) < L from sp.half_lt),
    look3_split (b := b) (T := T) (d := dd) (Nat.sub Im (Nat.div (τ / L) 2))
      (show Nat.sub Lm (Nat.add (Nat.div (τ % L) 2) (Nat.mul (τ / L % 2) Lh)) < L from sp.hflip_lt),
    look3_split (b := b) (T := T) (d := dd) (Nat.sub (Nat.sub Ih 1) (Nat.div (τ / L) 2))
      (show Nat.sub Lm (Nat.add (Nat.div (τ % L) 2) (Nat.mul (τ / L % 2) Lh)) < L from sp.hflip_lt)]
  rw [show Nat.add (Nat.div (τ % L) 2) (Nat.mul (τ / L % 2) Lh) + L * Nat.div (τ / L) 2 = τ / 2
      from sp.half0,
    show Nat.add (Nat.div (τ % L) 2) (Nat.mul (τ / L % 2) Lh) + L * Nat.add (Nat.div (τ / L) 2) Ih =
      τ / 2 + H from sp.half1,
    show Nat.sub Lm (Nat.add (Nat.div (τ % L) 2) (Nat.mul (τ / L % 2) Lh)) +
      L * Nat.sub Im (Nat.div (τ / L) 2) = mask - τ / 2 from sp.hflip0,
    show Nat.sub Lm (Nat.add (Nat.div (τ % L) 2) (Nat.mul (τ / L % 2) Lh)) +
      L * Nat.sub (Nat.sub Ih 1) (Nat.div (τ / L) 2) = H - 1 - τ / 2 from sp.hflip1]
  rfl

private theorem rowMv_spec (hmask : mask = 2 ^ b - 1) (hkeep : ∀ y, keep y = keepLow cap y)
    {H : Nat} {t d : List (Fin 2)} {w : Nat} (ht : t.length = b) (hd : d.length = b)
    (sp : Split L Lh Lm Ih Im mask H (enc t))
    (h : rowMv b bk R wb M mask L Lm Im keep T (enc d) (enc t % L) (enc t / L) w = 0) :
    gList b (lookT b bk wb M L T) (t ++ row cap 0 t d) ≠ 0 ∧
    gList b (lookT b bk wb M L T) (t.map flipLetter ++ row cap 0 t d) ≠ 0 ∧
    2 * (w / 4 + R) ≤ gList b (lookT b bk wb M L T) (t ++ row cap 0 t d) / 4 +
      gList b (lookT b bk wb M L T) (t.map flipLetter ++ row cap 0 t d) / 4 := by
  have h' : rowAt b bk R wb M Lm Im T (enc t % L) (enc t / L) w
      (keep (rawRow mask (enc t % L + L * (enc t / L)) (enc d))) = 0 :=
    (litrec (fun d' => rowAt b bk R wb M Lm Im T (enc t % L) (enc t / L) w d') _).symm.trans h
  rw [sp.eq] at h'
  have hrow : keep (rawRow mask (enc t) (enc d)) = enc (row cap 0 t d) := by
    rw [hkeep, enc_row cap t d (by omega), ht, hmask]
  have hlen : (row cap 0 t d).length = b := by rw [row, length_rowAux]; omega
  have hflip : mask - enc t = enc (t.map flipLetter) := by
    rw [enc_flip, ht, hmask]
  rw [hrow, rowAt_eq sp, hflip, ← gList_append (g := lookT b bk wb M L T) ht hlen,
    ← gList_append (g := lookT b bk wb M L T) (t := t.map flipLetter) (by simpa using ht) hlen] at h'
  exact rowFin_spec h'

private theorem colMv_spec (hH : 0 < b) {t1 d1 : Fin 2} {t' d' : List (Fin 2)} {w : Nat}
    (ht : (t1 :: t').length = b) (hd : (d1 :: d').length = b)
    (sp : Split L Lh Lm Ih Im mask (2 ^ (b - 1)) (enc (t1 :: t')))
    (h : colMv b bk S R wb M Lh Ih T (enc (d1 :: d')) (enc (t1 :: t') % L)
      (enc (t1 :: t') / L % 2) (enc (t1 :: t') / L) w = 0) :
    gList b (lookT b bk wb M L T) ((t' ++ [0]) ++ (d' ++ [0])) ≠ 0 ∧
    gList b (lookT b bk wb M L T) ((t' ++ [1]) ++ (d' ++ [0])) ≠ 0 ∧
    2 * (w / 4 + R) ≤ 2 * S * d1.val +
      (gList b (lookT b bk wb M L T) ((t' ++ [0]) ++ (d' ++ [0])) / 4 +
        gList b (lookT b bk wb M L T) ((t' ++ [1]) ++ (d' ++ [0])) / 4) := by
  have hd1 := d1.isLt
  have ht1 := t1.isLt
  have hl : t'.length = b - 1 := by simp at ht; omega
  have hty : ∀ y : Fin 2, (t' ++ [y]).length = b := fun y => by simp at ht ⊢; omega
  have hdy : (d' ++ [(0 : Fin 2)]).length = b := by simp at hd ⊢; omega
  have ed : enc (d1 :: d') / 2 = enc (d' ++ [0]) := by
    rw [enc_snoc]; show (d1.val + 2 * enc d') / 2 = _; simp; omega
  have et : enc (t1 :: t') / 2 = enc (t' ++ [0]) := by
    rw [enc_snoc]; show (t1.val + 2 * enc t') / 2 = _; simp; omega
  have et1 : enc (t' ++ [0]) + 2 ^ (b - 1) = enc (t' ++ [1]) := by
    rw [enc_snoc, enc_snoc, hl]; simp
  have em : enc (d1 :: d') % 2 = d1.val := by
    show (d1.val + 2 * enc d') % 2 = _; omega
  rw [colMv_eq sp, ed, et, et1, ← gList_append (g := lookT b bk wb M L T) (hty 0) hdy,
    ← gList_append (g := lookT b bk wb M L T) (hty 1) hdy] at h
  have := colFin_spec h
  rw [em] at this
  exact this

private theorem diagMv_spec (hmask : mask = 2 ^ b - 1) (hkeep : ∀ y, keep y = keepLow cap y)
    {t1 d1 : Fin 2} {t' d' : List (Fin 2)} {w : Nat}
    (ht : (t1 :: t').length = b) (hd : (d1 :: d').length = b)
    (sp : Split L Lh Lm Ih Im mask (2 ^ (b - 1)) (enc (t1 :: t')))
    (h : diagMv b bk S R wb M mask L Lh Lm Ih Im keep T (enc (d1 :: d')) (enc (t1 :: t') % L)
      (enc (t1 :: t') / L % 2) (enc (t1 :: t') / L) w = 0) :
    gList b (lookT b bk wb M L T) ((t' ++ [0]) ++ diagArm cap 0 t1 t' d1 d') ≠ 0 ∧
    gList b (lookT b bk wb M L T) ((t' ++ [1]) ++ diagArm cap 0 t1 t' d1 d') ≠ 0 ∧
    gList b (lookT b bk wb M L T) ((t' ++ [0]).map flipLetter ++ diagArm cap 0 t1 t' d1 d') ≠ 0 ∧
    gList b (lookT b bk wb M L T) ((t' ++ [1]).map flipLetter ++ diagArm cap 0 t1 t' d1 d') ≠ 0 ∧
    4 * (w / 4 + 2 * R) ≤ 4 * S * diagRew 0 t1 d1 +
      ((gList b (lookT b bk wb M L T) ((t' ++ [0]) ++ diagArm cap 0 t1 t' d1 d') / 4 +
        gList b (lookT b bk wb M L T) ((t' ++ [1]) ++ diagArm cap 0 t1 t' d1 d') / 4) +
       (gList b (lookT b bk wb M L T) ((t' ++ [0]).map flipLetter ++ diagArm cap 0 t1 t' d1 d') / 4 +
        gList b (lookT b bk wb M L T) ((t' ++ [1]).map flipLetter ++ diagArm cap 0 t1 t' d1 d') / 4)) := by
  have h' : diagAt b bk S R wb M Lh Lm Ih Im T (enc (t1 :: t') % L) (enc (t1 :: t') / L % 2)
      (enc (t1 :: t') / L) w
      (rawRow mask (enc (t1 :: t') % L + L * (enc (t1 :: t') / L)) (enc (d1 :: d')))
      (keep (rawRow mask (enc (t1 :: t') % L + L * (enc (t1 :: t') / L)) (enc (d1 :: d')) / 2)) = 0 :=
    (litrec (fun dd => diagAt b bk S R wb M Lh Lm Ih Im T (enc (t1 :: t') % L)
      (enc (t1 :: t') / L % 2) (enc (t1 :: t') / L) w
      (rawRow mask (enc (t1 :: t') % L + L * (enc (t1 :: t') / L)) (enc (d1 :: d'))) dd) _).symm.trans h
  rw [sp.eq] at h'
  have ht1 := t1.isLt
  have hl : t'.length = b - 1 := by simp at ht; omega
  have hl' : d'.length = b - 1 := by simp at hd; omega
  have hb1 : t'.length + 1 = b := by simpa using ht
  obtain ⟨hrew, harm⟩ := enc_diag cap t1 d1 t' d' (by omega)
  rw [hb1, ← hmask] at hrew harm
  have harm' : keep (rawRow mask (enc (t1 :: t')) (enc (d1 :: d')) / 2) =
      enc (diagArm cap 0 t1 t' d1 d') := (hkeep _).trans harm.symm
  have hty : ∀ y : Fin 2, (t' ++ [y]).length = b := fun y => by simp; omega
  have htf : ∀ y : Fin 2, ((t' ++ [y]).map flipLetter).length = b := fun y => by simp; omega
  have hdd : (diagArm cap 0 t1 t' d1 d').length = b := by
    rw [diagArm, List.length_append, length_rowAux]; simp; omega
  have hP : 2 ^ b = 2 * 2 ^ (b - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hlt := enc_lt t'
  rw [hl] at hlt
  have et : enc (t1 :: t') / 2 = enc (t' ++ [0]) := by
    rw [enc_snoc]; show (t1.val + 2 * enc t') / 2 = _; simp; omega
  have et1 : enc (t' ++ [0]) + 2 ^ (b - 1) = enc (t' ++ [1]) := by
    rw [enc_snoc, enc_snoc, hl]; simp
  have ef0 : mask - enc (t' ++ [0]) = enc ((t' ++ [0]).map flipLetter) := by
    rw [enc_flip, hty 0, hmask]
  have ef1 : 2 ^ (b - 1) - 1 - enc (t' ++ [0]) = enc ((t' ++ [1]).map flipLetter) := by
    rw [enc_flip, hty 1, enc_snoc, enc_snoc, hl, hP]
    simp only [Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    omega
  rw [harm', diagAt_eq sp, ← hrew, et, et1, ef0, ef1,
    ← gList_append (g := lookT b bk wb M L T) (hty 0) hdd,
    ← gList_append (g := lookT b bk wb M L T) (hty 1) hdd,
    ← gList_append (g := lookT b bk wb M L T) (htf 0) hdd,
    ← gList_append (g := lookT b bk wb M L T) (htf 1) hdd] at h'
  exact diagFin_spec h'

private theorem rec5 {w a c e bd m : Nat}
    (h : Nat.rec (motive := fun _ => Nat) w (fun m _ => Nat.add bd
      (Nat.rec (motive := fun _ => Nat) a (fun m _ =>
        Nat.rec (motive := fun _ => Nat) c (fun m _ =>
          Nat.rec (motive := fun _ => Nat) e (fun _ _ => 1) m) m) m)) m = 0) (hw : w ≠ 0) :
    bd = 0 ∧ ((m = 1 ∧ a = 0) ∨ (m = 2 ∧ c = 0) ∨ (m = 3 ∧ e = 0)) := by
  rcases m with _ | _ | _ | _ | _
  · exact absurd h hw
  · obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.mp (h : bd + a = 0)
    exact ⟨h0, Or.inl ⟨rfl, h1⟩⟩
  · obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.mp (h : bd + c = 0)
    exact ⟨h0, Or.inr (Or.inl ⟨rfl, h1⟩)⟩
  · obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.mp (h : bd + e = 0)
    exact ⟨h0, Or.inr (Or.inr ⟨rfl, h1⟩)⟩
  · exact absurd (Nat.add_eq_zero_iff.mp (h : bd + 1 = 0)).2 Nat.one_ne_zero

/-- The fast check of a stored state implies the check on lists. -/
theorem rowStepOK_of_stepF (hb : 0 < b) (hmask : mask = 2 ^ b - 1)
    (hkeep : ∀ y, keep y = keepLow cap y)
    {t d : List (Fin 2)} (ht : t.length = b) (hd : d.length = b)
    (sp : Split L Lh Lm Ih Im mask (2 ^ (b - 1)) (enc t)) {w : Nat} (hw : w ≠ 0)
    (h : stepF b bk S R K wb M mask L Lh Lm Ih Im keep T (enc d) (enc t % L) (enc t / L % 2)
      (enc t / L) w = 0) :
    rowStepOK b cap S R K (gList b (lookT b bk wb M L T)) (t ++ d) w = true := by
  obtain ⟨hK, hmv⟩ := rec5 (m := Nat.mod w 4) h hw
  have hK' : w / 4 + R ≤ K := by
    rw [shr2] at hK
    have : w / 4 + R - K = 0 := hK
    omega
  have e1 : (t ++ d).take b = t := by rw [← ht]; exact List.take_left
  have e2 : (t ++ d).drop b = d := by rw [← ht]; exact List.drop_left
  unfold rowStepOK
  rw [e1, e2]
  rcases hmv with ⟨hm, hr⟩ | ⟨hm, hr⟩ | ⟨hm, hr⟩
  · have hm' : w % 4 = 1 := hm
    obtain ⟨n0, n1, hc⟩ := rowMv_spec hmask hkeep ht hd sp hr
    simp only [hm', Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    exact ⟨hK', n0, n1, hc⟩
  · have hm' : w % 4 = 2 := hm
    cases t with
    | nil => exact absurd ht (by simp; omega)
    | cons t1 t' =>
      cases d with
      | nil => exact absurd hd (by simp; omega)
      | cons d1 d' =>
        obtain ⟨n0, n1, hc⟩ := colMv_spec hb ht hd sp hr
        simp only [hm', Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
        exact ⟨hK', n0, n1, hc⟩
  · have hm' : w % 4 = 3 := hm
    cases t with
    | nil => exact absurd ht (by simp; omega)
    | cons t1 t' =>
      cases d with
      | nil => exact absurd hd (by simp; omega)
      | cons d1 d' =>
        obtain ⟨n00, n01, n10, n11, hc⟩ := diagMv_spec hmask hkeep ht hd sp hr
        simp only [hm', Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
        exact ⟨hK', n00, n01, n10, n11, hc⟩

/-- All stored states pass `stepF`: the stored potential is a certificate. -/
theorem rowCert_of_checkF (hk : bk + kk = b) (hkk : 0 < kk) (hmask : mask = 2 ^ b - 1)
    (hM : M = 2 ^ wb) (hL : L = 2 ^ bk) (hLh : Lh = L / 2) (hLm : Lm = L - 1)
    (hIh : Ih = 2 ^ (kk - 1)) (hIm : Im = 2 ^ kk - 1) (hkeep : ∀ y, keep y = keepLow cap y)
    (h : ChunkA bk kk wb (stepF b bk S R K wb M mask L Lh Lm Ih Im keep T) b T 0 1) :
    RowCert cap S R K (memOf b (gList b (lookT b bk wb M L T)))
      (uOf (gList b (lookT b bk wb M L T))) :=
  rowCert_of_check fun key hkey0 => by
    have hlen : key.length = 2 * b := by
      unfold gList at hkey0
      split at hkey0
      · assumption
      · exact absurd rfl hkey0
    have hkey := List.take_append_drop b key
    have ht : (key.take b).length = b := by rw [List.length_take]; omega
    have hd : (key.drop b).length = b := by rw [List.length_drop]; omega
    have hdl := enc_lt (key.drop b)
    have htl := enc_lt (key.take b)
    rw [hd] at hdl
    rw [ht] at htl
    obtain ⟨sp, hi⟩ := split hk hkk hL hLh hLm hIh hIm hmask htl
    have hg : gList b (lookT b bk wb M L T) key =
        slotN wb (getLeaf bk (Trie.sub b T (enc (key.drop b))) (enc (key.take b) % L))
          (enc (key.take b) / L) := by
      simp only [gList, hlen, ↓reduceIte]
      rw [hM]; rfl
    have hc := h (enc (key.drop b)) hdl (enc (key.take b) % L) (hL ▸ sp.lo) (enc (key.take b) / L) hi
    rw [Nat.zero_add, Nat.one_mul, Nat.zero_add, Nat.one_mul, ← hg] at hc
    have := rowStepOK_of_stepF (by omega) hmask hkeep ht hd sp hkey0 hc
    rw [hkey] at this
    exact this

/-- Every window with a flat arm is stored. -/
theorem start_of_checkF
    (h : allPow (fun t => Nat.rec (motive := fun _ => Bool) false (fun _ _ => true)
      (look3 bk wb M (Trie.sub b T 0) (Nat.mod t L) (Nat.div t L))) b 0 1 = true) :
    ∀ x t, t.length = b → memOf b (gList b (lookT b bk wb M L T)) x t (List.replicate b 0) := by
  have hs := allPow_spec _ _ _ _ h
  have key : ∀ t : List (Fin 2), t.length = b →
      gList b (lookT b bk wb M L T) (t ++ List.replicate b 0) ≠ 0 := by
    intro t ht
    rw [gList_append ht (by simp), enc_replicate_zero]
    have := hs (enc t) (ht ▸ enc_lt t)
    simp only [Nat.zero_add, Nat.one_mul] at this
    rw [nrec] at this
    intro h0
    have h0' : look3 bk wb M (Trie.sub b T 0) (Nat.mod (enc t) L) (Nat.div (enc t) L) = 0 := h0
    rw [h0'] at this
    exact Bool.noConfusion this
  intro x t ht
  rcases fin2_cases' x with rfl | rfl
  · exact ⟨ht, key t ht⟩
  · exact ⟨ht, key (t.map flipLetter) (by simpa using ht)⟩

end Stats.Sequences
