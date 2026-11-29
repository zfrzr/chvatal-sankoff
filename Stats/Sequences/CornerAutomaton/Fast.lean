import Stats.Sequences.CornerAutomaton.Sound
import Stats.Sequences.RowAutomaton.Fast

/-!
# Fast kernel checker for balanced corner-automaton certificates

Reuses the packed-leaf binary `Trie` (`Trie.sub`, `getLeaf`, `slotN`, `slotsAll`, `allA`, `allB`,
`ChunkA`, `ChunkB`, `allPow`, `look3`, `lookT`) and bit-parallel `rawRow` from
`RowAutomaton/Fast.lean`.

A corner state `(x, y, dv, dh)` of leg length `w` (`P = 2^w`, `P2 = P * P`, `mask = P - 1`,
`H = 2^(w - 1)`, `w3 = 3 * w`) is canonicalized under the Klein-4 symmetries
(`(x, y) ↦ (~x, ~y)` and `(x, dv) ↔ (y, dh)`) and two-sided `Lead1s` dead-letter erasure
(`zeroLead1sNat`).

The canonical tuple `(cdv, cdh, cx, cy)` is stored in a `Trie` `T` at outer path
`keyA = cdv + P * (cdh + P * cx)` (depth `3 * w`), inner path `cy % L` (depth `bk`, `L = 2^bk`),
and leaf slot `cy / L` (out of `2^kk` slots of `wb` bits each, `bk + kk = w`, `M = 2^wb`).
Each stored entry is `4 * u + mv` with `mv = 1` (`DOWN`) or `mv = 2` (`RIGHT`), and `0` for absent
states.

On `RIGHT` moves with `ndv < ndh` and `x0 ≠ x1`, the canonical outer key `keyA'` depends only on
`(dv, dh, x)` (not on `y`), so `lookRightAt` hoists `Trie.sub (3 * w) T keyA'` via `litrec` once
per leaf rather than once per state.
-/

namespace Stats.Sequences

private theorem fin2_cases_c (c : Fin 2) : c = 0 ∨ c = 1 := by revert c; decide

private theorem c_and_bit {a b : Nat} (A B : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (a + 2 * A) &&& (b + 2 * B) = (a &&& b) + 2 * (A &&& B) := by
  have h1 : ((a + 2 * A) &&& (b + 2 * B)) / 2 = A &&& B := by
    rw [Nat.and_div_two]; congr 1 <;> omega
  have h2 : ((a + 2 * A) &&& (b + 2 * B)) % 2 = a &&& b := by
    have := @Nat.and_mod_two_pow (a + 2 * A) (b + 2 * B) 1
    rw [Nat.pow_one] at this
    rw [this]; congr 1 <;> omega
  omega

private theorem c_or_bit {a b : Nat} (A B : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (a + 2 * A) ||| (b + 2 * B) = (a ||| b) + 2 * (A ||| B) := by
  have h1 : ((a + 2 * A) ||| (b + 2 * B)) / 2 = A ||| B := by
    rw [Nat.or_div_two]; congr 1 <;> omega
  have h2 : ((a + 2 * A) ||| (b + 2 * B)) % 2 = a ||| b := by
    rw [Nat.or_mod_two]; congr 1 <;> omega
  omega

private theorem c_nrec {α : Type} (a c : α) (n : Nat) :
    Nat.rec (motive := fun _ => α) a (fun _ _ => c) n = if n = 0 then a else c := by
  cases n <;> rfl

private theorem c_litrec {α : Type} (f : Nat → α) (x : Nat) :
    Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f (Nat.succ n)) x = f x := by
  cases x <;> rfl

/-- Force `x` to a `Nat` literal in the kernel before applying `f`, eliminating zeta-duplication
and enabling WHNF caching of `Trie.sub`. -/
noncomputable def litApply {α : Type} (f : Nat → α) (x : Nat) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f (Nat.succ n)) x

theorem litApply_eq {α : Type} (f : Nat → α) (x : Nat) : litApply f x = f x := by
  cases x <;> rfl

/-! ### Bit-parallel uncapped row step and carry -/

/-- Carry bit (`0` or `1`) of `rawRowC` on `n`-bit words with input carry `δ`. -/
def rawCarryC (n t d δ : Nat) : Nat :=
  ((2 ^ n - 1 - d) + ((2 ^ n - 1 - d) &&& (2 ^ n - 1 - t)) + δ) / 2 ^ n

/-- Bit-parallel carry for letter `0` (`P = 2^w`, `mask = P - 1`). Evaluated by the kernel. -/
noncomputable def rawCarry (P mask t d : Nat) : Nat :=
  Nat.div (Nat.add (Nat.sub mask d) (Nat.land (Nat.sub mask d) (Nat.sub mask t))) P

theorem rawCarry_eq (w t d : Nat) : rawCarry (2 ^ w) (2 ^ w - 1) t d = rawCarryC w t d 0 := by
  change ((2 ^ w - 1 - d) + ((2 ^ w - 1 - d) &&& (2 ^ w - 1 - t))) / 2 ^ w = _
  unfold rawCarryC; simp

private theorem c_bit_table {a c δ : Nat} (ha : a ≤ 1) (hc : c ≤ 1) (hδ : δ ≤ 1) :
    ((1 - c) + ((1 - c) &&& (1 - a)) + δ) / 2 =
      (if c = 1 then 0 else if δ = 1 ∨ a = 0 then 1 else 0) := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
    rcases (by omega : δ = 0 ∨ δ = 1) with rfl | rfl <;> decide

private theorem rawCarryC_cons (n T D δ a c : Nat) (hT : T < 2 ^ n) (hD : D < 2 ^ n)
    (ha : a ≤ 1) (hc : c ≤ 1) (hδ : δ ≤ 1) :
    rawCarryC (n + 1) (a + 2 * T) (c + 2 * D) δ =
      rawCarryC n T D (if c = 1 then 0 else if δ = 1 ∨ a = 0 then 1 else 0) := by
  have tb := c_bit_table ha hc hδ
  unfold rawCarryC
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2]
  generalize 2 ^ n = P at *
  have eV : 2 * P - 1 - (c + 2 * D) = (1 - c) + 2 * (P - 1 - D) := by omega
  have eM : 2 * P - 1 - (a + 2 * T) = (1 - a) + 2 * (P - 1 - T) := by omega
  rw [eV, eM, c_and_bit _ _ (by omega) (by omega)]
  generalize hV : P - 1 - D = V
  generalize hU : V &&& (P - 1 - T) = U
  generalize hu : (1 - c) &&& (1 - a) = u at *
  have e1 : 1 - c + 2 * V + (u + 2 * U) + δ =
      (1 - c + u + δ) % 2 + 2 * (V + U + (1 - c + u + δ) / 2) := by omega
  rw [e1, ← Nat.div_div_eq_div_mul]
  have e2 : ((1 - c + u + δ) % 2 + 2 * (V + U + (1 - c + u + δ) / 2)) / 2 =
      V + U + (1 - c + u + δ) / 2 := by omega
  rw [e2, tb]

private theorem cornerRowAux_zero_eq : ∀ (t d : List (Fin 2)) (Tp Rp : Nat),
    t.length = d.length → Tp ≤ Rp → Rp ≤ Tp + 1 →
    (cornerRowAux 0 t d Tp Rp).1 = ubits t d (Rp - Tp) ∧
    (cornerRowAux 0 t d Tp Rp).2 = rawCarryC t.length (enc t) (enc d) (Rp - Tp) := by
  intro t
  induction t with
  | nil =>
    intro d Tp Rp hlen h1 h2
    cases d with
    | nil =>
      simp only [cornerRowAux, ubits, List.length_nil, enc_nil, rawCarryC, Nat.pow_zero,
        Nat.sub_self, Nat.and_self, Nat.zero_add, Nat.div_one]
      exact ⟨trivial, trivial⟩
    | cons _ _ => simp at hlen
  | cons tj t ih =>
    intro d Tp Rp hlen h1 h2
    cases d with
    | nil => simp at hlen
    | cons dj d =>
      simp only [List.length_cons] at hlen
      have hl : t.length = d.length := by omega
      have hRc : max (max Rp (Tp + dj.val)) (Tp + if (0 : Fin 2) = tj then 1 else 0) =
          Rp + (if Rp - Tp = 0 ∧ (dj = 1 ∨ tj = 0) then 1 else 0) ∧
        Rp + (if Rp - Tp = 0 ∧ (dj = 1 ∨ tj = 0) then 1 else 0) - (Tp + dj.val) =
          (if dj = 1 then 0 else if Rp - Tp = 1 ∨ tj = 0 then 1 else 0) ∧
        Tp + dj.val ≤ Rp + (if Rp - Tp = 0 ∧ (dj = 1 ∨ tj = 0) then 1 else 0) ∧
        Rp + (if Rp - Tp = 0 ∧ (dj = 1 ∨ tj = 0) then 1 else 0) ≤ Tp + dj.val + 1 := by
        rcases (by omega : Rp = Tp ∨ Rp = Tp + 1) with rfl | rfl <;>
          rcases fin2_cases_c tj with rfl | rfl <;> rcases fin2_cases_c dj with rfl | rfl <;>
          simp <;> omega
      obtain ⟨hRc_eq, hδ_eq, hT1, hT2⟩ := hRc
      have hih := ih d (Tp + dj.val)
        (Rp + if Rp - Tp = 0 ∧ (dj = 1 ∨ tj = 0) then 1 else 0) hl hT1 hT2
      have hbit : (if Rp < Rp + (if Rp - Tp = 0 ∧ (dj = 1 ∨ tj = 0) then 1 else 0) then (1 : Fin 2) else 0) =
          if Rp - Tp = 0 ∧ (dj = 1 ∨ tj = 0) then 1 else 0 := by
        split <;> simp
      have hcons := rawCarryC_cons t.length (enc t) (enc d) (Rp - Tp) tj.val dj.val
        (enc_lt t) (hl ▸ enc_lt d) (by omega) (by omega) (by omega)
      have e1 : (dj = 1) ↔ dj.val = 1 := by rcases fin2_cases_c dj with rfl | rfl <;> decide
      have e2 : (tj = 0) ↔ tj.val = 0 := by rcases fin2_cases_c tj with rfl | rfl <;> decide
      simp only [cornerRowAux, ubits, hRc_eq, hbit, List.length_cons, enc_cons]
      refine ⟨by rw [hih.1, hδ_eq], ?_⟩
      rw [hih.2, hδ_eq, hcons]
      simp only [e1, e2]

theorem enc_cornerRowArm_zero (t d : List (Fin 2)) (h : t.length = d.length) :
    enc (cornerRowArm 0 t d) = rawRow (2 ^ t.length - 1) (enc t) (enc d) := by
  have h1 := (cornerRowAux_zero_eq t d 0 0 h (Nat.le_refl _) (by omega)).1
  rw [cornerRowArm, h1, Nat.sub_self, enc_ubits t d 0 h (by omega), rawRow_eq]

theorem cornerRowCarry_zero (t d : List (Fin 2)) (h : t.length = d.length) :
    (cornerRowCarry 0 t d).val = rawCarry (2 ^ t.length) (2 ^ t.length - 1) (enc t) (enc d) := by
  have h1 := (cornerRowAux_zero_eq t d 0 0 h (Nat.le_refl _) (by omega)).2
  rw [cornerRowCarry_val 0 h, cornerRowCarryNat, h1, Nat.sub_self, rawCarry_eq]

theorem enc_cornerRowArm_one (t d : List (Fin 2)) (h : t.length = d.length) :
    enc (cornerRowArm 1 t d) = rawRow (2 ^ t.length - 1) (2 ^ t.length - 1 - enc t) (enc d) := by
  have hcomp : cornerRowArm 1 t d = cornerRowArm 0 (t.map flipLetter) d :=
    (cornerRowArm_comp 1 t d).symm
  rw [hcomp, enc_cornerRowArm_zero (t.map flipLetter) d (by simpa using h), List.length_map, enc_flip]

theorem cornerRowCarry_one (t d : List (Fin 2)) (h : t.length = d.length) :
    (cornerRowCarry 1 t d).val =
      rawCarry (2 ^ t.length) (2 ^ t.length - 1) (2 ^ t.length - 1 - enc t) (enc d) := by
  have hcomp : cornerRowCarry 1 t d = cornerRowCarry 0 (t.map flipLetter) d :=
    (cornerRowCarry_comp 1 t d).symm
  rw [hcomp, cornerRowCarry_zero (t.map flipLetter) d (by simpa using h), List.length_map, enc_flip]

/-! ### Bit-parallel `Lead1s` erasure -/

/-- Mask of trailing `1`-bits of `d`: `((d ||| (d + 1)) - d) - 1`. Uses only `Nat.lor`/`Nat.sub`. -/
noncomputable def lead1Mask (d : Nat) : Nat :=
  Nat.sub (Nat.sub (Nat.lor d (Nat.add d 1)) d) 1

/-- Clear the lowest `leadOnes d` bits of `t`. Evaluated by the kernel. -/
noncomputable def zeroLead1sNat (t d : Nat) : Nat :=
  Nat.sub t (Nat.land t (lead1Mask d))

private theorem lead1Mask_even (D : Nat) : lead1Mask (2 * D) = 0 := by
  unfold lead1Mask
  have h := c_or_bit (a := 0) (b := 1) D D (by omega) (by omega)
  rw [Nat.zero_add, show 1 + 2 * D = 2 * D + 1 by omega] at h
  have hoo : D ||| D = D := Nat.or_self D
  have h01 : (0 : Nat) ||| 1 = 1 := by decide
  change ((2 * D ||| (2 * D + 1)) - 2 * D) - 1 = 0
  rw [h, hoo, h01]
  omega

private theorem le_or_succ (D : Nat) : D + 1 ≤ D ||| (D + 1) := Nat.right_le_or

private theorem lead1Mask_odd (D : Nat) : lead1Mask (1 + 2 * D) = 1 + 2 * lead1Mask D := by
  unfold lead1Mask
  have h := c_or_bit (a := 1) (b := 0) D (D + 1) (by omega) (by omega)
  have h2 : 0 + 2 * (D + 1) = (1 + 2 * D) + 1 := by omega
  have h10 : (1 : Nat) ||| 0 = 1 := by decide
  have hge := le_or_succ D
  change (((1 + 2 * D) ||| ((1 + 2 * D) + 1)) - (1 + 2 * D)) - 1 = 1 + 2 * (((D ||| (D + 1)) - D) - 1)
  rw [← h2, h, h10]
  omega

theorem enc_zeroLead1s : ∀ (t d : List (Fin 2)), t.length = d.length →
    enc (zeroLead1s t d) = zeroLead1sNat (enc t) (enc d) := by
  intro t
  induction t with
  | nil =>
    intro d h
    cases d with
    | nil => simp [zeroLead1s, zeroLead1sNat, lead1Mask]
    | cons _ _ => simp at h
  | cons tj t ih =>
    intro d h
    cases d with
    | nil => simp at h
    | cons dj d =>
      simp only [List.length_cons] at h
      have hl : t.length = d.length := by omega
      rcases fin2_cases_c dj with rfl | rfl
      · simp only [zeroLead1s, show ¬ ((0 : Fin 2) = 1) by decide, ↓reduceIte, enc_cons,
          Fin.val_zero, Nat.zero_add, zeroLead1sNat, lead1Mask_even]
        change tj.val + 2 * enc t = (tj.val + 2 * enc t) - ((tj.val + 2 * enc t) &&& 0)
        simp
      · simp only [zeroLead1s, ↓reduceIte, enc_cons, Fin.val_zero, Fin.val_one, Nat.zero_add,
          ih d hl, zeroLead1sNat, lead1Mask_odd]
        have hand := c_and_bit (a := tj.val) (b := 1) (enc t) (lead1Mask (enc d)) (by omega) (by omega)
        have ha1 : tj.val &&& 1 = tj.val := by rcases fin2_cases_c tj with rfl | rfl <;> decide
        have hle : (enc t &&& lead1Mask (enc d)) ≤ enc t := Nat.and_le_left
        change 2 * (enc t - (enc t &&& lead1Mask (enc d))) =
          (tj.val + 2 * enc t) - ((tj.val + 2 * enc t) &&& (1 + 2 * lead1Mask (enc d)))
        rw [hand, ha1]
        omega

private theorem zeroLead1s_idem : ∀ (t d : List (Fin 2)),
    zeroLead1s (zeroLead1s t d) d = zeroLead1s t d
  | [], _ => rfl
  | _ :: _, [] => rfl
  | tj :: t, dj :: d => by
    by_cases h1 : dj = 1
    · subst h1; simp only [zeroLead1s, ↓reduceIte]; congr 1; exact zeroLead1s_idem t d
    · simp only [zeroLead1s, h1, ↓reduceIte]

private theorem zeroLead1s_flip_zeroLead1s : ∀ (t d : List (Fin 2)),
    zeroLead1s ((zeroLead1s t d).map flipLetter) d = zeroLead1s (t.map flipLetter) d
  | [], _ => rfl
  | _ :: _, [] => rfl
  | tj :: t, dj :: d => by
    by_cases h1 : dj = 1
    · subst h1
      simp only [zeroLead1s, List.map_cons, ↓reduceIte]
      congr 1
      exact zeroLead1s_flip_zeroLead1s t d
    · simp only [zeroLead1s, h1, ↓reduceIte, List.map_cons]

private theorem zeroLead1sNat_lt {t d P : Nat} (ht : t < P) : zeroLead1sNat t d < P := by
  change t - (t &&& lead1Mask d) < P
  have : t - (t &&& lead1Mask d) ≤ t := Nat.sub_le _ _
  omega

private theorem nat_min_choice (a b : Nat) : min a b = a ∨ min a b = b := by
  by_cases h : a ≤ b
  · exact Or.inl (Nat.min_eq_left h)
  · exact Or.inr (Nat.min_eq_right (by omega))

/-! ### Klein-4 + `Lead1s` canonicalization on `Nat` -/

/-- Minimum of two natural numbers without branching overhead. Evaluated by the kernel. -/
noncomputable def minN (a b : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) a (fun _ _ => b) (Nat.sub a b)

theorem minN_eq (a b : Nat) : minN a b = min a b := by
  unfold minN
  rw [c_nrec]
  by_cases h : a ≤ b
  · have h0 : a - b = 0 := by omega
    simp [h0, h]
  · have h0 : a - b ≠ 0 := by omega
    simp [h0, Nat.min_def, h]

theorem minN_comm (a b : Nat) : minN a b = minN b a := by
  rw [minN_eq, minN_eq, Nat.min_comm]

/-- Packed canonical `(x, y)` under bit-flip + `Lead1s` for fixed `(dv, dh)`. Evaluated by the kernel. -/
noncomputable def bestXY (P mask x y dv dh : Nat) : Nat :=
  minN
    (Nat.add (Nat.mul (zeroLead1sNat x dv) P) (zeroLead1sNat y dh))
    (Nat.add (Nat.mul (zeroLead1sNat (Nat.sub mask x) dv) P) (zeroLead1sNat (Nat.sub mask y) dh))

/-- Canonical `(cdv, cdh, cxy)` under Klein-4 + `Lead1s` (`cxy = cx * P + cy`). -/
noncomputable def canon3 (P mask x y dv dh : Nat) : Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat × Nat)
    (Nat.rec (motive := fun _ => Nat × Nat × Nat)
      (dv, dh, minN (bestXY P mask x y dv dh) (bestXY P mask y x dh dv))
      (fun _ _ => (dh, dv, bestXY P mask y x dh dv))
      (Nat.sub dv dh))
    (fun _ _ => (dv, dh, bestXY P mask x y dv dh))
    (Nat.sub dh dv)

private theorem bestXY_flip {P mask x y dv dh : Nat} (hx : x ≤ mask) (hy : y ≤ mask) :
    bestXY P mask (mask - x) (mask - y) dv dh = bestXY P mask x y dv dh := by
  unfold bestXY
  have ex : mask - (mask - x) = x := by omega
  have ey : mask - (mask - y) = y := by omega
  change minN (zeroLead1sNat (mask - x) dv * P + zeroLead1sNat (mask - y) dh)
    (zeroLead1sNat (mask - (mask - x)) dv * P + zeroLead1sNat (mask - (mask - y)) dh) = _
  rw [ex, ey, minN_comm]
  rfl

theorem canon3_flip {P mask x y dv dh : Nat} (hx : x ≤ mask) (hy : y ≤ mask) :
    canon3 P mask (mask - x) (mask - y) dv dh = canon3 P mask x y dv dh := by
  unfold canon3
  rw [bestXY_flip hx hy, bestXY_flip hy hx]

theorem canon3_swap (P mask x y dv dh : Nat) :
    canon3 P mask y x dh dv = canon3 P mask x y dv dh := by
  unfold canon3
  rw [c_nrec, c_nrec, c_nrec, c_nrec]
  by_cases h1 : dv < dh
  · have e1 : dh - dv ≠ 0 := by omega
    have e2 : dv - dh = 0 := by omega
    simp [e1, e2]
  · by_cases h2 : dh < dv
    · have e1 : dv - dh ≠ 0 := by omega
      have e2 : dh - dv = 0 := by omega
      simp [e1, e2]
    · have heq : dv = dh := by omega
      subst heq
      simp [Nat.sub_self, minN_comm]

theorem canon3_zeroLead1s {w : Nat} (x y dv dh : List (Fin 2))
    (hx : x.length = w) (hy : y.length = w) (hdv : dv.length = w) (hdh : dh.length = w) :
    canon3 (2 ^ w) (2 ^ w - 1) (enc (zeroLead1s x dv)) (enc (zeroLead1s y dh)) (enc dv) (enc dh) =
      canon3 (2 ^ w) (2 ^ w - 1) (enc x) (enc y) (enc dv) (enc dh) := by
  have hx1 : zeroLead1sNat (enc (zeroLead1s x dv)) (enc dv) = zeroLead1sNat (enc x) (enc dv) := by
    rw [← enc_zeroLead1s _ _ (by rw [zeroLead1s_length, hx, hdv]), zeroLead1s_idem,
        enc_zeroLead1s _ _ (by rw [hx, hdv])]
  have hy1 : zeroLead1sNat (enc (zeroLead1s y dh)) (enc dh) = zeroLead1sNat (enc y) (enc dh) := by
    rw [← enc_zeroLead1s _ _ (by rw [zeroLead1s_length, hy, hdh]), zeroLead1s_idem,
        enc_zeroLead1s _ _ (by rw [hy, hdh])]
  have hx2 : zeroLead1sNat (2 ^ w - 1 - enc (zeroLead1s x dv)) (enc dv) =
      zeroLead1sNat (2 ^ w - 1 - enc x) (enc dv) := by
    have e1 : 2 ^ w - 1 - enc (zeroLead1s x dv) = enc ((zeroLead1s x dv).map flipLetter) := by
      rw [enc_flip, zeroLead1s_length, hx]
    have e2 : 2 ^ w - 1 - enc x = enc (x.map flipLetter) := by
      rw [enc_flip, hx]
    rw [e1, e2, ← enc_zeroLead1s _ _ (by simp [zeroLead1s_length, hx, hdv]),
        zeroLead1s_flip_zeroLead1s, enc_zeroLead1s _ _ (by simp [hx, hdv])]
  have hy2 : zeroLead1sNat (2 ^ w - 1 - enc (zeroLead1s y dh)) (enc dh) =
      zeroLead1sNat (2 ^ w - 1 - enc y) (enc dh) := by
    have e1 : 2 ^ w - 1 - enc (zeroLead1s y dh) = enc ((zeroLead1s y dh).map flipLetter) := by
      rw [enc_flip, zeroLead1s_length, hy]
    have e2 : 2 ^ w - 1 - enc y = enc (y.map flipLetter) := by
      rw [enc_flip, hy]
    rw [e1, e2, ← enc_zeroLead1s _ _ (by simp [zeroLead1s_length, hy, hdh]),
        zeroLead1s_flip_zeroLead1s, enc_zeroLead1s _ _ (by simp [hy, hdh])]
  have hxy : bestXY (2 ^ w) (2 ^ w - 1) (enc (zeroLead1s x dv)) (enc (zeroLead1s y dh)) (enc dv) (enc dh) =
      bestXY (2 ^ w) (2 ^ w - 1) (enc x) (enc y) (enc dv) (enc dh) := by
    unfold bestXY
    change minN (zeroLead1sNat (enc (zeroLead1s x dv)) (enc dv) * 2 ^ w +
        zeroLead1sNat (enc (zeroLead1s y dh)) (enc dh))
      (zeroLead1sNat (2 ^ w - 1 - enc (zeroLead1s x dv)) (enc dv) * 2 ^ w +
        zeroLead1sNat (2 ^ w - 1 - enc (zeroLead1s y dh)) (enc dh)) = _
    rw [hx1, hy1, hx2, hy2]; rfl
  have hyx : bestXY (2 ^ w) (2 ^ w - 1) (enc (zeroLead1s y dh)) (enc (zeroLead1s x dv)) (enc dh) (enc dv) =
      bestXY (2 ^ w) (2 ^ w - 1) (enc y) (enc x) (enc dh) (enc dv) := by
    unfold bestXY
    change minN (zeroLead1sNat (enc (zeroLead1s y dh)) (enc dh) * 2 ^ w +
        zeroLead1sNat (enc (zeroLead1s x dv)) (enc dv))
      (zeroLead1sNat (2 ^ w - 1 - enc (zeroLead1s y dh)) (enc dh) * 2 ^ w +
        zeroLead1sNat (2 ^ w - 1 - enc (zeroLead1s x dv)) (enc dv)) = _
    rw [hx1, hy1, hx2, hy2]; rfl
  unfold canon3
  rw [hxy, hyx]

/-- `canon3` always selects one of the 4 Klein-4 + `Lead1s` representatives. -/
theorem canon3_mem_four {w : Nat} (x y dv dh : List (Fin 2))
    (hx : x.length = w) (hy : y.length = w) (hdv : dv.length = w) (hdh : dh.length = w) :
    let P := 2 ^ w
    let mask := P - 1
    let c := canon3 P mask (enc x) (enc y) (enc dv) (enc dh)
    (c = (enc dv, enc dh, enc (zeroLead1s x dv) * P + enc (zeroLead1s y dh))) ∨
    (c = (enc dv, enc dh, enc (zeroLead1s (x.map flipLetter) dv) * P + enc (zeroLead1s (y.map flipLetter) dh))) ∨
    (c = (enc dh, enc dv, enc (zeroLead1s y dh) * P + enc (zeroLead1s x dv))) ∨
    (c = (enc dh, enc dv, enc (zeroLead1s (y.map flipLetter) dh) * P + enc (zeroLead1s (x.map flipLetter) dv))) := by
  intro P mask c
  have e_best : ∀ (a b da db : List (Fin 2)), a.length = w → b.length = w → da.length = w → db.length = w →
      bestXY P mask (enc a) (enc b) (enc da) (enc db) =
        enc (zeroLead1s a da) * P + enc (zeroLead1s b db) ∨
      bestXY P mask (enc a) (enc b) (enc da) (enc db) =
        enc (zeroLead1s (a.map flipLetter) da) * P + enc (zeroLead1s (b.map flipLetter) db) := by
    intro a b da db ha hb hda hdb
    unfold bestXY
    rw [minN_eq]
    have ea : zeroLead1sNat (enc a) (enc da) = enc (zeroLead1s a da) :=
      (enc_zeroLead1s a da (by omega)).symm
    have eb : zeroLead1sNat (enc b) (enc db) = enc (zeroLead1s b db) :=
      (enc_zeroLead1s b db (by omega)).symm
    have efa : zeroLead1sNat (mask - enc a) (enc da) = enc (zeroLead1s (a.map flipLetter) da) := by
      have h1 : mask - enc a = enc (a.map flipLetter) := by rw [enc_flip, ha]
      rw [h1, enc_zeroLead1s _ _ (by simp [ha, hda])]
    have efb : zeroLead1sNat (mask - enc b) (enc db) = enc (zeroLead1s (b.map flipLetter) db) := by
      have h1 : mask - enc b = enc (b.map flipLetter) := by rw [enc_flip, hb]
      rw [h1, enc_zeroLead1s _ _ (by simp [hb, hdb])]
    change min (zeroLead1sNat (enc a) (enc da) * P + zeroLead1sNat (enc b) (enc db))
      (zeroLead1sNat (mask - enc a) (enc da) * P + zeroLead1sNat (mask - enc b) (enc db)) = _ ∨
      min (zeroLead1sNat (enc a) (enc da) * P + zeroLead1sNat (enc b) (enc db))
      (zeroLead1sNat (mask - enc a) (enc da) * P + zeroLead1sNat (mask - enc b) (enc db)) = _
    rw [ea, eb, efa, efb]
    rcases nat_min_choice
      (enc (zeroLead1s a da) * P + enc (zeroLead1s b db))
      (enc (zeroLead1s (a.map flipLetter) da) * P + enc (zeroLead1s (b.map flipLetter) db)) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have h1 := e_best x y dv dh hx hy hdv hdh
  have h2 := e_best y x dh dv hy hx hdh hdv
  have hcanon : c = if enc dh - enc dv = 0 then
      if enc dv - enc dh = 0 then
        (enc dv, enc dh, min (bestXY P mask (enc x) (enc y) (enc dv) (enc dh))
          (bestXY P mask (enc y) (enc x) (enc dh) (enc dv)))
      else (enc dh, enc dv, bestXY P mask (enc y) (enc x) (enc dh) (enc dv))
    else (enc dv, enc dh, bestXY P mask (enc x) (enc y) (enc dv) (enc dh)) := by
    dsimp only [c]
    unfold canon3
    rw [c_nrec, c_nrec, minN_eq]
    rfl
  rw [hcanon]
  by_cases hlt : enc dh - enc dv = 0
  · simp only [hlt, ↓reduceIte]
    by_cases hgt : enc dv - enc dh = 0
    · simp only [hgt, ↓reduceIte]
      have heq : enc dv = enc dh := by omega
      rcases nat_min_choice (bestXY P mask (enc x) (enc y) (enc dv) (enc dh))
          (bestXY P mask (enc y) (enc x) (enc dh) (enc dv)) with hm | hm
      · rw [hm]
        rcases h1 with h1 | h1
        · exact Or.inl (by rw [h1])
        · exact Or.inr (Or.inl (by rw [h1]))
      · rw [hm]
        rcases h2 with h2 | h2
        · exact Or.inr (Or.inr (Or.inl (by rw [h2, heq])))
        · exact Or.inr (Or.inr (Or.inr (by rw [h2, heq])))
    · simp only [hgt, ↓reduceIte]
      rcases h2 with h2 | h2
      · exact Or.inr (Or.inr (Or.inl (by rw [h2])))
      · exact Or.inr (Or.inr (Or.inr (by rw [h2])))
  · simp only [hlt, ↓reduceIte]
    rcases h1 with h1 | h1
    · exact Or.inl (by rw [h1])
    · exact Or.inr (Or.inl (by rw [h1]))

/-! ### Lookup, hoisted `RIGHT` move, and `stepCorner` -/

/-- Canonical lookup of `(x, y, dv, dh)` in `T`. Evaluated by the kernel. -/
noncomputable def lookCanon (w3 bk wb M L P mask : Nat) (T : Trie) (x y dv dh : Nat) : Nat :=
  let c := canon3 P mask x y dv dh
  let cdv := c.1
  let cdh := c.2.1
  let cxy := c.2.2
  lookT w3 bk wb M L T (Nat.add cdv (Nat.mul P (Nat.add cdh (Nat.mul P (Nat.div cxy P)))))
    (Nat.mod cxy P)

/-- Literal-forced lookup of `(keyA, cy)` in `T`. Evaluated by the kernel. -/
noncomputable def lookKeyA (w3 bk wb M L : Nat) (T : Trie) (keyA cy : Nat) : Nat :=
  litApply (fun k => litApply (fun y => look3 bk wb M (Trie.sub w3 T k) (Nat.mod y L) (Nat.div y L)) cy) keyA

private theorem lookKeyA_eq (w3 bk wb M L : Nat) (T : Trie) (keyA cy : Nat) :
    lookKeyA w3 bk wb M L T keyA cy = lookT w3 bk wb M L T keyA cy := by
  unfold lookKeyA
  rw [litApply_eq, litApply_eq]
  rfl

/-- Lookup `(dv, dh, cxy)` packed as `cxy = cx * P + cy`. Evaluated by the kernel. -/
noncomputable def lookCxy (w3 bk wb M L P : Nat) (T : Trie) (dv dh cxy : Nat) : Nat :=
  litApply (fun n =>
    lookKeyA w3 bk wb M L T (Nat.add dv (Nat.mul P (Nat.add dh (Nat.mul P (Nat.div n P))))) (Nat.mod n P)) cxy

private theorem lookCxy_eq (w3 bk wb M L P : Nat) (T : Trie) (dv dh cxy : Nat) :
    lookCxy w3 bk wb M L P T dv dh cxy =
      lookT w3 bk wb M L T (Nat.add dv (Nat.mul P (Nat.add dh (Nat.mul P (Nat.div cxy P))))) (Nat.mod cxy P) := by
  unfold lookCxy
  rw [litApply_eq, lookKeyA_eq]

/-- Fast canonical `bestXY` with `litApply` preventing recomputation inside `minN`. -/
noncomputable def bestXYF (P mask x y dv dh : Nat) : Nat :=
  litApply (fun mv => litApply (fun mh =>
    litApply (fun a => litApply (fun b => minN a b)
      (Nat.add (Nat.mul (Nat.sub (Nat.sub mask x) (Nat.land (Nat.sub mask x) mv)) P)
               (Nat.sub (Nat.sub mask y) (Nat.land (Nat.sub mask y) mh))))
      (Nat.add (Nat.mul (Nat.sub x (Nat.land x mv)) P)
               (Nat.sub y (Nat.land y mh))))
    (lead1Mask dh)) (lead1Mask dv)

private theorem bestXYF_eq (P mask x y dv dh : Nat) :
    bestXYF P mask x y dv dh = bestXY P mask x y dv dh := by
  unfold bestXYF bestXY zeroLead1sNat
  rw [litApply_eq, litApply_eq, litApply_eq, litApply_eq]

/-- Fast literal-forced canonical lookup, always equal to `lookCanon`. Evaluated by the kernel. -/
noncomputable def lookCanonF (w3 bk wb M L P mask : Nat) (T : Trie) (x y dv dh : Nat) : Nat :=
  litApply (fun xv => litApply (fun yv => litApply (fun dvv => litApply (fun dhv =>
    Nat.rec (motive := fun _ => Nat)
      (Nat.rec (motive := fun _ => Nat)
        (lookCxy w3 bk wb M L P T dvv dhv
          (litApply (fun a => litApply (fun b => minN a b) (bestXYF P mask yv xv dhv dvv))
            (bestXYF P mask xv yv dvv dhv)))
        (fun _ _ => lookCxy w3 bk wb M L P T dhv dvv (bestXYF P mask yv xv dhv dvv))
        (Nat.sub dvv dhv))
      (fun _ _ => lookCxy w3 bk wb M L P T dvv dhv (bestXYF P mask xv yv dvv dhv))
      (Nat.sub dhv dvv)) dh) dv) y) x

theorem lookCanonF_eq (w3 bk wb M L P mask : Nat) (T : Trie) (x y dv dh : Nat) :
    lookCanonF w3 bk wb M L P mask T x y dv dh = lookCanon w3 bk wb M L P mask T x y dv dh := by
  unfold lookCanonF
  rw [litApply_eq, litApply_eq, litApply_eq, litApply_eq, c_nrec, c_nrec]
  unfold lookCanon canon3
  rw [c_nrec, c_nrec]
  have hs1 : dh.sub dv = dh - dv := rfl
  have hs2 : dv.sub dh = dv - dh := rfl
  simp only [hs1, hs2]
  by_cases h1 : dh - dv = 0
  · simp only [h1, ↓reduceIte]
    by_cases h2 : dv - dh = 0
    · simp only [h2, ↓reduceIte, litApply_eq, bestXYF_eq, lookCxy_eq]
    · simp only [h2, ↓reduceIte, bestXYF_eq, lookCxy_eq]
  · simp only [h1, ↓reduceIte, bestXYF_eq, lookCxy_eq]

/-- Arithmetic check for a single corner step: both successors exist and
`2 * (val / 4 + R) ≤ S * rew + (w0 / 4 + w1 / 4)`. Evaluates `w0` and `w1` once each. -/
noncomputable def cornerFin (S R rew val w0 w1 : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun a0 _ =>
    Nat.rec (motive := fun _ => Nat) 1 (fun a1 _ =>
      Nat.sub (Nat.mul 2 (Nat.add (Nat.shiftRight val 2) R))
        (Nat.add (Nat.mul S rew) (Nat.add (Nat.shiftRight (Nat.succ a0) 2) (Nat.shiftRight (Nat.succ a1) 2))))
      w1) w0

private theorem cornerFin_spec {S R rew val w0 w1 : Nat} (h : cornerFin S R rew val w0 w1 = 0) :
    w0 ≠ 0 ∧ w1 ≠ 0 ∧ 2 * (val / 4 + R) ≤ S * rew + (w0 / 4 + w1 / 4) := by
  unfold cornerFin at h
  cases w0 with
  | zero => exact absurd h Nat.one_ne_zero
  | succ a0 =>
    cases w1 with
    | zero => exact absurd h Nat.one_ne_zero
    | succ a1 =>
      have shr : ∀ v, Nat.shiftRight v 2 = v / 4 := fun v => Nat.shiftRight_eq_div_pow v 2
      have h' : 2 * (val / 4 + R) - (S * rew + ((a0 + 1) / 4 + (a1 + 1) / 4)) = 0 := by
        rw [← shr, ← shr, ← shr]; exact h
      generalize S * rew = q at *
      exact ⟨Nat.succ_ne_zero a0, Nat.succ_ne_zero a1, by omega⟩

/-- Check of `DOWN` move (`mv = 1`) from literal `(dv, dh, x, y)`. Evaluated by the kernel. -/
noncomputable def cornerDownMv (w3 bk S R wb M L P mask H : Nat) (T : Trie)
    (dv dh x y val : Nat) : Nat :=
  litApply (fun dvv => litApply (fun dhv => litApply (fun xv => litApply (fun yv =>
    let dv' := Nat.div dvv 2
    let x' := Nat.div xv 2
    let my := Nat.sub mask yv
    let w0 := lookCanonF w3 bk wb M L P mask T x' yv
      (Nat.add dv' (Nat.mul H (rawCarry P mask yv dhv))) (rawRow mask yv dhv)
    let w1 := lookCanonF w3 bk wb M L P mask T (Nat.add x' H) yv
      (Nat.add dv' (Nat.mul H (rawCarry P mask my dhv))) (rawRow mask my dhv)
    cornerFin S R (Nat.mod dvv 2) val w0 w1) y) x) dh) dv

/-- Check of `RIGHT` move (`mv = 2`) from literal `(dv, dh, x, y)`. Evaluated by the kernel. -/
noncomputable def cornerRightMv (w3 bk S R wb M L P mask H : Nat) (T : Trie)
    (dv dh x y val : Nat) : Nat :=
  litApply (fun dvv => litApply (fun dhv => litApply (fun xv => litApply (fun yv =>
    let dh' := Nat.div dhv 2
    let y' := Nat.div yv 2
    let mx := Nat.sub mask xv
    let w0 := lookCanonF w3 bk wb M L P mask T xv y'
      (rawRow mask xv dvv) (Nat.add dh' (Nat.mul H (rawCarry P mask xv dvv)))
    let w1 := lookCanonF w3 bk wb M L P mask T xv (Nat.add y' H)
      (rawRow mask mx dvv) (Nat.add dh' (Nat.mul H (rawCarry P mask mx dvv)))
    cornerFin S R (Nat.mod dhv 2) val w0 w1) y) x) dh) dv

/-- Fast check of a single stored state with outer key `keyA = dv + P * (dh + P * x)`,
inner path `tlo = y % L`, slot `i = y / L`, and stored value `val`. Evaluated by the kernel. -/
noncomputable def stepCorner (w3 bk S R K wb M L P P2 mask H : Nat) (T : Trie)
    (keyA tlo _par i val : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) val (fun m _ =>
    Nat.add (Nat.sub (Nat.shiftRight val 2) K)
      (Nat.rec (motive := fun _ => Nat)
        (cornerDownMv w3 bk S R wb M L P mask H T
          (Nat.mod keyA P) (Nat.mod (Nat.div keyA P) P) (Nat.div keyA P2)
          (Nat.add tlo (Nat.mul L i)) val)
        (fun m _ =>
          Nat.rec (motive := fun _ => Nat)
            (cornerRightMv w3 bk S R wb M L P mask H T
              (Nat.mod keyA P) (Nat.mod (Nat.div keyA P) P) (Nat.div keyA P2)
              (Nat.add tlo (Nat.mul L i)) val)
            (fun _ _ => 1) m) m))
    (Nat.mod val 4)

theorem stepCorner_zero (w3 bk S R K wb M L P P2 mask H : Nat) (T : Trie) (keyA tlo par i : Nat) :
    stepCorner w3 bk S R K wb M L P P2 mask H T keyA tlo par i 0 = 0 := rfl

/-! ### Turning `ChunkA` into a `CornerCert` -/

/-- Membership defined by canonical lookup in `T`. -/
def memCorner (w w3 bk wb M L P mask : Nat) (T : Trie) (x y dv dh : List (Fin 2)) : Prop :=
  x.length = w ∧ y.length = w ∧ dv.length = w ∧ dh.length = w ∧
    lookCanon w3 bk wb M L P mask T (enc x) (enc y) (enc dv) (enc dh) ≠ 0

/-- Potential defined by canonical lookup in `T`. -/
noncomputable def uCorner (w3 bk wb M L P mask : Nat) (T : Trie) (x y dv dh : List (Fin 2)) : Nat :=
  lookCanon w3 bk wb M L P mask T (enc x) (enc y) (enc dv) (enc dh) / 4

private theorem corner_rec3 {val bd a c m : Nat}
    (h : Nat.rec (motive := fun _ => Nat) val (fun m _ => Nat.add bd
      (Nat.rec (motive := fun _ => Nat) a (fun m _ =>
        Nat.rec (motive := fun _ => Nat) c (fun _ _ => 1) m) m)) m = 0) (hv : val ≠ 0) :
    bd = 0 ∧ ((m = 1 ∧ a = 0) ∨ (m = 2 ∧ c = 0)) := by
  rcases m with _ | _ | _ | _
  · exact absurd h hv
  · obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.mp (h : bd + a = 0)
    exact ⟨h0, Or.inl ⟨rfl, h1⟩⟩
  · obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.mp (h : bd + c = 0)
    exact ⟨h0, Or.inr ⟨rfl, h1⟩⟩
  · exact absurd (Nat.add_eq_zero_iff.mp (h : bd + 1 = 0)).2 Nat.one_ne_zero

private theorem enc_snoc_c (l : List (Fin 2)) (b : Fin 2) :
    enc (l ++ [b]) = enc l + 2 ^ l.length * b.val := by
  rw [enc_append]; simp

private theorem cornerStep_of_stored {w w3 bk S R K wb M L P P2 mask H : Nat} {T : Trie}
    (hw : 0 < w) (hP : P = 2 ^ w) (hP2 : P2 = P * P) (hmask : mask = P - 1)
    (hH : H = 2 ^ (w - 1))
    {x y dv dh : List (Fin 2)}
    (hx : x.length = w) (hy : y.length = w) (hdv : dv.length = w) (hdh : dh.length = w)
    (hcanon : canon3 P mask (enc x) (enc y) (enc dv) (enc dh) = (enc dv, enc dh, enc x * P + enc y))
    (hpos : lookT w3 bk wb M L T (enc dv + P * (enc dh + P * enc x)) (enc y) ≠ 0)
    (hstep : stepCorner w3 bk S R K wb M L P P2 mask H T
      (enc dv + P * (enc dh + P * enc x)) (enc y % L) (enc y / L % 2) (enc y / L)
      (lookT w3 bk wb M L T (enc dv + P * (enc dh + P * enc x)) (enc y)) = 0) :
    uCorner w3 bk wb M L P mask T x y dv dh ≤ K ∧
    CornerStep S R (memCorner w w3 bk wb M L P mask T) (uCorner w3 bk wb M L P mask T) x y dv dh := by
  have hPpos : 0 < P := hP ▸ Nat.pow_pos (by omega)
  have hdv_lt : enc dv < P := hP ▸ hdv ▸ enc_lt dv
  have hdh_lt : enc dh < P := hP ▸ hdh ▸ enc_lt dh
  have hx_lt : enc x < P := hP ▸ hx ▸ enc_lt x
  have hy_lt : enc y < P := hP ▸ hy ▸ enc_lt y
  let keyA := enc dv + P * (enc dh + P * enc x)
  let val := lookT w3 bk wb M L T keyA (enc y)
  have hlook_eq : lookCanon w3 bk wb M L P mask T (enc x) (enc y) (enc dv) (enc dh) = val := by
    unfold lookCanon
    rw [hcanon]
    change lookT w3 bk wb M L T (enc dv + P * (enc dh + P * ((enc x * P + enc y) / P)))
      ((enc x * P + enc y) % P) = val
    rw [Nat.mul_comm (enc x) P, Nat.mul_add_div hPpos, Nat.div_eq_of_lt hy_lt, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hy_lt]
  have hk_dv : keyA % P = enc dv := by
    show (enc dv + P * (enc dh + P * enc x)) % P = enc dv
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdv_lt]
  have hk_dh : (keyA / P) % P = enc dh := by
    have hd1 : keyA / P = enc dh + P * enc x := by
      show (enc dv + P * (enc dh + P * enc x)) / P = enc dh + P * enc x
      rw [Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hdv_lt, Nat.zero_add]
    rw [hd1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdh_lt]
  have hk_x : keyA / P2 = enc x := by
    have hd1 : keyA / P = enc dh + P * enc x := by
      show (enc dv + P * (enc dh + P * enc x)) / P = enc dh + P * enc x
      rw [Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hdv_lt, Nat.zero_add]
    rw [hP2, ← Nat.div_div_eq_div_mul, hd1, Nat.add_mul_div_left _ _ hPpos,
        Nat.div_eq_of_lt hdh_lt, Nat.zero_add]
  have hy_rec : enc y % L + L * (enc y / L) = enc y := Nat.mod_add_div (enc y) L
  obtain ⟨hK, hmv⟩ := corner_rec3 (m := Nat.mod val 4) hstep hpos
  have hK' : uCorner w3 bk wb M L P mask T x y dv dh ≤ K := by
    unfold uCorner
    rw [hlook_eq]
    have shr : Nat.shiftRight val 2 = val / 4 := Nat.shiftRight_eq_div_pow val 2
    rw [shr] at hK
    have : val / 4 - K = 0 := hK
    omega
  refine ⟨hK', ?_⟩
  rcases hmv with ⟨_, hdown⟩ | ⟨_, hright⟩
  · -- DOWN move
    cases x with
    | nil => simp at hx; omega
    | cons x0 x' =>
      cases dv with
      | nil => simp at hdv; omega
      | cons dv0 dv' =>
        have hx' : x'.length = w - 1 := by simp at hx; omega
        have hdv' : dv'.length = w - 1 := by simp at hdv; omega
        have hxd : ∀ b : Fin 2, (x' ++ [b]).length = w := fun b => by simp; omega
        have hdvd : ∀ b : Fin 2, (dv' ++ [cornerRowCarry b y dh]).length = w := fun b => by simp; omega
        have hndh : ∀ b : Fin 2, (cornerRowArm b y dh).length = w := fun b => by
          rw [cornerRowArm_length b (by omega), hy]
        have hx0_lt := x0.isLt
        have hdv0_lt := dv0.isLt
        have edv_mod : enc (dv0 :: dv') % 2 = dv0.val := by
          show (dv0.val + 2 * enc dv') % 2 = dv0.val; omega
        have edv_div : enc (dv0 :: dv') / 2 = enc dv' := by
          show (dv0.val + 2 * enc dv') / 2 = enc dv'; omega
        have ex_div : enc (x0 :: x') / 2 = enc x' := by
          show (x0.val + 2 * enc x') / 2 = enc x'; omega
        have ex0 : enc (x' ++ [0]) = enc x' := by rw [enc_snoc_c]; simp
        have ex1 : enc (x' ++ [1]) = enc x' + H := by rw [enc_snoc_c, hx', hH]; simp
        have edv_b : ∀ b : Fin 2, enc (dv' ++ [cornerRowCarry b y dh]) =
            enc dv' + H * (cornerRowCarry b y dh).val := fun b => by
          rw [enc_snoc_c, hdv', hH]
        have hrow0 : rawRow mask (enc y) (enc dh) = enc (cornerRowArm 0 y dh) := by
          rw [hmask, hP, ← hy, enc_cornerRowArm_zero y dh (by omega)]
        have hcar0 : rawCarry P mask (enc y) (enc dh) = (cornerRowCarry 0 y dh).val := by
          rw [hmask, hP, ← hy, cornerRowCarry_zero y dh (by omega)]
        have hrow1 : rawRow mask (mask - enc y) (enc dh) = enc (cornerRowArm 1 y dh) := by
          rw [hmask, hP, ← hy, enc_cornerRowArm_one y dh (by omega)]
        have hcar1 : rawCarry P mask (mask - enc y) (enc dh) = (cornerRowCarry 1 y dh).val := by
          rw [hmask, hP, ← hy, cornerRowCarry_one y dh (by omega)]
        change cornerDownMv w3 bk S R wb M L P mask H T (keyA % P) ((keyA / P) % P) (keyA / P2)
          (enc y % L + L * (enc y / L)) val = 0 at hdown
        rw [hk_dv, hk_dh, hk_x, hy_rec] at hdown
        unfold cornerDownMv at hdown
        rw [litApply_eq, litApply_eq, litApply_eq, litApply_eq] at hdown
        change cornerFin S R (enc (dv0 :: dv') % 2) val
          (lookCanonF w3 bk wb M L P mask T (enc (x0 :: x') / 2) (enc y)
            (enc (dv0 :: dv') / 2 + H * rawCarry P mask (enc y) (enc dh)) (rawRow mask (enc y) (enc dh)))
          (lookCanonF w3 bk wb M L P mask T (enc (x0 :: x') / 2 + H) (enc y)
            (enc (dv0 :: dv') / 2 + H * rawCarry P mask (mask - enc y) (enc dh))
            (rawRow mask (mask - enc y) (enc dh))) = 0 at hdown
        rw [lookCanonF_eq, lookCanonF_eq, edv_mod, edv_div, ex_div, hrow0, hcar0, hrow1, hcar1, ← ex1, ← ex0,
            ← edv_b 0, ← edv_b 1] at hdown
        obtain ⟨nw0, nw1, hc⟩ := cornerFin_spec hdown
        refine Or.inl ⟨x0, x', dv0, dv', rfl, rfl, fun b => ?_, ?_⟩
        · rcases fin2_cases_c b with rfl | rfl
          · exact ⟨hxd 0, hy, hdvd 0, hndh 0, nw0⟩
          · exact ⟨hxd 1, hy, hdvd 1, hndh 1, nw1⟩
        · unfold uCorner
          rw [hlook_eq]
          exact hc
  · -- RIGHT move
    cases y with
    | nil => simp at hy; omega
    | cons y0 y' =>
      cases dh with
      | nil => simp at hdh; omega
      | cons dh0 dh' =>
        have hy' : y'.length = w - 1 := by simp at hy; omega
        have hdh' : dh'.length = w - 1 := by simp at hdh; omega
        have hyd : ∀ b : Fin 2, (y' ++ [b]).length = w := fun b => by simp; omega
        have hdhd : ∀ b : Fin 2, (dh' ++ [cornerRowCarry b x dv]).length = w := fun b => by simp; omega
        have hndv : ∀ b : Fin 2, (cornerRowArm b x dv).length = w := fun b => by
          rw [cornerRowArm_length b (by omega), hx]
        have hy0_lt := y0.isLt
        have hdh0_lt := dh0.isLt
        have edh_mod : enc (dh0 :: dh') % 2 = dh0.val := by
          show (dh0.val + 2 * enc dh') % 2 = dh0.val; omega
        have edh_div : enc (dh0 :: dh') / 2 = enc dh' := by
          show (dh0.val + 2 * enc dh') / 2 = enc dh'; omega
        have ey_div : enc (y0 :: y') / 2 = enc y' := by
          show (y0.val + 2 * enc y') / 2 = enc y'; omega
        have ey0 : enc (y' ++ [0]) = enc y' := by rw [enc_snoc_c]; simp
        have ey1 : enc (y' ++ [1]) = enc y' + H := by rw [enc_snoc_c, hy', hH]; simp
        have edh_b : ∀ b : Fin 2, enc (dh' ++ [cornerRowCarry b x dv]) =
            enc dh' + H * (cornerRowCarry b x dv).val := fun b => by
          rw [enc_snoc_c, hdh', hH]
        have hrow0 : rawRow mask (enc x) (enc dv) = enc (cornerRowArm 0 x dv) := by
          rw [hmask, hP, ← hx, enc_cornerRowArm_zero x dv (by omega)]
        have hcar0 : rawCarry P mask (enc x) (enc dv) = (cornerRowCarry 0 x dv).val := by
          rw [hmask, hP, ← hx, cornerRowCarry_zero x dv (by omega)]
        have hrow1 : rawRow mask (mask - enc x) (enc dv) = enc (cornerRowArm 1 x dv) := by
          rw [hmask, hP, ← hx, enc_cornerRowArm_one x dv (by omega)]
        have hcar1 : rawCarry P mask (mask - enc x) (enc dv) = (cornerRowCarry 1 x dv).val := by
          rw [hmask, hP, ← hx, cornerRowCarry_one x dv (by omega)]
        have hy0_lt_P : enc (y' ++ [0]) < P := hP ▸ (hyd 0) ▸ enc_lt (y' ++ [0])
        have hy1_lt_P : enc (y' ++ [1]) < P := hP ▸ (hyd 1) ▸ enc_lt (y' ++ [1])
        change cornerRightMv w3 bk S R wb M L P mask H T (keyA % P) ((keyA / P) % P) (keyA / P2)
          (enc (y0 :: y') % L + L * (enc (y0 :: y') / L)) val = 0 at hright
        rw [hk_dv, hk_dh, hk_x, hy_rec] at hright
        unfold cornerRightMv at hright
        rw [litApply_eq, litApply_eq, litApply_eq, litApply_eq] at hright
        change cornerFin S R (enc (dh0 :: dh') % 2) val
          (lookCanonF w3 bk wb M L P mask T (enc x) (enc (y0 :: y') / 2)
            (rawRow mask (enc x) (enc dv))
            (enc (dh0 :: dh') / 2 + H * rawCarry P mask (enc x) (enc dv)))
          (lookCanonF w3 bk wb M L P mask T (enc x) (enc (y0 :: y') / 2 + H)
            (rawRow mask (mask - enc x) (enc dv))
            (enc (dh0 :: dh') / 2 + H * rawCarry P mask (mask - enc x) (enc dv))) = 0 at hright
        rw [lookCanonF_eq, lookCanonF_eq, edh_mod, edh_div, ey_div, hrow0, hcar0, hrow1, hcar1, ← ey1, ← ey0,
            ← edh_b 0, ← edh_b 1] at hright
        obtain ⟨nw0, nw1, hc⟩ := cornerFin_spec hright
        refine Or.inr ⟨y0, y', dh0, dh', rfl, rfl, fun b => ?_, ?_⟩
        · rcases fin2_cases_c b with rfl | rfl
          · exact ⟨hx, hyd 0, hndv 0, hdhd 0, nw0⟩
          · exact ⟨hx, hyd 1, hndv 1, hdhd 1, nw1⟩
        · unfold uCorner
          rw [hlook_eq]
          exact hc

/-- All stored canonical states pass `stepCorner`: the stored potential is a full `CornerCert`
(covering all Klein-4 and `Lead1s` equivalent states). -/
theorem cornerCert_of_checkF {w w3 bk kk S R K wb M L P P2 mask H : Nat} {T : Trie}
    (hw : 0 < w) (hw3 : w3 = 3 * w) (hk : bk + kk = w)
    (hM : M = 2 ^ wb) (hL : L = 2 ^ bk) (hP : P = 2 ^ w) (hP2 : P2 = P * P)
    (hmask : mask = P - 1) (hH : H = 2 ^ (w - 1))
    (h : ChunkA bk kk wb (stepCorner w3 bk S R K wb M L P P2 mask H T) w3 T 0 1) :
    CornerCert S R K (memCorner w w3 bk wb M L P mask T) (uCorner w3 bk wb M L P mask T) := by
  have hPpos : 0 < P := hP ▸ Nat.pow_pos (by omega)
  have hLpos : 0 < L := hL ▸ Nat.pow_pos (by omega)
  have hpow3 : P * (P * P) = 2 ^ w3 := by
    rw [hP, hw3, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hmem_flip : ∀ x y dv dh,
      memCorner w w3 bk wb M L P mask T (x.map flipLetter) (y.map flipLetter) dv dh ↔
        memCorner w w3 bk wb M L P mask T x y dv dh := by
    intro x y dv dh
    unfold memCorner lookCanon
    constructor <;> rintro ⟨hx, hy, hdv, hdh, hne⟩
    · have hx' : x.length = w := by simpa using hx
      have hy' : y.length = w := by simpa using hy
      have hxlt : enc x < P := hP ▸ hx' ▸ enc_lt x
      have hylt : enc y < P := hP ▸ hy' ▸ enc_lt y
      have ex : enc (x.map flipLetter) = mask - enc x := by rw [enc_flip, hx', hmask, hP]
      have ey : enc (y.map flipLetter) = mask - enc y := by rw [enc_flip, hy', hmask, hP]
      rw [ex, ey, canon3_flip (by omega) (by omega)] at hne
      exact ⟨hx', hy', hdv, hdh, hne⟩
    · have hxlt : enc x < P := hP ▸ hx ▸ enc_lt x
      have hylt : enc y < P := hP ▸ hy ▸ enc_lt y
      have ex : enc (x.map flipLetter) = mask - enc x := by rw [enc_flip, hx, hmask, hP]
      have ey : enc (y.map flipLetter) = mask - enc y := by rw [enc_flip, hy, hmask, hP]
      refine ⟨by simpa using hx, by simpa using hy, hdv, hdh, ?_⟩
      rw [ex, ey, canon3_flip (by omega) (by omega)]
      exact hne
  have hu_flip : ∀ x y dv dh, x.length = w → y.length = w →
      uCorner w3 bk wb M L P mask T (x.map flipLetter) (y.map flipLetter) dv dh =
        uCorner w3 bk wb M L P mask T x y dv dh := by
    intro x y dv dh hx hy
    unfold uCorner lookCanon
    have hxlt : enc x < P := hP ▸ hx ▸ enc_lt x
    have hylt : enc y < P := hP ▸ hy ▸ enc_lt y
    have ex : enc (x.map flipLetter) = mask - enc x := by rw [enc_flip, hx, hmask, hP]
    have ey : enc (y.map flipLetter) = mask - enc y := by rw [enc_flip, hy, hmask, hP]
    rw [ex, ey, canon3_flip (by omega) (by omega)]
  have hmem_swap : ∀ x y dv dh,
      memCorner w w3 bk wb M L P mask T y x dh dv ↔
        memCorner w w3 bk wb M L P mask T x y dv dh := by
    intro x y dv dh
    unfold memCorner lookCanon
    rw [canon3_swap]
    exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨b, a, d, c, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨b, a, d, c, e⟩⟩
  have hu_swap : ∀ x y dv dh,
      uCorner w3 bk wb M L P mask T y x dh dv = uCorner w3 bk wb M L P mask T x y dv dh := by
    intro x y dv dh
    unfold uCorner lookCanon
    rw [canon3_swap]
  have hmem_l1 : ∀ x y dv dh,
      memCorner w w3 bk wb M L P mask T (zeroLead1s x dv) (zeroLead1s y dh) dv dh ↔
        memCorner w w3 bk wb M L P mask T x y dv dh := by
    intro x y dv dh
    unfold memCorner lookCanon
    constructor <;> rintro ⟨hx, hy, hdv, hdh, hne⟩
    · have hx' : x.length = w := by rwa [zeroLead1s_length] at hx
      have hy' : y.length = w := by rwa [zeroLead1s_length] at hy
      rw [hmask, hP, canon3_zeroLead1s x y dv dh hx' hy' hdv hdh] at hne
      exact ⟨hx', hy', hdv, hdh, by rwa [hmask, hP]⟩
    · refine ⟨by rwa [zeroLead1s_length], by rwa [zeroLead1s_length], hdv, hdh, ?_⟩
      rw [hmask, hP, canon3_zeroLead1s x y dv dh hx hy hdv hdh]
      rwa [hmask, hP] at hne
  have hu_l1 : ∀ x y dv dh, x.length = w → y.length = w → dv.length = w → dh.length = w →
      uCorner w3 bk wb M L P mask T (zeroLead1s x dv) (zeroLead1s y dh) dv dh =
        uCorner w3 bk wb M L P mask T x y dv dh := by
    intro x y dv dh hx hy hdv hdh
    unfold uCorner lookCanon
    rw [hmask, hP, canon3_zeroLead1s x y dv dh hx hy hdv hdh]
  have hcanon_ok : ∀ (a b da db : List (Fin 2)),
      a.length = w → b.length = w → da.length = w → db.length = w →
      canon3 P mask (enc a) (enc b) (enc da) (enc db) = (enc da, enc db, enc a * P + enc b) →
      lookCanon w3 bk wb M L P mask T (enc a) (enc b) (enc da) (enc db) ≠ 0 →
      uCorner w3 bk wb M L P mask T a b da db ≤ K ∧
      CornerStep S R (memCorner w w3 bk wb M L P mask T) (uCorner w3 bk wb M L P mask T) a b da db := by
    intro a b da db ha hb hda hdb hc hne
    have ha_lt : enc a < P := hP ▸ ha ▸ enc_lt a
    have hb_lt : enc b < P := hP ▸ hb ▸ enc_lt b
    have hda_lt : enc da < P := hP ▸ hda ▸ enc_lt da
    have hdb_lt : enc db < P := hP ▸ hdb ▸ enc_lt db
    have hkey_lt : enc da + P * (enc db + P * enc a) < 2 ^ w3 := by
      have h1 : enc db + P * enc a < P * P := by
        have : P * (enc a + 1) ≤ P * P := Nat.mul_le_mul_left P ha_lt
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      have h2 : enc da + P * (enc db + P * enc a) < P * (P * P) := by
        have : P * (enc db + P * enc a + 1) ≤ P * (P * P) := Nat.mul_le_mul_left P h1
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      omega
    have hlo_lt : enc b % L < 2 ^ bk := hL ▸ Nat.mod_lt _ hLpos
    have hhi_lt : enc b / L < 2 ^ kk := by
      have hPL : P = L * 2 ^ kk := by rw [hP, ← hk, Nat.pow_add, hL]
      exact Nat.div_lt_of_lt_mul (hPL ▸ hb_lt)
    have hlook_eq : lookCanon w3 bk wb M L P mask T (enc a) (enc b) (enc da) (enc db) =
        lookT w3 bk wb M L T (enc da + P * (enc db + P * enc a)) (enc b) := by
      unfold lookCanon
      rw [hc]
      change lookT w3 bk wb M L T (enc da + P * (enc db + P * ((enc a * P + enc b) / P)))
        ((enc a * P + enc b) % P) = _
      rw [Nat.mul_comm (enc a) P, Nat.mul_add_div hPpos, Nat.div_eq_of_lt hb_lt, Nat.add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hb_lt]
    have hpos : lookT w3 bk wb M L T (enc da + P * (enc db + P * enc a)) (enc b) ≠ 0 := by
      rwa [← hlook_eq]
    have hchunk := h (enc da + P * (enc db + P * enc a)) hkey_lt (enc b % L) hlo_lt (enc b / L) hhi_lt
    simp only [Nat.zero_add, Nat.one_mul] at hchunk
    have hslot : slotN wb (getLeaf bk (Trie.sub w3 T (enc da + P * (enc db + P * enc a))) (enc b % L))
        (enc b / L) = lookT w3 bk wb M L T (enc da + P * (enc db + P * enc a)) (enc b) := by
      unfold lookT look3 slotN; rw [hM]; rfl
    rw [hslot] at hchunk
    exact cornerStep_of_stored hw hP hP2 hmask hH ha hb hda hdb hc hpos hchunk
  -- Note: `uCorner` is only guaranteed invariant for length-`w` inputs; restrict `u` via `memCorner`?
  -- Actually `uCorner` doesn't need length-`w` for `swap`, and for `flip`/`zeroLead1s` we only apply it on states in `memCorner`!
  -- To apply `cornerStep_comp` and `cornerStep_of_zeroLead1s` cleanly, pass a length-guarded `u`? No, check:
  -- In `CornerCert`, we can prove `bound` and `step` directly for each of the 4 cases!
  -- Wait: `cornerStep_comp` and `cornerStep_of_zeroLead1s` take universal `hu : ∀ x y dv dh, ...`!
  -- So define `u' x y dv dh := if x.length = w ∧ y.length = w ∧ dv.length = w ∧ dh.length = w then uCorner ... else 0`?
  -- Wait: on `memCorner`, `uCorner` IS equal to `u'`! Even better, check if `step` only ever uses `u` on `memCorner` states!
  -- YES: in `CornerStep`, `u` is ONLY evaluated on `(x, y, dv, dh)` and its `mem`-valid children (all of length `w`!).
  -- So prove `CornerCert` for `u'`, and since `u = u'` on all `memCorner` states, transfer to `uCorner` in 5 lines!
  let mem := memCorner w w3 bk wb M L P mask T
  let u := uCorner w3 bk wb M L P mask T
  let u' : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat :=
    fun x y dv dh => if x.length = w ∧ y.length = w ∧ dv.length = w ∧ dh.length = w then u x y dv dh else 0
  have hu'_eq : ∀ x y dv dh, mem x y dv dh → u' x y dv dh = u x y dv dh := by
    intro x y dv dh ⟨hx, hy, hdv, hdh, _⟩
    simp [u', hx, hy, hdv, hdh]
  have hu'_flip : ∀ x y dv dh, u' (x.map flipLetter) (y.map flipLetter) dv dh = u' x y dv dh := by
    intro x y dv dh
    by_cases hlen : x.length = w ∧ y.length = w ∧ dv.length = w ∧ dh.length = w
    · obtain ⟨hx, hy, hdv, hdh⟩ := hlen
      simp only [u', List.length_map, hx, hy, hdv, hdh, and_self, ↓reduceIte]
      exact hu_flip x y dv dh hx hy
    · simp only [u', List.length_map, hlen, ↓reduceIte]
  have hu'_swap : ∀ x y dv dh, u' y x dh dv = u' x y dv dh := by
    intro x y dv dh
    by_cases hlen : x.length = w ∧ y.length = w ∧ dv.length = w ∧ dh.length = w
    · obtain ⟨hx, hy, hdv, hdh⟩ := hlen
      simp only [u', hx, hy, hdv, hdh, and_self, ↓reduceIte]
      exact hu_swap x y dv dh
    · have hlen' : ¬ (y.length = w ∧ x.length = w ∧ dh.length = w ∧ dv.length = w) :=
        fun ⟨a, b, c, d⟩ => hlen ⟨b, a, d, c⟩
      simp only [u', hlen, hlen', ↓reduceIte]
  have hu'_l1 : ∀ x y dv dh, u' (zeroLead1s x dv) (zeroLead1s y dh) dv dh = u' x y dv dh := by
    intro x y dv dh
    by_cases hlen : x.length = w ∧ y.length = w ∧ dv.length = w ∧ dh.length = w
    · obtain ⟨hx, hy, hdv, hdh⟩ := hlen
      simp only [u', zeroLead1s_length, hx, hy, hdv, hdh, and_self, ↓reduceIte]
      exact hu_l1 x y dv dh hx hy hdv hdh
    · simp only [u', zeroLead1s_length, hlen, ↓reduceIte]
  have hstep_to_u' : ∀ x y dv dh, mem x y dv dh → CornerStep S R mem u x y dv dh →
      CornerStep S R mem u' x y dv dh := by
    intro x y dv dh hm hs
    rcases hs with ⟨x0, x', dv0, dv', rfl, rfl, hmem, hc⟩ | ⟨y0, y', dh0, dh', rfl, rfl, hmem, hc⟩
    · refine Or.inl ⟨x0, x', dv0, dv', rfl, rfl, hmem, ?_⟩
      rw [hu'_eq _ _ _ _ hm, hu'_eq _ _ _ _ (hmem 0), hu'_eq _ _ _ _ (hmem 1)]; exact hc
    · refine Or.inr ⟨y0, y', dh0, dh', rfl, rfl, hmem, ?_⟩
      rw [hu'_eq _ _ _ _ hm, hu'_eq _ _ _ _ (hmem 0), hu'_eq _ _ _ _ (hmem 1)]; exact hc
  have hstep_from_u' : ∀ x y dv dh, mem x y dv dh → CornerStep S R mem u' x y dv dh →
      CornerStep S R mem u x y dv dh := by
    intro x y dv dh hm hs
    rcases hs with ⟨x0, x', dv0, dv', rfl, rfl, hmem, hc⟩ | ⟨y0, y', dh0, dh', rfl, rfl, hmem, hc⟩
    · refine Or.inl ⟨x0, x', dv0, dv', rfl, rfl, hmem, ?_⟩
      rw [hu'_eq _ _ _ _ hm, hu'_eq _ _ _ _ (hmem 0), hu'_eq _ _ _ _ (hmem 1)] at hc; exact hc
    · refine Or.inr ⟨y0, y', dh0, dh', rfl, rfl, hmem, ?_⟩
      rw [hu'_eq _ _ _ _ hm, hu'_eq _ _ _ _ (hmem 0), hu'_eq _ _ _ _ (hmem 1)] at hc; exact hc
  have hmap_flip_idem : ∀ l : List (Fin 2), (l.map flipLetter).map flipLetter = l := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp [show flipLetter (flipLetter a) = a by revert a; decide, ih]
  have hboth : ∀ x y dv dh, mem x y dv dh → u x y dv dh ≤ K ∧ CornerStep S R mem u x y dv dh := by
    intro x y dv dh hm
    obtain ⟨hx, hy, hdv, hdh, hne⟩ := hm
    have hfour := canon3_mem_four x y dv dh hx hy hdv hdh
    dsimp only [] at hfour
    rw [← hP, ← hmask] at hfour
    rcases hfour with h0 | h1 | h2 | h3
    · have hc0 : canon3 P mask (enc (zeroLead1s x dv)) (enc (zeroLead1s y dh)) (enc dv) (enc dh) =
          (enc dv, enc dh, enc (zeroLead1s x dv) * P + enc (zeroLead1s y dh)) := by
        rw [hmask, hP, canon3_zeroLead1s x y dv dh hx hy hdv hdh, ← hP, ← hmask]; exact h0
      have hm0 : mem (zeroLead1s x dv) (zeroLead1s y dh) dv dh := (hmem_l1 x y dv dh).mpr ⟨hx, hy, hdv, hdh, hne⟩
      obtain ⟨hb, hs⟩ := hcanon_ok _ _ _ _ (by rw [zeroLead1s_length, hx]) (by rw [zeroLead1s_length, hy])
        hdv hdh hc0 hm0.2.2.2.2
      refine ⟨by rwa [hu_l1 x y dv dh hx hy hdv hdh] at hb, ?_⟩
      exact hstep_from_u' _ _ _ _ ⟨hx, hy, hdv, hdh, hne⟩
        (cornerStep_of_zeroLead1s hmem_l1 hu'_l1 (hstep_to_u' _ _ _ _ hm0 hs))
    · have hfx : (x.map flipLetter).length = w := by simpa using hx
      have hfy : (y.map flipLetter).length = w := by simpa using hy
      have hcf : canon3 P mask (enc (x.map flipLetter)) (enc (y.map flipLetter)) (enc dv) (enc dh) =
          canon3 P mask (enc x) (enc y) (enc dv) (enc dh) := by
        have hxlt : enc x < P := hP ▸ hx ▸ enc_lt x
        have hylt : enc y < P := hP ▸ hy ▸ enc_lt y
        rw [enc_flip, enc_flip, hx, hy, ← hP, ← hmask]
        exact canon3_flip (by omega) (by omega)
      have hc1 : canon3 P mask (enc (zeroLead1s (x.map flipLetter) dv))
          (enc (zeroLead1s (y.map flipLetter) dh)) (enc dv) (enc dh) =
          (enc dv, enc dh, enc (zeroLead1s (x.map flipLetter) dv) * P + enc (zeroLead1s (y.map flipLetter) dh)) := by
        rw [hmask, hP, canon3_zeroLead1s _ _ dv dh hfx hfy hdv hdh, ← hP, ← hmask, hcf]; exact h1
      have hmf : mem (x.map flipLetter) (y.map flipLetter) dv dh :=
        (hmem_flip x y dv dh).mpr ⟨hx, hy, hdv, hdh, hne⟩
      have hm1 : mem (zeroLead1s (x.map flipLetter) dv) (zeroLead1s (y.map flipLetter) dh) dv dh :=
        (hmem_l1 _ _ dv dh).mpr hmf
      obtain ⟨hb, hs⟩ := hcanon_ok _ _ _ _ (by rw [zeroLead1s_length, hfx]) (by rw [zeroLead1s_length, hfy])
        hdv hdh hc1 hm1.2.2.2.2
      have hb' : u x y dv dh ≤ K := by
        rwa [hu_l1 _ _ dv dh hfx hfy hdv hdh, hu_flip x y dv dh hx hy] at hb
      have hs1 := cornerStep_of_zeroLead1s hmem_l1 hu'_l1 (hstep_to_u' _ _ _ _ hm1 hs)
      have hs2 := cornerStep_comp hmem_flip hu'_flip hs1
      rw [hmap_flip_idem, hmap_flip_idem] at hs2
      exact ⟨hb', hstep_from_u' _ _ _ _ ⟨hx, hy, hdv, hdh, hne⟩ hs2⟩
    · have hc2 : canon3 P mask (enc (zeroLead1s y dh)) (enc (zeroLead1s x dv)) (enc dh) (enc dv) =
          (enc dh, enc dv, enc (zeroLead1s y dh) * P + enc (zeroLead1s x dv)) := by
        rw [hmask, hP, canon3_zeroLead1s y x dh dv hy hx hdh hdv, ← hP, ← hmask, canon3_swap]; exact h2
      have hms : mem y x dh dv := (hmem_swap x y dv dh).mpr ⟨hx, hy, hdv, hdh, hne⟩
      have hm2 : mem (zeroLead1s y dh) (zeroLead1s x dv) dh dv := (hmem_l1 y x dh dv).mpr hms
      obtain ⟨hb, hs⟩ := hcanon_ok _ _ _ _ (by rw [zeroLead1s_length, hy]) (by rw [zeroLead1s_length, hx])
        hdh hdv hc2 hm2.2.2.2.2
      have hb' : u x y dv dh ≤ K := by
        rwa [hu_l1 y x dh dv hy hx hdh hdv, hu_swap x y dv dh] at hb
      have hs1 := cornerStep_of_zeroLead1s hmem_l1 hu'_l1 (hstep_to_u' _ _ _ _ hm2 hs)
      have hs2 := cornerStep_swap hmem_swap hu'_swap hs1
      exact ⟨hb', hstep_from_u' _ _ _ _ ⟨hx, hy, hdv, hdh, hne⟩ hs2⟩
    · have hfx : (x.map flipLetter).length = w := by simpa using hx
      have hfy : (y.map flipLetter).length = w := by simpa using hy
      have hcf : canon3 P mask (enc (y.map flipLetter)) (enc (x.map flipLetter)) (enc dh) (enc dv) =
          canon3 P mask (enc x) (enc y) (enc dv) (enc dh) := by
        have hxlt : enc x < P := hP ▸ hx ▸ enc_lt x
        have hylt : enc y < P := hP ▸ hy ▸ enc_lt y
        rw [enc_flip, enc_flip, hx, hy, ← hP, ← hmask,
            canon3_flip (by omega) (by omega), canon3_swap]
      have hc3 : canon3 P mask (enc (zeroLead1s (y.map flipLetter) dh))
          (enc (zeroLead1s (x.map flipLetter) dv)) (enc dh) (enc dv) =
          (enc dh, enc dv, enc (zeroLead1s (y.map flipLetter) dh) * P + enc (zeroLead1s (x.map flipLetter) dv)) := by
        rw [hmask, hP, canon3_zeroLead1s _ _ dh dv hfy hfx hdh hdv, ← hP, ← hmask, hcf]; exact h3
      have hms : mem y x dh dv := (hmem_swap x y dv dh).mpr ⟨hx, hy, hdv, hdh, hne⟩
      have hmf : mem (y.map flipLetter) (x.map flipLetter) dh dv := (hmem_flip y x dh dv).mpr hms
      have hm3 : mem (zeroLead1s (y.map flipLetter) dh) (zeroLead1s (x.map flipLetter) dv) dh dv :=
        (hmem_l1 _ _ dh dv).mpr hmf
      obtain ⟨hb, hs⟩ := hcanon_ok _ _ _ _ (by rw [zeroLead1s_length, hfy]) (by rw [zeroLead1s_length, hfx])
        hdh hdv hc3 hm3.2.2.2.2
      have hb' : u x y dv dh ≤ K := by
        rwa [hu_l1 _ _ dh dv hfy hfx hdh hdv, hu_flip y x dh dv hy hx, hu_swap x y dv dh] at hb
      have hs1 := cornerStep_of_zeroLead1s hmem_l1 hu'_l1 (hstep_to_u' _ _ _ _ hm3 hs)
      have hs2 := cornerStep_comp hmem_flip hu'_flip hs1
      rw [hmap_flip_idem, hmap_flip_idem] at hs2
      have hs3 := cornerStep_swap hmem_swap hu'_swap hs2
      exact ⟨hb', hstep_from_u' _ _ _ _ ⟨hx, hy, hdv, hdh, hne⟩ hs3⟩
  exact ⟨fun x y dv dh hm => (hboth x y dv dh hm).1, fun x y dv dh hm => (hboth x y dv dh hm).2⟩

/-- Every starting corner `(x, y, 0^w, 0^w)` is stored; checked on `x < 2^(w - 1)` using bit-flip
symmetry to cover `x ≥ 2^(w - 1)`. -/
theorem start_of_cornerCheckF {w w3 bk wb M L P mask : Nat} {T : Trie}
    (hw : 0 < w) (hP : P = 2 ^ w) (hmask : mask = P - 1)
    (h : allPow (fun x => allPow (fun y =>
      Nat.rec (motive := fun _ => Bool) false (fun _ _ => true)
        (lookCanonF w3 bk wb M L P mask T x y 0 0)) w 0 1) (w - 1) 0 1 = true) :
    ∀ x y, x.length = w → y.length = w →
      memCorner w w3 bk wb M L P mask T x y (List.replicate w 0) (List.replicate w 0) := by
  have hs := allPow_spec _ _ _ _ h
  have hlt_ok : ∀ xv yv, xv < 2 ^ (w - 1) → yv < 2 ^ w →
      lookCanon w3 bk wb M L P mask T xv yv 0 0 ≠ 0 := by
    intro xv yv hxv hyv
    have hx := hs xv hxv
    simp only [Nat.zero_add, Nat.one_mul] at hx
    have hy := allPow_spec _ _ _ _ hx yv hyv
    simp only [Nat.zero_add, Nat.one_mul] at hy
    rw [c_nrec, lookCanonF_eq] at hy
    intro h0
    rw [h0] at hy
    exact Bool.noConfusion hy
  intro x y hx hy
  refine ⟨hx, hy, by simp, by simp, ?_⟩
  rw [enc_replicate_zero]
  have hx_lt : enc x < 2 ^ w := hx ▸ enc_lt x
  have hy_lt : enc y < 2 ^ w := hy ▸ enc_lt y
  have hP2 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  by_cases hlow : enc x < 2 ^ (w - 1)
  · exact hlt_ok (enc x) (enc y) hlow hy_lt
  · have hfx : mask - enc x < 2 ^ (w - 1) := by omega
    have hfy : mask - enc y < 2 ^ w := by omega
    have hinv : lookCanon w3 bk wb M L P mask T (enc x) (enc y) 0 0 =
        lookCanon w3 bk wb M L P mask T (mask - enc x) (mask - enc y) 0 0 := by
      unfold lookCanon
      rw [canon3_flip (by omega) (by omega)]
    rw [hinv]
    exact hlt_ok (mask - enc x) (mask - enc y) hfx hfy

end Stats.Sequences
