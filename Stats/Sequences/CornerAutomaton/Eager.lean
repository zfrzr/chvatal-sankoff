import Stats.Sequences.CornerAutomaton.Sound

/-!
# Eager contraction of the balanced corner automaton

Formalizes the eager-contraction soundness theorem (Lemma 4.4 of the paper):
a height-balanced certificate `EagerCornerCert w S R K mem u` storing only states with
`cnt dv = cnt dh` and obeying the contracted Bellman inequality

```
2 ^ (w + 1) * u(s) + (2 + L0 + L1) * 2 ^ w * R
  ≤ 2 ^ (w + 1) * rew * S
    + 2 ^ (w - L0) * sum_{ℓ ∈ L(s, 0)} u(ℓ)
    + 2 ^ (w - L1) * sum_{ℓ ∈ L(s, 1)} u(ℓ)
```

lifts without rate loss to a full single-step `CornerCert (2 ^ w * S) (2 ^ w * R) K̃ mem̃ ũ`
by assigning each intermediate unbalanced state `z` (remaining forced-chain length `r(z) ∈ 1..w`)
the exact natural-number potential

```
ũ(z) = 2 ^ (w - r(z)) * sum_{ℓ ∈ L(z)} u(ℓ) + 2 ^ (w - 1) * S + (w - r(z)) * 2 ^ w * R
```

and each balanced state `s` the shifted potential `ũ(s) = 2 ^ w * u(s) + w * 2 ^ w * R`.
Shifting by `w * 2 ^ w * R` keeps every lifted potential in `Nat` with the explicit closed-form
upper bound `K̃ = 2 ^ w * K + 2 ^ (w - 1) * S + w * 2 ^ w * R`.

Composing with `CornerCert.lower` and `CornerCert.asymptotic_total_lower` from `Sound.lean`
immediately yields both `EagerCornerCert.lower` and `EagerCornerCert.asymptotic_total_lower`,
using only the Lean 4 core library (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Stats.Sequences

/-! ### Leading zeros and forced-chain helpers -/

/-- Number of leading `0`s in a binary arm `d`. -/
def leadZeros : List (Fin 2) → Nat
  | [] => 0
  | a :: rest => if a = 0 then 1 + leadZeros rest else 0

theorem leadZeros_lt_length_of_cnt_pos : ∀ {d : List (Fin 2)}, 0 < cnt d → leadZeros d < d.length
  | [], h => by simp at h
  | a :: rest, h => by
    simp only [leadZeros, List.length_cons, cnt_cons] at h ⊢
    by_cases ha : a = 0
    · subst ha
      simp only [↓reduceIte, Fin.val_zero, Nat.zero_add] at h ⊢
      have := leadZeros_lt_length_of_cnt_pos h
      omega
    · simp only [ha, ↓reduceIte]
      omega

theorem leadZeros_append_of_cnt_pos :
    ∀ {d : List (Fin 2)} (c : Fin 2), 0 < cnt d → leadZeros (d ++ [c]) = leadZeros d
  | [], _, h => by simp at h
  | a :: rest, c, h => by
    simp only [List.cons_append, leadZeros, cnt_cons] at h ⊢
    by_cases ha : a = 0
    · subst ha
      simp only [↓reduceIte, Fin.val_zero, Nat.zero_add] at h ⊢
      rw [leadZeros_append_of_cnt_pos c h]
    · simp only [ha, ↓reduceIte]

theorem leadZeros_eq_zero_of_head_one (d' : List (Fin 2)) : leadZeros ((1 : Fin 2) :: d') = 0 := by
  simp [leadZeros]

theorem leadZeros_cons_zero (d' : List (Fin 2)) :
    leadZeros ((0 : Fin 2) :: d') = 1 + leadZeros d' := by
  simp [leadZeros]

/-! ### Forced-chain leaf predicates and leaf sums -/

/-- All `2 ^ r` leaves after `r` forced `RIGHT` moves lie in `mem`. -/
def forcedRightAll (mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop) :
    Nat → List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop
  | 0, x, y, dv, dh => mem x y dv dh
  | r + 1, x, _ :: y', dv, _ :: dh' =>
    ∀ b : Fin 2, forcedRightAll mem r x (y' ++ [b]) (cornerRowArm b x dv) (dh' ++ [cornerRowCarry b x dv])
  | _ + 1, _, _, _, _ => False

/-- Sum of `u` over all `2 ^ r` leaves after `r` forced `RIGHT` moves. -/
def forcedRightSum (u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat) :
    Nat → List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat
  | 0, x, y, dv, dh => u x y dv dh
  | r + 1, x, _ :: y', dv, _ :: dh' =>
    forcedRightSum u r x (y' ++ [0]) (cornerRowArm 0 x dv) (dh' ++ [cornerRowCarry 0 x dv]) +
    forcedRightSum u r x (y' ++ [1]) (cornerRowArm 1 x dv) (dh' ++ [cornerRowCarry 1 x dv])
  | _ + 1, _, _, _, _ => 0

/-- All `2 ^ r` leaves after `r` forced `DOWN` moves lie in `mem`. -/
def forcedDownAll (mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop) :
    Nat → List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop
  | 0, x, y, dv, dh => mem x y dv dh
  | r + 1, _ :: x', y, _ :: dv', dh =>
    ∀ b : Fin 2, forcedDownAll mem r (x' ++ [b]) y (dv' ++ [cornerRowCarry b y dh]) (cornerRowArm b y dh)
  | _ + 1, _, _, _, _ => False

/-- Sum of `u` over all `2 ^ r` leaves after `r` forced `DOWN` moves. -/
def forcedDownSum (u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat) :
    Nat → List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat
  | 0, x, y, dv, dh => u x y dv dh
  | r + 1, _ :: x', y, _ :: dv', dh =>
    forcedDownSum u r (x' ++ [0]) y (dv' ++ [cornerRowCarry 0 y dh]) (cornerRowArm 0 y dh) +
    forcedDownSum u r (x' ++ [1]) y (dv' ++ [cornerRowCarry 1 y dh]) (cornerRowArm 1 y dh)
  | _ + 1, _, _, _, _ => 0

theorem forcedRightSum_le {K : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hb : ∀ x y dv dh, mem x y dv dh → u x y dv dh ≤ K) :
    ∀ r x y dv dh, forcedRightAll mem r x y dv dh → forcedRightSum u r x y dv dh ≤ 2 ^ r * K
  | 0, x, y, dv, dh, hall => by
    simpa [forcedRightSum] using hb x y dv dh hall
  | r + 1, x, y, dv, dh, hall => by
    cases y with
    | nil => cases hall
    | cons y0 y' =>
      cases dh with
      | nil => cases hall
      | cons dh0 dh' =>
        simp only [forcedRightAll] at hall
        simp only [forcedRightSum]
        have h0 := forcedRightSum_le hb r x (y' ++ [0]) (cornerRowArm 0 x dv) (dh' ++ [cornerRowCarry 0 x dv]) (hall 0)
        have h1 := forcedRightSum_le hb r x (y' ++ [1]) (cornerRowArm 1 x dv) (dh' ++ [cornerRowCarry 1 x dv]) (hall 1)
        have h2 : 2 ^ (r + 1) * K = 2 ^ r * K + 2 ^ r * K := by
          rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_two]
        omega

theorem forcedDownSum_le {K : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hb : ∀ x y dv dh, mem x y dv dh → u x y dv dh ≤ K) :
    ∀ r x y dv dh, forcedDownAll mem r x y dv dh → forcedDownSum u r x y dv dh ≤ 2 ^ r * K
  | 0, x, y, dv, dh, hall => by
    simpa [forcedDownSum] using hb x y dv dh hall
  | r + 1, x, y, dv, dh, hall => by
    cases x with
    | nil => cases hall
    | cons x0 x' =>
      cases dv with
      | nil => cases hall
      | cons dv0 dv' =>
        simp only [forcedDownAll] at hall
        simp only [forcedDownSum]
        have h0 := forcedDownSum_le hb r (x' ++ [0]) y (dv' ++ [cornerRowCarry 0 y dh]) (cornerRowArm 0 y dh) (hall 0)
        have h1 := forcedDownSum_le hb r (x' ++ [1]) y (dv' ++ [cornerRowCarry 1 y dh]) (cornerRowArm 1 y dh) (hall 1)
        have h2 : 2 ^ (r + 1) * K = 2 ^ r * K + 2 ^ r * K := by
          rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_two]
        omega

/-! ### Eager-contraction certificate definition -/

/-- A balanced state `(x, y, dv, dh)` has an eager `DOWN` or `RIGHT` macro-move satisfying
the exact integer inequality (4.6) of the paper. -/
def EagerCornerStep (w S R : Nat)
    (mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop)
    (u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat)
    (x y dv dh : List (Fin 2)) : Prop :=
  (∃ x0 x' dv0 dv', x = x0 :: x' ∧ dv = dv0 :: dv' ∧
    let L : Fin 2 → Nat := fun b => if dv0 = 0 then 0 else leadZeros (cornerRowArm b y dh) + 1
    (∀ b : Fin 2, forcedRightAll mem (L b) (x' ++ [b]) y (dv' ++ [cornerRowCarry b y dh]) (cornerRowArm b y dh)) ∧
    2 ^ (w + 1) * u x y dv dh + (2 + L 0 + L 1) * 2 ^ w * R ≤
      2 ^ (w + 1) * dv0.val * S +
      2 ^ (w - L 0) * forcedRightSum u (L 0) (x' ++ [0]) y (dv' ++ [cornerRowCarry 0 y dh]) (cornerRowArm 0 y dh) +
      2 ^ (w - L 1) * forcedRightSum u (L 1) (x' ++ [1]) y (dv' ++ [cornerRowCarry 1 y dh]) (cornerRowArm 1 y dh)) ∨
  (∃ y0 y' dh0 dh', y = y0 :: y' ∧ dh = dh0 :: dh' ∧
    let L : Fin 2 → Nat := fun b => if dh0 = 0 then 0 else leadZeros (cornerRowArm b x dv) + 1
    (∀ b : Fin 2, forcedDownAll mem (L b) x (y' ++ [b]) (cornerRowArm b x dv) (dh' ++ [cornerRowCarry b x dv])) ∧
    2 ^ (w + 1) * u x y dv dh + (2 + L 0 + L 1) * 2 ^ w * R ≤
      2 ^ (w + 1) * dh0.val * S +
      2 ^ (w - L 0) * forcedDownSum u (L 0) x (y' ++ [0]) (cornerRowArm 0 x dv) (dh' ++ [cornerRowCarry 0 x dv]) +
      2 ^ (w - L 1) * forcedDownSum u (L 1) x (y' ++ [1]) (cornerRowArm 1 x dv) (dh' ++ [cornerRowCarry 1 x dv]))

/-- An eager-contraction corner certificate on height-balanced states of half-width `w ≥ 1`. -/
structure EagerCornerCert (w S R K : Nat)
    (mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop)
    (u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat) : Prop where
  hw : 1 ≤ w
  bound : ∀ x y dv dh, mem x y dv dh → u x y dv dh ≤ K
  step : ∀ x y dv dh,
    x.length = w → y.length = w → dv.length = w → dh.length = w →
    cnt dv = cnt dh → mem x y dv dh → EagerCornerStep w S R mem u x y dv dh

/-! ### Lifting `EagerCornerCert` to a full single-step `CornerCert` -/

/-- Lifted membership: balanced states in `mem` plus all forced-chain intermediate states. -/
def liftedMem (w : Nat)
    (mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop)
    (x y dv dh : List (Fin 2)) : Prop :=
  x.length = w ∧ y.length = w ∧ dv.length = w ∧ dh.length = w ∧
  ((cnt dv = cnt dh ∧ mem x y dv dh) ∨
   (cnt dh = cnt dv + 1 ∧ forcedRightAll mem (leadZeros dh + 1) x y dv dh) ∨
   (cnt dv = cnt dh + 1 ∧ forcedDownAll mem (leadZeros dv + 1) x y dv dh))

/-- Lifted potential in `Nat` (shifted by `w * 2 ^ w * R` so every value is nonnegative). -/
def liftedU (w S R : Nat)
    (u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat)
    (x y dv dh : List (Fin 2)) : Nat :=
  if cnt dv = cnt dh then
    2 ^ w * u x y dv dh + w * 2 ^ w * R
  else if cnt dh = cnt dv + 1 then
    let r := leadZeros dh + 1
    2 ^ (w - r) * forcedRightSum u r x y dv dh + 2 ^ (w - 1) * S + (w - r) * 2 ^ w * R
  else
    let r := leadZeros dv + 1
    2 ^ (w - r) * forcedDownSum u r x y dv dh + 2 ^ (w - 1) * S + (w - r) * 2 ^ w * R

private theorem pow_two_mul_half {w : Nat} (hw : 1 ≤ w) : 2 * 2 ^ (w - 1) = 2 ^ w := by
  cases w with
  | zero => omega
  | succ k => simp [Nat.pow_succ]; omega

private theorem pow_two_split {w r : Nat} (hr : r ≤ w) : 2 ^ (w - r) * 2 ^ r = 2 ^ w := by
  rw [← Nat.pow_add, Nat.sub_add_cancel hr]

private theorem pow_two_step_sub {w r : Nat} (hr1 : 1 ≤ r) (hrw : r ≤ w) :
    2 * 2 ^ (w - r) = 2 ^ (w - (r - 1)) := by
  rw [show w - (r - 1) = (w - r) + 1 by omega, Nat.pow_succ]
  omega

private theorem liftedU_eq_bal {w S R : Nat}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    {x y dv dh : List (Fin 2)} (h : cnt dv = cnt dh) :
    liftedU w S R u x y dv dh = 2 ^ w * u x y dv dh + w * 2 ^ w * R := by
  unfold liftedU; simp [h]

private theorem liftedU_eq_right {w S R : Nat}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    {x y dv dh : List (Fin 2)} (h : cnt dh = cnt dv + 1) :
    liftedU w S R u x y dv dh =
      2 ^ (w - (leadZeros dh + 1)) * forcedRightSum u (leadZeros dh + 1) x y dv dh +
      2 ^ (w - 1) * S + (w - (leadZeros dh + 1)) * 2 ^ w * R := by
  have h1 : cnt dv ≠ cnt dh := by omega
  unfold liftedU; simp only [h1, ↓reduceIte]; simp only [h, ↓reduceIte]

private theorem liftedU_eq_down {w S R : Nat}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    {x y dv dh : List (Fin 2)} (h : cnt dv = cnt dh + 1) :
    liftedU w S R u x y dv dh =
      2 ^ (w - (leadZeros dv + 1)) * forcedDownSum u (leadZeros dv + 1) x y dv dh +
      2 ^ (w - 1) * S + (w - (leadZeros dv + 1)) * 2 ^ w * R := by
  have h1 : cnt dv ≠ cnt dh := by omega
  have h2 : cnt dh ≠ cnt dv + 1 := by omega
  unfold liftedU; simp only [h1, h2, ↓reduceIte]

/-! Pure natural-number arithmetic lemmas for the 4 lifting cases. -/

private theorem eager_arith_forced_zero {P2 P1 H W S R a b c1 c2 : Nat}
    (hp : 2 * P2 = P1) (hc : c2 + 1 = c1) :
    2 * (P2 * (a + b) + H * S + c2 * W * R + W * R) ≤
      (P1 * a + H * S + c1 * W * R) + (P1 * b + H * S + c1 * W * R) := by
  subst hp; subst hc
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

private theorem eager_arith_forced_one {H W S R a b c1 w : Nat}
    (hp : 2 * H = W) (hc : c1 + 1 = w) :
    2 * (H * (a + b) + H * S + c1 * W * R + W * R) ≤
      W * S + ((W * a + w * W * R) + (W * b + w * W * R)) := by
  subst hp; subst hc
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

private theorem eager_arith_bal_zero {W R u u0 u1 w : Nat}
    (hineq : 2 * W * u + 2 * W * R ≤ W * u0 + W * u1) :
    2 * (W * u + w * W * R + W * R) ≤ (W * u0 + w * W * R) + (W * u1 + w * W * R) := by
  simp only [Nat.mul_add, Nat.mul_assoc] at hineq ⊢
  omega

private theorem eager_arith_bal_one {H W S R u A0 A1 L0 L1 w : Nat}
    (hp : 2 * H = W) (hL0 : L0 ≤ w) (hL1 : L1 ≤ w)
    (hineq : 2 * W * u + (2 + L0 + L1) * W * R ≤ 2 * W * S + A0 + A1) :
    2 * (W * u + w * W * R + W * R) ≤
      W * S + ((A0 + H * S + (w - L0) * W * R) + (A1 + H * S + (w - L1) * W * R)) := by
  have hc0 : (w - L0) * W * R + L0 * W * R = w * W * R := by
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel hL0]
  have hc1 : (w - L1) * W * R + L1 * W * R = w * W * R := by
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel hL1]
  subst hp
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at hineq hc0 hc1 ⊢
  omega

/-- Uniform upper bound on the lifted potential. -/
private theorem liftedU_le {w S R K : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hc : EagerCornerCert w S R K mem u) :
    ∀ x y dv dh, liftedMem w mem x y dv dh →
      liftedU w S R u x y dv dh ≤ 2 ^ w * K + 2 ^ (w - 1) * S + w * 2 ^ w * R := by
  intro x y dv dh ⟨_, _, hdv, hdh, hcases⟩
  rcases hcases with ⟨hbal, hm⟩ | ⟨hdiff, hall⟩ | ⟨hdiff, hall⟩
  · rw [liftedU_eq_bal hbal]
    have hbu := hc.bound x y dv dh hm
    have hmul : 2 ^ w * u x y dv dh ≤ 2 ^ w * K := Nat.mul_le_mul_left _ hbu
    omega
  · rw [liftedU_eq_right hdiff]
    have hpos : 0 < cnt dh := by omega
    have hlt : leadZeros dh < dh.length := leadZeros_lt_length_of_cnt_pos hpos
    have hrw : leadZeros dh + 1 ≤ w := by omega
    have hsum := forcedRightSum_le hc.bound (leadZeros dh + 1) x y dv dh hall
    have hmul : 2 ^ (w - (leadZeros dh + 1)) * forcedRightSum u (leadZeros dh + 1) x y dv dh ≤ 2 ^ w * K := by
      calc 2 ^ (w - (leadZeros dh + 1)) * forcedRightSum u (leadZeros dh + 1) x y dv dh
          ≤ 2 ^ (w - (leadZeros dh + 1)) * (2 ^ (leadZeros dh + 1) * K) := Nat.mul_le_mul_left _ hsum
        _ = (2 ^ (w - (leadZeros dh + 1)) * 2 ^ (leadZeros dh + 1)) * K := by rw [Nat.mul_assoc]
        _ = 2 ^ w * K := by rw [pow_two_split hrw]
    have hrR : (w - (leadZeros dh + 1)) * 2 ^ w * R ≤ w * 2 ^ w * R :=
      Nat.mul_le_mul_right R (Nat.mul_le_mul_right (2 ^ w) (Nat.sub_le _ _))
    omega
  · rw [liftedU_eq_down hdiff]
    have hpos : 0 < cnt dv := by omega
    have hlt : leadZeros dv < dv.length := leadZeros_lt_length_of_cnt_pos hpos
    have hrw : leadZeros dv + 1 ≤ w := by omega
    have hsum := forcedDownSum_le hc.bound (leadZeros dv + 1) x y dv dh hall
    have hmul : 2 ^ (w - (leadZeros dv + 1)) * forcedDownSum u (leadZeros dv + 1) x y dv dh ≤ 2 ^ w * K := by
      calc 2 ^ (w - (leadZeros dv + 1)) * forcedDownSum u (leadZeros dv + 1) x y dv dh
          ≤ 2 ^ (w - (leadZeros dv + 1)) * (2 ^ (leadZeros dv + 1) * K) := Nat.mul_le_mul_left _ hsum
        _ = (2 ^ (w - (leadZeros dv + 1)) * 2 ^ (leadZeros dv + 1)) * K := by rw [Nat.mul_assoc]
        _ = 2 ^ w * K := by rw [pow_two_split hrw]
    have hrR : (w - (leadZeros dv + 1)) * 2 ^ w * R ≤ w * 2 ^ w * R :=
      Nat.mul_le_mul_right R (Nat.mul_le_mul_right (2 ^ w) (Nat.sub_le _ _))
    omega

/-- Helper: `CornerStep` holds with exact equality at a forced-`RIGHT` intermediate state. -/
private theorem lifted_step_forced_right {w S R : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hw : 1 ≤ w) {x y dv dh : List (Fin 2)}
    (hx : x.length = w) (hy : y.length = w) (hdv : dv.length = w) (hdh : dh.length = w)
    (hdiff : cnt dh = cnt dv + 1)
    (hall : forcedRightAll mem (leadZeros dh + 1) x y dv dh) :
    CornerStep (2 ^ w * S) (2 ^ w * R) (liftedMem w mem) (liftedU w S R u) x y dv dh := by
  cases y with
  | nil => simp at hy; omega
  | cons y0 y' =>
    cases dh with
    | nil => simp at hdh; omega
    | cons dh0 dh' =>
      refine Or.inr ⟨y0, y', dh0, dh', rfl, rfl, ?_, ?_⟩
      · intro b
        have hlen_x_dv : x.length = dv.length := by omega
        have hlen_arm : (cornerRowArm b x dv).length = w := by
          rw [cornerRowArm_length b hlen_x_dv, hx]
        have hcnt_arm : cnt (cornerRowArm b x dv) = cnt dv + cornerRowCarryNat b x dv :=
          cornerRow_cnt_eq b hlen_x_dv
        have hcarry : (cornerRowCarry b x dv).val = cornerRowCarryNat b x dv :=
          cornerRowCarry_val b hlen_x_dv
        have hcnt_dh' : cnt (dh' ++ [cornerRowCarry b x dv]) = cnt dh' + cornerRowCarryNat b x dv := by
          simp [cnt_append, hcarry]
        refine ⟨hx, by simp at hy ⊢; omega, hlen_arm, by simp at hdh ⊢; omega, ?_⟩
        by_cases h0 : dh0 = 0
        · subst h0
          have hpos' : 0 < cnt dh' := by simp [cnt_cons] at hdiff; omega
          have hbal' : cnt (dh' ++ [cornerRowCarry b x dv]) = cnt (cornerRowArm b x dv) + 1 := by
            simp [cnt_cons] at hdiff; omega
          have hlz_parent : leadZeros ((0 : Fin 2) :: dh') = 1 + leadZeros dh' := leadZeros_cons_zero dh'
          have hlz_child : leadZeros (dh' ++ [cornerRowCarry b x dv]) = leadZeros dh' :=
            leadZeros_append_of_cnt_pos _ hpos'
          rw [hlz_parent, show 1 + leadZeros dh' + 1 = (leadZeros dh' + 1) + 1 by omega] at hall
          simp only [forcedRightAll] at hall
          refine Or.inr (Or.inl ⟨hbal', ?_⟩)
          rw [hlz_child]
          exact hall b
        · have h1 : dh0 = 1 := by have := dh0.isLt; omega
          subst h1
          have hbal' : cnt (cornerRowArm b x dv) = cnt (dh' ++ [cornerRowCarry b x dv]) := by
            simp [cnt_cons] at hdiff; omega
          have hlz_parent : leadZeros ((1 : Fin 2) :: dh') = 0 := leadZeros_eq_zero_of_head_one dh'
          rw [hlz_parent] at hall
          simp only [forcedRightAll] at hall
          exact Or.inl ⟨hbal', hall b⟩
      · have hlen_x_dv : x.length = dv.length := by omega
        have hcnt_arm : ∀ b, cnt (cornerRowArm b x dv) = cnt dv + cornerRowCarryNat b x dv :=
          fun b => cornerRow_cnt_eq b hlen_x_dv
        have hcarry : ∀ b, (cornerRowCarry b x dv).val = cornerRowCarryNat b x dv :=
          fun b => cornerRowCarry_val b hlen_x_dv
        have hcnt_dh' : ∀ b, cnt (dh' ++ [cornerRowCarry b x dv]) = cnt dh' + cornerRowCarryNat b x dv := by
          intro b; simp [cnt_append, hcarry b]
        have hne_p : cnt dv ≠ cnt (dh0 :: dh') := by omega
        by_cases h0 : dh0 = 0
        · subst h0
          have hpos' : 0 < cnt dh' := by simp [cnt_cons] at hdiff; omega
          have hlt' : leadZeros dh' < dh'.length := leadZeros_lt_length_of_cnt_pos hpos'
          have hr_le : leadZeros dh' + 2 ≤ w := by simp at hdh; omega
          have hbal_c : ∀ b, cnt (dh' ++ [cornerRowCarry b x dv]) = cnt (cornerRowArm b x dv) + 1 := by
            intro b; simp [cnt_cons] at hdiff; have := hcnt_arm b; have := hcnt_dh' b; omega
          have hlz_c : ∀ b, leadZeros (dh' ++ [cornerRowCarry b x dv]) = leadZeros dh' :=
            fun b => leadZeros_append_of_cnt_pos _ hpos'
          rw [liftedU_eq_right hdiff, liftedU_eq_right (hbal_c 0), liftedU_eq_right (hbal_c 1)]
          simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, hlz_c 0, hlz_c 1,
            forcedRightSum, leadZeros_cons_zero, Nat.add_comm 1 (leadZeros dh')]
          have hpow : 2 * 2 ^ (w - (leadZeros dh' + 1 + 1)) = 2 ^ (w - (leadZeros dh' + 1)) := by
            have := pow_two_step_sub (w := w) (r := leadZeros dh' + 2) (by omega) hr_le
            simpa [show leadZeros dh' + 2 - 1 = leadZeros dh' + 1 by omega] using this
          exact eager_arith_forced_zero hpow (by omega : w - (leadZeros dh' + 1 + 1) + 1 = w - (leadZeros dh' + 1))
        · have h1 : dh0 = 1 := by have := dh0.isLt; omega
          subst h1
          have hbal_c : ∀ b, cnt (cornerRowArm b x dv) = cnt (dh' ++ [cornerRowCarry b x dv]) := by
            intro b; simp [cnt_cons] at hdiff; have := hcnt_arm b; have := hcnt_dh' b; omega
          have hlz_p : leadZeros ((1 : Fin 2) :: dh') = 0 := leadZeros_eq_zero_of_head_one dh'
          rw [liftedU_eq_right hdiff, liftedU_eq_bal (hbal_c 0), liftedU_eq_bal (hbal_c 1)]
          simp only [Fin.val_one, Nat.mul_one, hlz_p, Nat.zero_add, forcedRightSum]
          exact eager_arith_forced_one (pow_two_mul_half hw) (by omega)

/-- Helper: `CornerStep` holds with exact equality at a forced-`DOWN` intermediate state. -/
private theorem lifted_step_forced_down {w S R : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hw : 1 ≤ w) {x y dv dh : List (Fin 2)}
    (hx : x.length = w) (hy : y.length = w) (hdv : dv.length = w) (hdh : dh.length = w)
    (hdiff : cnt dv = cnt dh + 1)
    (hall : forcedDownAll mem (leadZeros dv + 1) x y dv dh) :
    CornerStep (2 ^ w * S) (2 ^ w * R) (liftedMem w mem) (liftedU w S R u) x y dv dh := by
  cases x with
  | nil => simp at hx; omega
  | cons x0 x' =>
    cases dv with
    | nil => simp at hdv; omega
    | cons dv0 dv' =>
      refine Or.inl ⟨x0, x', dv0, dv', rfl, rfl, ?_, ?_⟩
      · intro b
        have hlen_y_dh : y.length = dh.length := by omega
        have hlen_arm : (cornerRowArm b y dh).length = w := by
          rw [cornerRowArm_length b hlen_y_dh, hy]
        have hcnt_arm : cnt (cornerRowArm b y dh) = cnt dh + cornerRowCarryNat b y dh :=
          cornerRow_cnt_eq b hlen_y_dh
        have hcarry : (cornerRowCarry b y dh).val = cornerRowCarryNat b y dh :=
          cornerRowCarry_val b hlen_y_dh
        have hcnt_dv' : cnt (dv' ++ [cornerRowCarry b y dh]) = cnt dv' + cornerRowCarryNat b y dh := by
          simp [cnt_append, hcarry]
        refine ⟨by simp at hx ⊢; omega, hy, by simp at hdv ⊢; omega, hlen_arm, ?_⟩
        by_cases h0 : dv0 = 0
        · subst h0
          have hpos' : 0 < cnt dv' := by simp [cnt_cons] at hdiff; omega
          have hbal' : cnt (dv' ++ [cornerRowCarry b y dh]) = cnt (cornerRowArm b y dh) + 1 := by
            simp [cnt_cons] at hdiff; omega
          have hlz_parent : leadZeros ((0 : Fin 2) :: dv') = 1 + leadZeros dv' := leadZeros_cons_zero dv'
          have hlz_child : leadZeros (dv' ++ [cornerRowCarry b y dh]) = leadZeros dv' :=
            leadZeros_append_of_cnt_pos _ hpos'
          rw [hlz_parent, show 1 + leadZeros dv' + 1 = (leadZeros dv' + 1) + 1 by omega] at hall
          simp only [forcedDownAll] at hall
          refine Or.inr (Or.inr ⟨hbal', ?_⟩)
          rw [hlz_child]
          exact hall b
        · have h1 : dv0 = 1 := by have := dv0.isLt; omega
          subst h1
          have hbal' : cnt (dv' ++ [cornerRowCarry b y dh]) = cnt (cornerRowArm b y dh) := by
            simp [cnt_cons] at hdiff; omega
          have hlz_parent : leadZeros ((1 : Fin 2) :: dv') = 0 := leadZeros_eq_zero_of_head_one dv'
          rw [hlz_parent] at hall
          simp only [forcedDownAll] at hall
          exact Or.inl ⟨hbal', hall b⟩
      · have hlen_y_dh : y.length = dh.length := by omega
        have hcnt_arm : ∀ b, cnt (cornerRowArm b y dh) = cnt dh + cornerRowCarryNat b y dh :=
          fun b => cornerRow_cnt_eq b hlen_y_dh
        have hcarry : ∀ b, (cornerRowCarry b y dh).val = cornerRowCarryNat b y dh :=
          fun b => cornerRowCarry_val b hlen_y_dh
        have hcnt_dv' : ∀ b, cnt (dv' ++ [cornerRowCarry b y dh]) = cnt dv' + cornerRowCarryNat b y dh := by
          intro b; simp [cnt_append, hcarry b]
        have hne_p1 : cnt (dv0 :: dv') ≠ cnt dh := by omega
        have hne_p2 : cnt dh ≠ cnt (dv0 :: dv') + 1 := by omega
        by_cases h0 : dv0 = 0
        · subst h0
          have hpos' : 0 < cnt dv' := by simp [cnt_cons] at hdiff; omega
          have hlt' : leadZeros dv' < dv'.length := leadZeros_lt_length_of_cnt_pos hpos'
          have hr_le : leadZeros dv' + 2 ≤ w := by simp at hdv; omega
          have hbal_c : ∀ b, cnt (dv' ++ [cornerRowCarry b y dh]) = cnt (cornerRowArm b y dh) + 1 := by
            intro b; simp [cnt_cons] at hdiff; have := hcnt_arm b; have := hcnt_dv' b; omega
          have hlz_c : ∀ b, leadZeros (dv' ++ [cornerRowCarry b y dh]) = leadZeros dv' :=
            fun b => leadZeros_append_of_cnt_pos _ hpos'
          rw [liftedU_eq_down hdiff, liftedU_eq_down (hbal_c 0), liftedU_eq_down (hbal_c 1)]
          simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, hlz_c 0, hlz_c 1,
            forcedDownSum, leadZeros_cons_zero, Nat.add_comm 1 (leadZeros dv')]
          have hpow : 2 * 2 ^ (w - (leadZeros dv' + 1 + 1)) = 2 ^ (w - (leadZeros dv' + 1)) := by
            have := pow_two_step_sub (w := w) (r := leadZeros dv' + 2) (by omega) hr_le
            simpa [show leadZeros dv' + 2 - 1 = leadZeros dv' + 1 by omega] using this
          exact eager_arith_forced_zero hpow (by omega : w - (leadZeros dv' + 1 + 1) + 1 = w - (leadZeros dv' + 1))
        · have h1 : dv0 = 1 := by have := dv0.isLt; omega
          subst h1
          have hbal_c : ∀ b, cnt (dv' ++ [cornerRowCarry b y dh]) = cnt (cornerRowArm b y dh) := by
            intro b; simp [cnt_cons] at hdiff; have := hcnt_arm b; have := hcnt_dv' b; omega
          have hlz_p : leadZeros ((1 : Fin 2) :: dv') = 0 := leadZeros_eq_zero_of_head_one dv'
          rw [liftedU_eq_down hdiff, liftedU_eq_bal (hbal_c 0), liftedU_eq_bal (hbal_c 1)]
          simp only [Fin.val_one, Nat.mul_one, hlz_p, Nat.zero_add, forcedDownSum]
          exact eager_arith_forced_one (pow_two_mul_half hw) (by omega)

/-- Lifting theorem (Lemma 4.4 of the paper): every `EagerCornerCert w S R K mem u` lifts to a full
single-step `CornerCert (2 ^ w * S) (2 ^ w * R) K̃ (liftedMem w mem) (liftedU w S R u)`. -/
theorem EagerCornerCert.toCornerCert {w S R K : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hc : EagerCornerCert w S R K mem u) :
    CornerCert (2 ^ w * S) (2 ^ w * R) (2 ^ w * K + 2 ^ (w - 1) * S + w * 2 ^ w * R)
      (liftedMem w mem) (liftedU w S R u) where
  bound := liftedU_le hc
  step := by
    intro x y dv dh ⟨hx, hy, hdv, hdh, hcases⟩
    rcases hcases with ⟨hbal, hm⟩ | ⟨hdiff, hall⟩ | ⟨hdiff, hall⟩
    · -- Balanced choice state
      have hstep := hc.step x y dv dh hx hy hdv hdh hbal hm
      rcases hstep with ⟨x0, x', dv0, dv', rfl, rfl, hall, hineq⟩ | ⟨y0, y', dh0, dh', rfl, rfl, hall, hineq⟩
      · -- Eager DOWN macro-move
        refine Or.inl ⟨x0, x', dv0, dv', rfl, rfl, ?_, ?_⟩
        · intro b
          have hlen_y_dh : y.length = dh.length := by omega
          have hlen_arm : (cornerRowArm b y dh).length = w := by
            rw [cornerRowArm_length b hlen_y_dh, hy]
          have hcnt_arm : cnt (cornerRowArm b y dh) = cnt dh + cornerRowCarryNat b y dh :=
            cornerRow_cnt_eq b hlen_y_dh
          have hcarry : (cornerRowCarry b y dh).val = cornerRowCarryNat b y dh :=
            cornerRowCarry_val b hlen_y_dh
          have hcnt_dv' : cnt (dv' ++ [cornerRowCarry b y dh]) = cnt dv' + cornerRowCarryNat b y dh := by
            simp [cnt_append, hcarry]
          refine ⟨by simp at hx ⊢; omega, hy, by simp at hdv ⊢; omega, hlen_arm, ?_⟩
          by_cases h0 : dv0 = 0
          · subst h0
            have hbal_c : cnt (dv' ++ [cornerRowCarry b y dh]) = cnt (cornerRowArm b y dh) := by
              simp [cnt_cons] at hbal; omega
            have hb := hall b
            simp only [↓reduceIte, forcedRightAll] at hb
            exact Or.inl ⟨hbal_c, hb⟩
          · have h1 : dv0 = 1 := by have := dv0.isLt; omega
            subst h1
            have hdiff_c : cnt (cornerRowArm b y dh) = cnt (dv' ++ [cornerRowCarry b y dh]) + 1 := by
              simp [cnt_cons] at hbal; omega
            have hb := hall b
            simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hb
            exact Or.inr (Or.inl ⟨hdiff_c, hb⟩)
        · have hlen_y_dh : y.length = dh.length := by omega
          have hcnt_arm : ∀ b, cnt (cornerRowArm b y dh) = cnt dh + cornerRowCarryNat b y dh :=
            fun b => cornerRow_cnt_eq b hlen_y_dh
          have hcarry : ∀ b, (cornerRowCarry b y dh).val = cornerRowCarryNat b y dh :=
            fun b => cornerRowCarry_val b hlen_y_dh
          have hcnt_dv' : ∀ b, cnt (dv' ++ [cornerRowCarry b y dh]) = cnt dv' + cornerRowCarryNat b y dh := by
            intro b; simp [cnt_append, hcarry b]
          have hpow1 : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
          by_cases h0 : dv0 = 0
          · subst h0
            have hbal_c : ∀ b, cnt (dv' ++ [cornerRowCarry b y dh]) = cnt (cornerRowArm b y dh) := by
              intro b; simp [cnt_cons] at hbal; have := hcnt_arm b; have := hcnt_dv' b; omega
            simp only [↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.sub_zero, Fin.val_zero,
              Nat.zero_mul, Nat.mul_zero, forcedRightSum, hpow1] at hineq
            rw [liftedU_eq_bal hbal, liftedU_eq_bal (hbal_c 0), liftedU_eq_bal (hbal_c 1)]
            simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add]
            exact eager_arith_bal_zero hineq
          · have h1 : dv0 = 1 := by have := dv0.isLt; omega
            subst h1
            have hdiff_c : ∀ b, cnt (cornerRowArm b y dh) = cnt (dv' ++ [cornerRowCarry b y dh]) + 1 := by
              intro b; simp [cnt_cons] at hbal; have := hcnt_arm b; have := hcnt_dv' b; omega
            have hL_le : ∀ b, leadZeros (cornerRowArm b y dh) + 1 ≤ w := by
              intro b
              have hpos : 0 < cnt (cornerRowArm b y dh) := by have := hdiff_c b; omega
              have hlt := leadZeros_lt_length_of_cnt_pos hpos
              rw [cornerRowArm_length b hlen_y_dh, hy] at hlt
              omega
            simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Fin.val_one, Nat.mul_one, hpow1] at hineq
            rw [liftedU_eq_bal hbal, liftedU_eq_right (hdiff_c 0), liftedU_eq_right (hdiff_c 1)]
            simp only [Fin.val_one, Nat.mul_one]
            exact eager_arith_bal_one (pow_two_mul_half hc.hw) (hL_le 0) (hL_le 1) hineq
      · -- Eager RIGHT macro-move
        refine Or.inr ⟨y0, y', dh0, dh', rfl, rfl, ?_, ?_⟩
        · intro b
          have hlen_x_dv : x.length = dv.length := by omega
          have hlen_arm : (cornerRowArm b x dv).length = w := by
            rw [cornerRowArm_length b hlen_x_dv, hx]
          have hcnt_arm : cnt (cornerRowArm b x dv) = cnt dv + cornerRowCarryNat b x dv :=
            cornerRow_cnt_eq b hlen_x_dv
          have hcarry : (cornerRowCarry b x dv).val = cornerRowCarryNat b x dv :=
            cornerRowCarry_val b hlen_x_dv
          have hcnt_dh' : cnt (dh' ++ [cornerRowCarry b x dv]) = cnt dh' + cornerRowCarryNat b x dv := by
            simp [cnt_append, hcarry]
          refine ⟨hx, by simp at hy ⊢; omega, hlen_arm, by simp at hdh ⊢; omega, ?_⟩
          by_cases h0 : dh0 = 0
          · subst h0
            have hbal_c : cnt (cornerRowArm b x dv) = cnt (dh' ++ [cornerRowCarry b x dv]) := by
              simp [cnt_cons] at hbal; omega
            have hb := hall b
            simp only [↓reduceIte, forcedDownAll] at hb
            exact Or.inl ⟨hbal_c, hb⟩
          · have h1 : dh0 = 1 := by have := dh0.isLt; omega
            subst h1
            have hdiff_c : cnt (cornerRowArm b x dv) = cnt (dh' ++ [cornerRowCarry b x dv]) + 1 := by
              simp [cnt_cons] at hbal; omega
            have hb := hall b
            simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hb
            exact Or.inr (Or.inr ⟨hdiff_c, hb⟩)
        · have hlen_x_dv : x.length = dv.length := by omega
          have hcnt_arm : ∀ b, cnt (cornerRowArm b x dv) = cnt dv + cornerRowCarryNat b x dv :=
            fun b => cornerRow_cnt_eq b hlen_x_dv
          have hcarry : ∀ b, (cornerRowCarry b x dv).val = cornerRowCarryNat b x dv :=
            fun b => cornerRowCarry_val b hlen_x_dv
          have hcnt_dh' : ∀ b, cnt (dh' ++ [cornerRowCarry b x dv]) = cnt dh' + cornerRowCarryNat b x dv := by
            intro b; simp [cnt_append, hcarry b]
          have hpow1 : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
          by_cases h0 : dh0 = 0
          · subst h0
            have hbal_c : ∀ b, cnt (cornerRowArm b x dv) = cnt (dh' ++ [cornerRowCarry b x dv]) := by
              intro b; simp [cnt_cons] at hbal; have := hcnt_arm b; have := hcnt_dh' b; omega
            simp only [↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.sub_zero, Fin.val_zero,
              Nat.zero_mul, Nat.mul_zero, forcedDownSum, hpow1] at hineq
            rw [liftedU_eq_bal hbal, liftedU_eq_bal (hbal_c 0), liftedU_eq_bal (hbal_c 1)]
            simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add]
            exact eager_arith_bal_zero hineq
          · have h1 : dh0 = 1 := by have := dh0.isLt; omega
            subst h1
            have hdiff_c : ∀ b, cnt (cornerRowArm b x dv) = cnt (dh' ++ [cornerRowCarry b x dv]) + 1 := by
              intro b; simp [cnt_cons] at hbal; have := hcnt_arm b; have := hcnt_dh' b; omega
            have hL_le : ∀ b, leadZeros (cornerRowArm b x dv) + 1 ≤ w := by
              intro b
              have hpos : 0 < cnt (cornerRowArm b x dv) := by have := hdiff_c b; omega
              have hlt := leadZeros_lt_length_of_cnt_pos hpos
              rw [cornerRowArm_length b hlen_x_dv, hx] at hlt
              omega
            simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Fin.val_one, Nat.mul_one, hpow1] at hineq
            rw [liftedU_eq_bal hbal, liftedU_eq_down (hdiff_c 0), liftedU_eq_down (hdiff_c 1)]
            simp only [Fin.val_one, Nat.mul_one]
            exact eager_arith_bal_one (pow_two_mul_half hc.hw) (hL_le 0) (hL_le 1) hineq
    · exact lifted_step_forced_right hc.hw hx hy hdv hdh hdiff hall
    · exact lifted_step_forced_down hc.hw hx hy hdv hdh hdiff hall

/-! ### Finite and asymptotic lower bounds directly from an `EagerCornerCert` -/

/-- Finite diagonal-maximum lower bound from an eager-contraction certificate. -/
theorem EagerCornerCert.lower {w S R K : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hc : EagerCornerCert w S R K mem u)
    (hstart : ∀ x y, x.length = w → y.length = w →
      mem x y (List.replicate w 0) (List.replicate w 0))
    (n m : Nat) (hm : n + w ≤ m) :
    2 ^ (2 * m) * ((2 ^ w * R) * n) ≤
      (2 ^ w * S) * (sumStr 2 m fun X => sumStr 2 m fun Y =>
        diagMax (n + 2 * w) fun i j => lcs (X.take i) (Y.take j))
        + 2 ^ (2 * m) * (2 ^ w * K + 2 ^ (w - 1) * S + w * 2 ^ w * R) :=
  hc.toCornerCert.lower w
    (fun x y hx hy => ⟨hx, hy, by simp, by simp, Or.inl ⟨by simp [cnt_replicate_zero], hstart x y hx hy⟩⟩)
    n m hm

/-- Asymptotic rational lower bound on `E[L_m] / m` directly from an eager-contraction certificate:
for every rational `p / q < 2 * R / S`, eventually `p * 4 ^ m * m ≤ q * total 2 m`. -/
theorem EagerCornerCert.asymptotic_total_lower {w S R K : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hc : EagerCornerCert w S R K mem u)
    (hstart : ∀ x y, x.length = w → y.length = w →
      mem x y (List.replicate w 0) (List.replicate w 0))
    (hS : 0 < S) {p q : Nat} (hq : 0 < q) (hlt : p * S < 2 * R * q) :
    ∃ N, ∀ m, N ≤ m → p * 2 ^ (2 * m) * m ≤ q * total 2 m := by
  have hpow_pos : 0 < 2 ^ w := Nat.pow_pos (by decide)
  have hS' : 0 < 2 ^ w * S := Nat.mul_pos hpow_pos hS
  have hlt' : p * (2 ^ w * S) < 2 * (2 ^ w * R) * q := by
    have := Nat.mul_lt_mul_of_pos_left hlt hpow_pos
    have h1 : 2 ^ w * (p * S) = p * (2 ^ w * S) := by ac_rfl
    have h2 : 2 ^ w * (2 * R * q) = 2 * (2 ^ w * R) * q := by ac_rfl
    omega
  exact hc.toCornerCert.asymptotic_total_lower w
    (fun x y hx hy => ⟨hx, hy, by simp, by simp, Or.inl ⟨by simp [cnt_replicate_zero], hstart x y hx hy⟩⟩)
    hS' hq hlt'

end Stats.Sequences
