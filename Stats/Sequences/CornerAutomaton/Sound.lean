import Stats.Sequences.RowAutomaton.Sound
import Stats.Sequences.RowAutomaton.DiagLimit
import Stats.Sequences.RowAutomaton.Check

/-!
# The balanced corner automaton: soundness of certificates

A state of width `2 * w` is an L-shaped DP boundary `(x, y, dv, dh)` of leg length `w`:
`x` is the next `w` letters of `X`, `y` is the next `w` letters of `Y`, `dv` is the vertical arm
of unit steps from `(A, B ++ y)` down to the corner `(A ++ x, B ++ y)`, and `dh` is the horizontal
arm of unit steps from `(A ++ x, B)` across to the same corner `(A ++ x, B ++ y)`.

With consumed prefixes `A`, `B` and leg base values `cv`, `ch`, the corner is *valid*
(`ValidCorner cv ch A B x y dv dh`) if:
- `dv.length = x.length` and `dh.length = y.length`,
- both legs agree at the corner: `cv + cnt dv = ch + cnt dh`,
- every point on the vertical leg satisfies `cv + cnt (dv.take i) ≤ lcs (A ++ x.take i) (B ++ y)`,
- every point on the horizontal leg satisfies `ch + cnt (dh.take j) ≤ lcs (A ++ x) (B ++ y.take j)`.

Two single-step moves preserve `ValidCorner` (`valid_down`, `valid_right`):
- `DOWN`: consume the first letter `x0` of `x`, bank `dv0` into `cv`, reveal a new letter `b` at
  the end of `x`, and run one uncapped LCS DP row update `(ndh, dc) = cornerRow b y dh` along `y`.
- `RIGHT`: symmetric (swap the roles of `X` and `Y`).

Both moves consume 1 letter and branch over `b ∈ {0, 1}`. Because `cv + ch ≤ 2 * lcs (A ++ x) (B ++ y)`
at the corner and `cv + ch` grows by `dv0` on `DOWN` and by `dh0` on `RIGHT`, a certificate
(`CornerCert S R K mem u`) with per-step inequality `2 * (u + R) ≤ S * rew + (u0 + u1)` yields
`CornerCert.lower` and plugs directly into `asymptotic_total_lower_of_diag_bound` from
`DiagLimit.lean`, proving `E[L_m] / m ≥ p / q` for every rational `p / q < 2 * R / S` in Lean 4
core (no Mathlib, no real numbers, no `native_decide`).
-/

namespace Stats.Sequences

/-! ### Uncapped LCS row step with carry -/

/-- One uncapped LCS DP row update for letter `b` along window `t` and arm `d`.
Returns `(new_arm, carry)` where `carry = Rp_final - Tp_final ∈ {0, 1}`. -/
def cornerRowAux (b : Fin 2) : List (Fin 2) → List (Fin 2) → Nat → Nat → List (Fin 2) × Nat
  | tj :: t, dj :: d, Tp, Rp =>
    let Rc := max (max Rp (Tp + dj.val)) (Tp + if b = tj then 1 else 0)
    let bit : Fin 2 := if Rp < Rc then 1 else 0
    let res := cornerRowAux b t d (Tp + dj.val) Rc
    (bit :: res.1, res.2)
  | _, _, Tp, Rp => ([], Rp - Tp)

/-- Uncapped row arm for letter `b` along `(t, d)`. -/
def cornerRowArm (b : Fin 2) (t d : List (Fin 2)) : List (Fin 2) :=
  (cornerRowAux b t d 0 0).1

/-- Carry bit (`0` or `1`) at the end of the uncapped row step for letter `b` along `(t, d)`. -/
def cornerRowCarryNat (b : Fin 2) (t d : List (Fin 2)) : Nat :=
  (cornerRowAux b t d 0 0).2

private theorem cornerRowAux_step_bounds (b tj dj : Fin 2) {Tp Rp : Nat}
    (h1 : Tp ≤ Rp) (h2 : Rp ≤ Tp + 1) :
    let Rc := max (max Rp (Tp + dj.val)) (Tp + if b = tj then 1 else 0)
    Rp ≤ Rc ∧ Rc ≤ Rp + 1 ∧ Tp + dj.val ≤ Rc ∧ Rc ≤ Tp + dj.val + 1 := by
  have hd := dj.isLt
  dsimp only []
  by_cases hbt : b = tj <;> simp only [hbt, ↓reduceIte] <;> omega

theorem cornerRowAux_props (b : Fin 2) :
    ∀ (t d : List (Fin 2)) (Tp Rp : Nat), t.length = d.length → Tp ≤ Rp → Rp ≤ Tp + 1 →
      let res := cornerRowAux b t d Tp Rp
      res.1.length = t.length ∧
      res.2 ≤ 1 ∧
      Rp + cnt res.1 = Tp + cnt d + res.2 := by
  intro t
  induction t with
  | nil =>
    intro d Tp Rp hlen h1 h2
    cases d with
    | nil => simp [cornerRowAux]; omega
    | cons _ _ => simp at hlen
  | cons tj t ih =>
    intro d Tp Rp hlen h1 h2
    cases d with
    | nil => simp at hlen
    | cons dj d =>
      simp only [List.length_cons] at hlen
      have hlen' : t.length = d.length := by omega
      obtain ⟨hR1, hR2, hT1, hT2⟩ := cornerRowAux_step_bounds b tj dj h1 h2
      have hih := ih d (Tp + dj.val) (max (max Rp (Tp + dj.val)) (Tp + if b = tj then 1 else 0))
        hlen' hT1 hT2
      simp only [cornerRowAux, List.length_cons, cnt_cons]
      refine ⟨by omega, hih.2.1, ?_⟩
      by_cases hlt : Rp < max (max Rp (Tp + dj.val)) (Tp + if b = tj then 1 else 0)
      · simp only [hlt, ↓reduceIte, Fin.val_one]; omega
      · simp only [hlt, ↓reduceIte, Fin.val_zero]; omega

theorem cornerRowArm_length (b : Fin 2) {t d : List (Fin 2)} (h : t.length = d.length) :
    (cornerRowArm b t d).length = t.length :=
  (cornerRowAux_props b t d 0 0 h (Nat.le_refl _) (by omega)).1

theorem cornerRowCarryNat_le_one (b : Fin 2) {t d : List (Fin 2)} (h : t.length = d.length) :
    cornerRowCarryNat b t d ≤ 1 :=
  (cornerRowAux_props b t d 0 0 h (Nat.le_refl _) (by omega)).2.1

theorem cornerRow_cnt_eq (b : Fin 2) {t d : List (Fin 2)} (h : t.length = d.length) :
    cnt (cornerRowArm b t d) = cnt d + cornerRowCarryNat b t d := by
  have := (cornerRowAux_props b t d 0 0 h (Nat.le_refl _) (by omega)).2.2
  simp only [cornerRowArm, cornerRowCarryNat] at *
  omega

/-- Carry bit as `Fin 2`. -/
def cornerRowCarry (b : Fin 2) (t d : List (Fin 2)) : Fin 2 :=
  if cornerRowCarryNat b t d = 0 then 0 else 1

theorem cornerRowCarry_val (b : Fin 2) {t d : List (Fin 2)} (h : t.length = d.length) :
    (cornerRowCarry b t d).val = cornerRowCarryNat b t d := by
  have hle := cornerRowCarryNat_le_one b h
  unfold cornerRowCarry
  split <;> simp <;> omega

private theorem cornerRowAux_add_max3_le {c a b d L : Nat} (ha : c + a ≤ L) (hb : c + b ≤ L)
    (hd : c + d ≤ L) : c + max (max a b) d ≤ L := by
  simp only [Nat.max_def]; split <;> split <;> omega

private theorem corner_lcs_snoc_snoc (A Q : List (Fin 2)) (x : Fin 2) :
    lcs A Q + 1 ≤ lcs (A ++ [x]) (Q ++ [x]) := by
  have := lcs_append_append_ge A [x] Q [x]
  simpa [lcs_cons_cons] using this

theorem cornerRowAux_valid (b : Fin 2) (c : Nat) (A : List (Fin 2)) :
    ∀ (t d : List (Fin 2)) (Tp Rp : Nat) (Q : List (Fin 2)),
      Tp ≤ Rp → Rp ≤ Tp + 1 →
      c + Tp ≤ lcs A Q → c + Rp ≤ lcs (A ++ [b]) Q →
      (∀ j, c + Tp + cnt (d.take j) ≤ lcs A (Q ++ t.take j)) →
      ∀ j, c + Rp + cnt ((cornerRowAux b t d Tp Rp).1.take j) ≤
        lcs (A ++ [b]) (Q ++ t.take j) := by
  intro t
  induction t with
  | nil =>
    intro d Tp Rp Q _ _ _ hR _ j
    cases d <;> simp [cornerRowAux] <;> omega
  | cons tj t ih =>
    intro d Tp Rp Q h1 h2 hT hR hv j
    have hmono : lcs (A ++ [b]) Q ≤ lcs (A ++ [b]) (Q ++ (tj :: t).take j) :=
      lcs_mono_right _ (List.sublist_append_left Q _)
    cases d with
    | nil => simp [cornerRowAux]; omega
    | cons dj d =>
      cases j with
      | zero => simp [cornerRowAux]; omega
      | succ j =>
        obtain ⟨hR1, hR2, hT1, hT2⟩ := cornerRowAux_step_bounds b tj dj h1 h2
        have hT' : c + (Tp + dj.val) ≤ lcs A (Q ++ [tj]) := by
          have := hv 1
          simpa [Nat.add_assoc] using this
        have hR_a : c + Rp ≤ lcs (A ++ [b]) (Q ++ [tj]) :=
          Nat.le_trans hR (lcs_mono_right _ (List.sublist_append_left Q _))
        have hR_b : c + (Tp + dj.val) ≤ lcs (A ++ [b]) (Q ++ [tj]) :=
          Nat.le_trans hT' (lcs_mono_left (List.sublist_append_left A _) _)
        have hR_c : c + (Tp + if b = tj then 1 else 0) ≤ lcs (A ++ [b]) (Q ++ [tj]) := by
          by_cases hbt : b = tj
          · subst hbt
            have := corner_lcs_snoc_snoc A Q b
            simp only [↓reduceIte]; omega
          · simp only [hbt, ↓reduceIte]
            have : lcs A Q ≤ lcs (A ++ [b]) (Q ++ [tj]) :=
              Nat.le_trans (lcs_mono_left (List.sublist_append_left A _) _)
                (lcs_mono_right _ (List.sublist_append_left Q _))
            omega
        let Rc := max (max Rp (Tp + dj.val)) (Tp + if b = tj then 1 else 0)
        have key := ih d (Tp + dj.val) Rc (Q ++ [tj]) hT1 hT2 hT'
          (cornerRowAux_add_max3_le hR_a hR_b hR_c)
          (fun j => by
            have := hv (j + 1)
            simpa [Nat.add_assoc] using this) j
        simp only [cornerRowAux, List.take_succ_cons, cnt_cons]
        simp only [List.append_assoc, List.singleton_append] at key
        by_cases hlt : Rp < max (max Rp (Tp + dj.val)) (Tp + if b = tj then 1 else 0)
        · simp only [hlt, ↓reduceIte, Fin.val_one]; dsimp only [Rc] at key; omega
        · simp only [hlt, ↓reduceIte, Fin.val_zero]; dsimp only [Rc] at key; omega

/-! ### Validity of an L-corner and the two moves -/

/-- The L-corner `(x, y, dv, dh)` is valid at consumed prefixes `(A, B)` with leg bases `(cv, ch)`. -/
def ValidCorner (cv ch : Nat) (A B x y dv dh : List (Fin 2)) : Prop :=
  dv.length = x.length ∧
  dh.length = y.length ∧
  cv + cnt dv = ch + cnt dh ∧
  (∀ i, cv + cnt (dv.take i) ≤ lcs (A ++ x.take i) (B ++ y)) ∧
  (∀ j, ch + cnt (dh.take j) ≤ lcs (A ++ x) (B ++ y.take j))

theorem ValidCorner.symm {cv ch : Nat} {A B x y dv dh : List (Fin 2)}
    (h : ValidCorner cv ch A B x y dv dh) : ValidCorner ch cv B A y x dh dv := by
  rcases h with ⟨hlv, hlh, heq, hv, hh⟩
  refine ⟨hlh, hlv, heq.symm, fun i => ?_, fun j => ?_⟩
  · rw [lcs_comm]; exact hh i
  · rw [lcs_comm]; exact hv j

theorem valid_corner_start (w : Nat) (x y : List (Fin 2)) (hx : x.length = w) (hy : y.length = w) :
    ValidCorner 0 0 [] [] x y (List.replicate w 0) (List.replicate w 0) := by
  refine ⟨by simp [hx], by simp [hy], by simp [cnt_replicate_zero], fun i => ?_, fun j => ?_⟩
  · rw [cnt_take_replicate_zero]; exact Nat.zero_le _
  · rw [cnt_take_replicate_zero]; exact Nat.zero_le _

theorem valid_corner_down {cv ch : Nat} {A B x' y dv' dh : List (Fin 2)} {x0 dv0 : Fin 2}
    (b : Fin 2) (h : ValidCorner cv ch A B (x0 :: x') y (dv0 :: dv') dh) :
    ValidCorner (cv + dv0.val) ch (A ++ [x0]) B (x' ++ [b]) y
      (dv' ++ [cornerRowCarry b y dh]) (cornerRowArm b y dh) := by
  rcases h with ⟨hlv, hlh, heq, hv, hh⟩
  have hly : y.length = dh.length := hlh.symm
  have hlen_arm : (cornerRowArm b y dh).length = y.length := cornerRowArm_length b hly
  have hcarry : (cornerRowCarry b y dh).val = cornerRowCarryNat b y dh := cornerRowCarry_val b hly
  have hcnt : cnt (cornerRowArm b y dh) = cnt dh + cornerRowCarryNat b y dh := cornerRow_cnt_eq b hly
  have heq' : (cv + dv0.val) + cnt (dv' ++ [cornerRowCarry b y dh]) = ch + cnt (cornerRowArm b y dh) := by
    simp only [cnt_append, cnt_cons, cnt_nil, Nat.add_zero] at heq ⊢
    omega
  have hAx : (A ++ [x0]) ++ (x' ++ [b]) = (A ++ (x0 :: x')) ++ [b] := by
    simp [List.append_assoc]
  have hh0 : ch ≤ lcs (A ++ (x0 :: x')) B := by simpa using hh 0
  have hh' : ∀ j, ch + cnt ((cornerRowArm b y dh).take j) ≤
      lcs ((A ++ [x0]) ++ (x' ++ [b])) (B ++ y.take j) := by
    intro j
    rw [hAx]
    have key := cornerRowAux_valid b ch (A ++ (x0 :: x')) y dh 0 0 B (Nat.le_refl _) (by omega)
      hh0 (Nat.le_trans hh0 (lcs_mono_left (List.sublist_append_left _ _) _))
      (fun j' => by simpa using hh j') j
    simpa [cornerRowArm] using key
  have hv' : ∀ i, (cv + dv0.val) + cnt ((dv' ++ [cornerRowCarry b y dh]).take i) ≤
      lcs ((A ++ [x0]) ++ (x' ++ [b]).take i) (B ++ y) := by
    intro i
    have hdv' : dv'.length = x'.length := by simp at hlv; omega
    by_cases hi : i ≤ x'.length
    · have ht1 : (dv' ++ [cornerRowCarry b y dh]).take i = dv'.take i := by
        rw [List.take_append_of_le_length (by omega)]
      have ht2 : (x' ++ [b]).take i = x'.take i := by
        rw [List.take_append_of_le_length hi]
      rw [ht1, ht2]
      have hprev := hv (i + 1)
      simp only [List.take_succ_cons, cnt_cons, List.append_assoc, List.singleton_append] at hprev ⊢
      omega
    · have ht1 : (dv' ++ [cornerRowCarry b y dh]).take i = dv' ++ [cornerRowCarry b y dh] := by
        apply List.take_of_length_le; simp; omega
      have ht2 : (x' ++ [b]).take i = x' ++ [b] := by
        apply List.take_of_length_le; simp; omega
      rw [ht1, ht2, heq']
      have hcorner := hh' y.length
      rw [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (by omega)] at hcorner
      exact hcorner
  refine ⟨by simp at hlv ⊢; omega, hlen_arm, heq', hv', hh'⟩

theorem valid_corner_right {cv ch : Nat} {A B x y' dv dh' : List (Fin 2)} {y0 dh0 : Fin 2}
    (b : Fin 2) (h : ValidCorner cv ch A B x (y0 :: y') dv (dh0 :: dh')) :
    ValidCorner cv (ch + dh0.val) A (B ++ [y0]) x (y' ++ [b])
      (cornerRowArm b x dv) (dh' ++ [cornerRowCarry b x dv]) :=
  (valid_corner_down b h.symm).symm

/-! ### Certificates and the induction -/

/-- State `(x, y, dv, dh)` has a `DOWN` or `RIGHT` move that pays for itself. -/
def CornerStep (S R : Nat)
    (mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop)
    (u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat)
    (x y dv dh : List (Fin 2)) : Prop :=
  (∃ x0 x' dv0 dv', x = x0 :: x' ∧ dv = dv0 :: dv' ∧
    (∀ b : Fin 2, mem (x' ++ [b]) y (dv' ++ [cornerRowCarry b y dh]) (cornerRowArm b y dh)) ∧
    2 * (u x y dv dh + R) ≤ S * dv0.val +
      (u (x' ++ [0]) y (dv' ++ [cornerRowCarry 0 y dh]) (cornerRowArm 0 y dh) +
       u (x' ++ [1]) y (dv' ++ [cornerRowCarry 1 y dh]) (cornerRowArm 1 y dh))) ∨
  (∃ y0 y' dh0 dh', y = y0 :: y' ∧ dh = dh0 :: dh' ∧
    (∀ b : Fin 2, mem x (y' ++ [b]) (cornerRowArm b x dv) (dh' ++ [cornerRowCarry b x dv])) ∧
    2 * (u x y dv dh + R) ≤ S * dh0.val +
      (u x (y' ++ [0]) (cornerRowArm 0 x dv) (dh' ++ [cornerRowCarry 0 x dv]) +
       u x (y' ++ [1]) (cornerRowArm 1 x dv) (dh' ++ [cornerRowCarry 1 x dv])))

/-- A corner-automaton certificate: a bounded potential `u` on `mem` satisfying `CornerStep`. -/
structure CornerCert (S R K : Nat)
    (mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop)
    (u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat) : Prop where
  bound : ∀ x y dv dh, mem x y dv dh → u x y dv dh ≤ K
  step : ∀ x y dv dh, mem x y dv dh → CornerStep S R mem u x y dv dh

/-- Total of `bestLcs (n + 2 * w)` over `p` further letters of `X` and `q` further letters of `Y`. -/
def cornerBestTot (w n p q : Nat) (A B x y : List (Fin 2)) : Nat :=
  sumStr 2 p fun X' => sumStr 2 q fun Y' => bestLcs (n + 2 * w) A B (x ++ X') (y ++ Y')

private theorem lcs_corner_le_bestLcs (w n : Nat) (A B x y X' Y' : List (Fin 2))
    (hx : x.length = w) (hy : y.length = w) :
    lcs (A ++ x) (B ++ y) ≤ bestLcs (n + 2 * w) A B (x ++ X') (y ++ Y') := by
  have htakeX : (x ++ X').take w = x := by rw [← hx]; exact List.take_left
  have htakeY : (y ++ Y').take w = y := by rw [← hy]; exact List.take_left
  have hle : lcs (A ++ (x ++ X').take w) (B ++ (y ++ Y').take (n + w)) ≤
      bestLcs (n + 2 * w) A B (x ++ X') (y ++ Y') :=
    le_diagMax (f := fun i j => lcs (A ++ (x ++ X').take i) (B ++ (y ++ Y').take j))
      (show w + (n + w) = n + 2 * w by omega)
  have hsub : y.Sublist ((y ++ Y').take (n + w)) := by
    rw [List.take_append]
    have h1 : y.take (n + w) = y := List.take_of_length_le (by omega)
    rw [h1]
    exact List.sublist_append_left y _
  refine Nat.le_trans ?_ hle
  rw [htakeX]
  exact lcs_mono_right _ (List.Sublist.append (List.Sublist.refl B) hsub)

private theorem le_cornerBestTot (w n p q : Nat) {A B x y : List (Fin 2)} {c : Nat}
    (hx : x.length = w) (hy : y.length = w) (h : c ≤ lcs (A ++ x) (B ++ y)) :
    2 ^ (p + q) * c ≤ cornerBestTot w n p q A B x y := by
  have : sumStr 2 p (fun _ => sumStr 2 q fun _ => c) ≤ cornerBestTot w n p q A B x y :=
    sumStr_le p fun X' => sumStr_le q fun Y' => Nat.le_trans h (lcs_corner_le_bestLcs w n A B x y X' Y' hx hy)
  simpa [sumStr_const, Nat.pow_add, Nat.mul_assoc] using this

private theorem bestLcs_down (n : Nat) (A B x' y X' Y' : List (Fin 2)) (x0 b : Fin 2) :
    bestLcs n (A ++ [x0]) B ((x' ++ [b]) ++ X') (y ++ Y') ≤
      bestLcs (n + 1) A B ((x0 :: x') ++ (b :: X')) (y ++ Y') := by
  refine diagMax_le fun i j hij => ?_
  have h := le_diagMax (f := fun i j => lcs (A ++ ((x0 :: x') ++ (b :: X')).take i) (B ++ (y ++ Y').take j))
    (show (i + 1) + j = n + 1 by omega)
  have heq : (A ++ [x0]) ++ ((x' ++ [b]) ++ X').take i =
      A ++ ((x0 :: x') ++ (b :: X')).take (i + 1) := by
    simp [List.append_assoc]
  simpa [bestLcs, heq] using h

private theorem bestLcs_right (n : Nat) (A B x y' X' Y' : List (Fin 2)) (y0 b : Fin 2) :
    bestLcs n A (B ++ [y0]) (x ++ X') ((y' ++ [b]) ++ Y') ≤
      bestLcs (n + 1) A B (x ++ X') ((y0 :: y') ++ (b :: Y')) := by
  refine diagMax_le fun i j hij => ?_
  have h := le_diagMax (f := fun i j => lcs (A ++ (x ++ X').take i) (B ++ ((y0 :: y') ++ (b :: Y')).take j))
    (show i + (j + 1) = n + 1 by omega)
  have heq : (B ++ [y0]) ++ ((y' ++ [b]) ++ Y').take j =
      B ++ ((y0 :: y') ++ (b :: Y')).take (j + 1) := by
    simp [List.append_assoc]
  simpa [bestLcs, heq] using h

private theorem cornerBestTot_down (w n p q : Nat) (A B x' y : List (Fin 2)) (x0 : Fin 2) :
    cornerBestTot w n p q (A ++ [x0]) B (x' ++ [0]) y +
      cornerBestTot w n p q (A ++ [x0]) B (x' ++ [1]) y ≤
      cornerBestTot w (n + 1) (p + 1) q A B (x0 :: x') y := by
  simp only [cornerBestTot, sumStr, sumFin_two]
  have h1 : n + 1 + 2 * w = (n + 2 * w) + 1 := by omega
  rw [h1]
  exact Nat.add_le_add
    (sumStr_le p fun X' => sumStr_le q fun Y' => bestLcs_down (n + 2 * w) A B x' y X' Y' x0 0)
    (sumStr_le p fun X' => sumStr_le q fun Y' => bestLcs_down (n + 2 * w) A B x' y X' Y' x0 1)

private theorem cornerBestTot_right (w n p q : Nat) (A B x y' : List (Fin 2)) (y0 : Fin 2) :
    cornerBestTot w n p q A (B ++ [y0]) x (y' ++ [0]) +
      cornerBestTot w n p q A (B ++ [y0]) x (y' ++ [1]) ≤
      cornerBestTot w (n + 1) p (q + 1) A B x (y0 :: y') := by
  simp only [cornerBestTot, sumStr, sumFin_two, sumStr_add]
  have h1 : n + 1 + 2 * w = (n + 2 * w) + 1 := by omega
  rw [h1]
  exact Nat.add_le_add
    (sumStr_le p fun X' => sumStr_le q fun Y' => bestLcs_right (n + 2 * w) A B x y' X' Y' y0 0)
    (sumStr_le p fun X' => sumStr_le q fun Y' => bestLcs_right (n + 2 * w) A B x y' X' Y' y0 1)

private theorem corner_arith_step {W S c rew R n u u0 u1 K s0 s1 B : Nat}
    (hc : 2 * (u + R) ≤ S * rew + (u0 + u1))
    (h0 : W * (S * (c + rew) + 2 * R * n + 2 * u0) ≤ 2 * S * s0 + W * (2 * K))
    (h1 : W * (S * (c + rew) + 2 * R * n + 2 * u1) ≤ 2 * S * s1 + W * (2 * K))
    (hB : s0 + s1 ≤ B) :
    2 * W * (S * c + 2 * R * (n + 1) + 2 * u) ≤ 2 * S * B + 2 * W * (2 * K) := by
  have h2 := Nat.mul_le_mul_left W hc
  have h3 := Nat.mul_le_mul_left (2 * S) hB
  grind

private def CornerMain (w S R K : Nat)
    (mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop)
    (u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat) (n : Nat) : Prop :=
  ∀ p q, n ≤ p → n ≤ q → ∀ A B cv ch x y dv dh,
    x.length = w → y.length = w →
    mem x y dv dh → ValidCorner cv ch A B x y dv dh →
    2 ^ (p + q) * (S * (cv + ch) + 2 * R * n + 2 * u x y dv dh) ≤
      2 * S * cornerBestTot w n p q A B x y + 2 ^ (p + q) * (2 * K)

private theorem cornerMain_zero {w S R K : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (h : CornerCert S R K mem u) : CornerMain w S R K mem u 0 := by
  intro p q _ _ A B cv ch x y dv dh hx hy hm hv
  have hb := h.bound x y dv dh hm
  rcases hv with ⟨hlv, hlh, heq, hvv, _⟩
  have hcorner : cv + cnt dv ≤ lcs (A ++ x) (B ++ y) := by
    have := hvv x.length
    rw [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (by omega)] at this
    exact this
  have hsum : cv + ch ≤ 2 * lcs (A ++ x) (B ++ y) := by omega
  have hB : 2 ^ (p + q) * (cv + ch) ≤ 2 * cornerBestTot w 0 p q A B x y := by
    have h2 : 2 ^ (p + q) * (cv + ch) ≤ 2 ^ (p + q) * (2 * lcs (A ++ x) (B ++ y)) :=
      Nat.mul_le_mul_left _ hsum
    have h3 : 2 ^ (p + q) * (2 * lcs (A ++ x) (B ++ y)) = 2 * (2 ^ (p + q) * lcs (A ++ x) (B ++ y)) := by
      ac_rfl
    have h4 : 2 * (2 ^ (p + q) * lcs (A ++ x) (B ++ y)) ≤ 2 * cornerBestTot w 0 p q A B x y :=
      Nat.mul_le_mul_left 2 (le_cornerBestTot w 0 p q (A := A) (B := B) hx hy (Nat.le_refl _))
    omega
  have hS := Nat.mul_le_mul_left S hB
  have hK : 2 ^ (p + q) * (2 * u x y dv dh) ≤ 2 ^ (p + q) * (2 * K) :=
    Nat.mul_le_mul_left _ (by omega)
  grind

private theorem cornerMain_succ {w S R K : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (h : CornerCert S R K mem u) (n : Nat) (ih : CornerMain w S R K mem u n) :
    CornerMain w S R K mem u (n + 1) := by
  intro p q hp hq A B cv ch x y dv dh hx hy hm hv
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rcases h.step x y dv dh hm with
      ⟨x0, x', dv0, dv', rfl, rfl, hmem, hc⟩ | ⟨y0, y', dh0, dh', rfl, rfl, hmem, hc⟩
  · have hx' : ∀ b : Fin 2, (x' ++ [b]).length = w := fun b => by simp at hx ⊢; omega
    have e0 := ih p (q + 1) (by omega) (by omega) (A ++ [x0]) B (cv + dv0.val) ch (x' ++ [0]) y _ _
      (hx' 0) hy (hmem 0) (valid_corner_down 0 hv)
    have e1 := ih p (q + 1) (by omega) (by omega) (A ++ [x0]) B (cv + dv0.val) ch (x' ++ [1]) y _ _
      (hx' 1) hy (hmem 1) (valid_corner_down 1 hv)
    have e0' : 2 ^ (p + (q + 1)) * (S * (cv + ch + dv0.val) + 2 * R * n +
        2 * u (x' ++ [0]) y (dv' ++ [cornerRowCarry 0 y dh]) (cornerRowArm 0 y dh)) ≤
        2 * S * cornerBestTot w n p (q + 1) (A ++ [x0]) B (x' ++ [0]) y +
          2 ^ (p + (q + 1)) * (2 * K) := by
      simpa [show cv + dv0.val + ch = cv + ch + dv0.val by omega] using e0
    have e1' : 2 ^ (p + (q + 1)) * (S * (cv + ch + dv0.val) + 2 * R * n +
        2 * u (x' ++ [1]) y (dv' ++ [cornerRowCarry 1 y dh]) (cornerRowArm 1 y dh)) ≤
        2 * S * cornerBestTot w n p (q + 1) (A ++ [x0]) B (x' ++ [1]) y +
          2 ^ (p + (q + 1)) * (2 * K) := by
      simpa [show cv + dv0.val + ch = cv + ch + dv0.val by omega] using e1
    have hstep := corner_arith_step hc e0' e1' (cornerBestTot_down w n p (q + 1) A B x' y x0)
    rw [show p + 1 + (q + 1) = (p + (q + 1)) + 1 by omega, Nat.pow_succ]
    grind
  · have hy' : ∀ b : Fin 2, (y' ++ [b]).length = w := fun b => by simp at hy ⊢; omega
    have e0 := ih (p + 1) q (by omega) (by omega) A (B ++ [y0]) cv (ch + dh0.val) x (y' ++ [0]) _ _
      hx (hy' 0) (hmem 0) (valid_corner_right 0 hv)
    have e1 := ih (p + 1) q (by omega) (by omega) A (B ++ [y0]) cv (ch + dh0.val) x (y' ++ [1]) _ _
      hx (hy' 1) (hmem 1) (valid_corner_right 1 hv)
    have e0' : 2 ^ (p + 1 + q) * (S * (cv + ch + dh0.val) + 2 * R * n +
        2 * u x (y' ++ [0]) (cornerRowArm 0 x dv) (dh' ++ [cornerRowCarry 0 x dv])) ≤
        2 * S * cornerBestTot w n (p + 1) q A (B ++ [y0]) x (y' ++ [0]) +
          2 ^ (p + 1 + q) * (2 * K) := by
      simpa [Nat.add_assoc] using e0
    have e1' : 2 ^ (p + 1 + q) * (S * (cv + ch + dh0.val) + 2 * R * n +
        2 * u x (y' ++ [1]) (cornerRowArm 1 x dv) (dh' ++ [cornerRowCarry 1 x dv])) ≤
        2 * S * cornerBestTot w n (p + 1) q A (B ++ [y0]) x (y' ++ [1]) +
          2 ^ (p + 1 + q) * (2 * K) := by
      simpa [Nat.add_assoc] using e1
    have hstep := corner_arith_step hc e0' e1' (cornerBestTot_right w n (p + 1) q A B x y' y0)
    rw [show p + 1 + (q + 1) = (p + 1 + q) + 1 by omega, Nat.pow_succ]
    grind

private theorem cornerMain {w S R K : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (h : CornerCert S R K mem u) : ∀ n, CornerMain w S R K mem u n
  | 0 => cornerMain_zero h
  | n + 1 => cornerMain_succ h n (cornerMain h n)

private theorem sumStr_split_corner (w p q : Nat) (G : List (Fin 2) → List (Fin 2) → Nat) :
    sumStr 2 (w + p) (fun X => sumStr 2 (w + q) fun Y => G X Y) =
      sumStr 2 w fun x => sumStr 2 w fun y => sumStr 2 p fun X' => sumStr 2 q fun Y' =>
        G (x ++ X') (y ++ Y') := by
  simp only [sumStr_append]
  congr 1; funext x
  exact sumStr_comm p w _

/-- **Lower bound from a corner certificate.** If every starting corner `(x, y, 0^w, 0^w)` is in
the certificate, then for `m ≥ n + w`, the sum over all pairs of binary strings of length `m` of
`diagMax (n + 2 * w)` is at least `4^m * (R * n - K) / S`. -/
theorem CornerCert.lower {S R K : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (h : CornerCert S R K mem u) (w : Nat)
    (hstart : ∀ x y, x.length = w → y.length = w →
      mem x y (List.replicate w 0) (List.replicate w 0))
    (n m : Nat) (hm : n + w ≤ m) :
    2 ^ (2 * m) * (R * n) ≤
      S * (sumStr 2 m fun X => sumStr 2 m fun Y =>
        diagMax (n + 2 * w) fun i j => lcs (X.take i) (Y.take j)) + 2 ^ (2 * m) * K := by
  obtain ⟨p, hp⟩ : ∃ p, m = w + p := ⟨m - w, by omega⟩
  have key : ∀ x y, x.length = w → y.length = w →
      2 ^ (p + p) * (2 * R * n) ≤ 2 * S * cornerBestTot w n p p [] [] x y + 2 ^ (p + p) * (2 * K) := by
    intro x y hx hy
    have hmain := cornerMain (w := w) h n p p (by omega) (by omega) [] [] 0 0 x y _ _
      hx hy (hstart x y hx hy) (valid_corner_start w x y hx hy)
    have hle : 2 ^ (p + p) * (2 * R * n) ≤
        2 ^ (p + p) * (S * (0 + 0) + 2 * R * n + 2 * u x y (List.replicate w 0) (List.replicate w 0)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have tot : sumStr 2 m (fun X => sumStr 2 m fun Y =>
        diagMax (n + 2 * w) fun i j => lcs (X.take i) (Y.take j)) =
      sumStr 2 w fun x => sumStr 2 w fun y => cornerBestTot w n p p [] [] x y := by
    rw [hp]
    simpa [cornerBestTot, bestLcs] using
      sumStr_split_corner w p p fun X Y => diagMax (n + 2 * w) fun i j => lcs (X.take i) (Y.take j)
  have sumY : ∀ x, x.length = w →
      2 ^ w * (2 ^ (p + p) * (2 * R * n)) ≤
        2 * S * (sumStr 2 w fun y => cornerBestTot w n p p [] [] x y) +
          2 ^ w * (2 ^ (p + p) * (2 * K)) := by
    intro x hx
    have hle := sumStr_le_of_length (k := 2) w
      (f := fun _ => 2 ^ (p + p) * (2 * R * n))
      (g := fun y => 2 * S * cornerBestTot w n p p [] [] x y + 2 ^ (p + p) * (2 * K))
      (fun y hy => key x y hx hy)
    simpa [sumStr_const, sumStr_add, sumStr_mul_left] using hle
  have sumXY := sumStr_le_of_length (k := 2) w
    (f := fun _ => 2 ^ w * (2 ^ (p + p) * (2 * R * n)))
    (g := fun x => 2 * S * (sumStr 2 w fun y => cornerBestTot w n p p [] [] x y) +
      2 ^ w * (2 ^ (p + p) * (2 * K)))
    sumY
  simp only [sumStr_const, sumStr_add, sumStr_mul_left] at sumXY
  rw [← tot] at sumXY
  have hpow : 2 ^ w * (2 ^ w * 2 ^ (p + p)) = 2 ^ (2 * m) := by
    rw [← Nat.pow_add, ← Nat.pow_add, hp]
    congr 1; omega
  have h2 : 2 * (2 ^ (2 * m) * (R * n)) ≤
      2 * (S * (sumStr 2 m fun X => sumStr 2 m fun Y =>
        diagMax (n + 2 * w) fun i j => lcs (X.take i) (Y.take j)) + 2 ^ (2 * m) * K) := by
    calc 2 * (2 ^ (2 * m) * (R * n))
        = 2 ^ w * (2 ^ w * (2 ^ (p + p) * (2 * R * n))) := by rw [← hpow]; ac_rfl
      _ ≤ 2 * S * (sumStr 2 m fun X => sumStr 2 m fun Y =>
            diagMax (n + 2 * w) fun i j => lcs (X.take i) (Y.take j)) +
          2 ^ w * (2 ^ w * (2 ^ (p + p) * (2 * K))) := sumXY
      _ = 2 * (S * (sumStr 2 m fun X => sumStr 2 m fun Y =>
            diagMax (n + 2 * w) fun i j => lcs (X.take i) (Y.take j)) + 2 ^ (2 * m) * K) := by
          rw [← hpow]; grind
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-- From `CornerCert`, for every rational `p / q < 2 * R / S` (`0 < q`), there exists `N` such that
for all `m ≥ N`, `p * 2^(2 * m) * m ≤ q * total 2 m`, i.e., `E[L_m] / m ≥ p / q`.
This plugs directly into the rational fourth-moment limit bridge in `DiagLimit.lean`. -/
theorem CornerCert.asymptotic_total_lower {S R K : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (h : CornerCert S R K mem u) (w : Nat)
    (hstart : ∀ x y, x.length = w → y.length = w →
      mem x y (List.replicate w 0) (List.replicate w 0))
    (hS : 0 < S) {p q : Nat} (hq : 0 < q) (hlt : p * S < 2 * R * q) :
    ∃ N, ∀ m, N ≤ m → p * 2 ^ (2 * m) * m ≤ q * total 2 m := by
  refine asymptotic_total_lower_of_diag_bound (C := K + 2 * w * R) hS (fun n => ?_) hq hlt
  by_cases hn : n < 2 * w
  · have hle : R * n ≤ K + 2 * w * R := by
      have : R * n ≤ R * (2 * w) := Nat.mul_le_mul_left R (by omega)
      have : R * (2 * w) = 2 * w * R := Nat.mul_comm _ _
      omega
    have hmul := Nat.mul_le_mul_left (2 ^ (2 * n)) hle
    omega
  · have hlow := h.lower w hstart (n - 2 * w) n (by omega)
    rw [show n - 2 * w + 2 * w = n by omega] at hlow
    have hdiag : (sumStr 2 n fun X => sumStr 2 n fun Y =>
        diagMax n fun i j => lcs (X.take i) (Y.take j)) = diagTotal n := rfl
    rw [hdiag] at hlow
    have hmul : 2 ^ (2 * n) * (R * n) = 2 ^ (2 * n) * (R * (n - 2 * w)) + 2 ^ (2 * n) * (2 * w * R) := by
      have : R * n = R * (n - 2 * w) + 2 * w * R := by
        have e1 : n = (n - 2 * w) + 2 * w := by omega
        calc R * n = R * ((n - 2 * w) + 2 * w) := by rw [← e1]
          _ = R * (n - 2 * w) + R * (2 * w) := Nat.mul_add _ _ _
          _ = R * (n - 2 * w) + 2 * w * R := by rw [Nat.mul_comm R (2 * w)]
      rw [this, Nat.mul_add]
    have hK : 2 ^ (2 * n) * (K + 2 * w * R) = 2 ^ (2 * n) * K + 2 ^ (2 * n) * (2 * w * R) :=
      Nat.mul_add _ _ _
    omega

/-! ### Symmetries: bit-flip, leg-swap, and two-sided `Lead1s` dead-letter invariance -/

private theorem flip_inj_iff (a b : Fin 2) : flipLetter a = flipLetter b ↔ a = b := by
  revert a b; decide

private theorem cornerRowAux_comp (b : Fin 2) :
    ∀ (t d : List (Fin 2)) (Tp Rp : Nat),
      cornerRowAux (flipLetter b) (t.map flipLetter) d Tp Rp = cornerRowAux b t d Tp Rp := by
  intro t
  induction t with
  | nil => intro d Tp Rp; cases d <;> rfl
  | cons tj t ih =>
    intro d Tp Rp
    cases d with
    | nil => rfl
    | cons dj d => simp only [List.map_cons, cornerRowAux, flip_inj_iff, ih]

theorem cornerRowArm_comp (b : Fin 2) (t d : List (Fin 2)) :
    cornerRowArm (flipLetter b) (t.map flipLetter) d = cornerRowArm b t d := by
  simp only [cornerRowArm, cornerRowAux_comp]

theorem cornerRowCarry_comp (b : Fin 2) (t d : List (Fin 2)) :
    cornerRowCarry (flipLetter b) (t.map flipLetter) d = cornerRowCarry b t d := by
  unfold cornerRowCarry cornerRowCarryNat
  rw [cornerRowAux_comp]

/-- Zero the leading `leadOnes d` letters of `t` (those behind initial `1`-steps of `d`). -/
def zeroLead1s : List (Fin 2) → List (Fin 2) → List (Fin 2)
  | tj :: t, dj :: d => if dj = 1 then 0 :: zeroLead1s t d else tj :: t
  | t, _ => t

theorem zeroLead1s_length : ∀ (t d : List (Fin 2)), (zeroLead1s t d).length = t.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: t, dj :: d => by
    simp only [zeroLead1s]
    split <;> simp [zeroLead1s_length t d]

private theorem cornerRowAux_zeroLead1s (b : Fin 2) :
    ∀ (t d : List (Fin 2)) (Tp : Nat),
      cornerRowAux b (zeroLead1s t d) d Tp Tp = cornerRowAux b t d Tp Tp := by
  intro t
  induction t with
  | nil => intro d Tp; cases d <;> rfl
  | cons tj t ih =>
    intro d Tp
    cases d with
    | nil => rfl
    | cons dj d =>
      simp only [zeroLead1s]
      by_cases h1 : dj = 1
      · subst h1
        have hmax1 : max (max Tp (Tp + 1)) (Tp + if b = (0 : Fin 2) then 1 else 0) = Tp + 1 := by
          split <;> omega
        have hmax2 : max (max Tp (Tp + 1)) (Tp + if b = tj then 1 else 0) = Tp + 1 := by
          split <;> omega
        simp only [↓reduceIte, cornerRowAux, Fin.val_one]
        simp only [hmax1, hmax2, ih d (Tp + 1)]
      · simp only [h1, ↓reduceIte]

theorem cornerRowArm_zeroLead1s (b : Fin 2) (t d : List (Fin 2)) :
    cornerRowArm b (zeroLead1s t d) d = cornerRowArm b t d := by
  simp [cornerRowArm, cornerRowAux_zeroLead1s]

theorem cornerRowCarry_zeroLead1s (b : Fin 2) (t d : List (Fin 2)) :
    cornerRowCarry b (zeroLead1s t d) d = cornerRowCarry b t d := by
  unfold cornerRowCarry cornerRowCarryNat
  rw [cornerRowAux_zeroLead1s]

private theorem cornerRowAux_lead1s_preserve (b : Fin 2) :
    ∀ (t d : List (Fin 2)) (Tp : Nat),
      zeroLead1s t (cornerRowAux b t d Tp Tp).1 = zeroLead1s (zeroLead1s t d) (cornerRowAux b t d Tp Tp).1 := by
  intro t
  induction t with
  | nil => intro d Tp; cases d <;> rfl
  | cons tj t ih =>
    intro d Tp
    cases d with
    | nil => rfl
    | cons dj d =>
      by_cases h1 : dj = 1
      · subst h1
        have hmax : max (max Tp (Tp + 1)) (Tp + if b = tj then 1 else 0) = Tp + 1 := by
          split <;> omega
        have hlt : Tp < Tp + 1 := by omega
        simp only [zeroLead1s, ↓reduceIte, cornerRowAux, Fin.val_one]
        simp only [hmax, hlt, ↓reduceIte]
        congr 1
        exact ih d (Tp + 1)
      · simp only [zeroLead1s, h1, ↓reduceIte]

theorem zeroLead1s_cornerRowArm (b : Fin 2) (t d : List (Fin 2)) :
    zeroLead1s (zeroLead1s t d) (cornerRowArm b t d) = zeroLead1s t (cornerRowArm b t d) :=
  (cornerRowAux_lead1s_preserve b t d 0).symm

theorem zeroLead1s_snoc_preserve (t' d' : List (Fin 2)) (b c : Fin 2) :
    zeroLead1s (zeroLead1s t' d' ++ [b]) (d' ++ [c]) = zeroLead1s (t' ++ [b]) (d' ++ [c]) := by
  induction t' generalizing d' with
  | nil => cases d' <;> rfl
  | cons tj t' ih =>
    cases d' with
    | nil => rfl
    | cons dj d' =>
      by_cases h1 : dj = 1
      · subst h1
        simp only [zeroLead1s, List.cons_append, ↓reduceIte]
        congr 1
        exact ih d'
      · simp only [zeroLead1s, h1, ↓reduceIte]

/-- Bit-flip symmetry preserves `CornerStep`. -/
theorem cornerStep_comp {S R : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hm : ∀ x y dv dh, mem (x.map flipLetter) (y.map flipLetter) dv dh ↔ mem x y dv dh)
    (hu : ∀ x y dv dh, u (x.map flipLetter) (y.map flipLetter) dv dh = u x y dv dh)
    {x y dv dh : List (Fin 2)} (h : CornerStep S R mem u x y dv dh) :
    CornerStep S R mem u (x.map flipLetter) (y.map flipLetter) dv dh := by
  have hsnoc : ∀ (l : List (Fin 2)) (b : Fin 2),
      l.map flipLetter ++ [b] = (l ++ [flipLetter b]).map flipLetter := fun l b => by
    simp [show flipLetter (flipLetter b) = b by revert b; decide]
  have f0 : flipLetter 0 = 1 := rfl
  have f1 : flipLetter 1 = 0 := rfl
  rcases h with ⟨x0, x', dv0, dv', rfl, rfl, hmem, hc⟩ | ⟨y0, y', dh0, dh', rfl, rfl, hmem, hc⟩
  · refine Or.inl ⟨flipLetter x0, x'.map flipLetter, dv0, dv', rfl, rfl, fun b => ?_, ?_⟩
    · rw [hsnoc, show cornerRowCarry b (y.map flipLetter) dh = cornerRowCarry (flipLetter b) y dh by
        simpa [show flipLetter (flipLetter b) = b by revert b; decide] using
          (cornerRowCarry_comp (flipLetter b) y dh),
        show cornerRowArm b (y.map flipLetter) dh = cornerRowArm (flipLetter b) y dh by
        simpa [show flipLetter (flipLetter b) = b by revert b; decide] using
          (cornerRowArm_comp (flipLetter b) y dh), hm]
      exact hmem (flipLetter b)
    · rw [hu, hsnoc, hsnoc,
        show cornerRowCarry 0 (y.map flipLetter) dh = cornerRowCarry 1 y dh by
          simpa [f1] using cornerRowCarry_comp 1 y dh,
        show cornerRowArm 0 (y.map flipLetter) dh = cornerRowArm 1 y dh by
          simpa [f1] using cornerRowArm_comp 1 y dh,
        show cornerRowCarry 1 (y.map flipLetter) dh = cornerRowCarry 0 y dh by
          simpa [f0] using cornerRowCarry_comp 0 y dh,
        show cornerRowArm 1 (y.map flipLetter) dh = cornerRowArm 0 y dh by
          simpa [f0] using cornerRowArm_comp 0 y dh,
        f0, f1, hu, hu]
      omega
  · refine Or.inr ⟨flipLetter y0, y'.map flipLetter, dh0, dh', rfl, rfl, fun b => ?_, ?_⟩
    · rw [hsnoc, show cornerRowCarry b (x.map flipLetter) dv = cornerRowCarry (flipLetter b) x dv by
        simpa [show flipLetter (flipLetter b) = b by revert b; decide] using
          (cornerRowCarry_comp (flipLetter b) x dv),
        show cornerRowArm b (x.map flipLetter) dv = cornerRowArm (flipLetter b) x dv by
        simpa [show flipLetter (flipLetter b) = b by revert b; decide] using
          (cornerRowArm_comp (flipLetter b) x dv), hm]
      exact hmem (flipLetter b)
    · rw [hu, hsnoc, hsnoc,
        show cornerRowCarry 0 (x.map flipLetter) dv = cornerRowCarry 1 x dv by
          simpa [f1] using cornerRowCarry_comp 1 x dv,
        show cornerRowArm 0 (x.map flipLetter) dv = cornerRowArm 1 x dv by
          simpa [f1] using cornerRowArm_comp 1 x dv,
        show cornerRowCarry 1 (x.map flipLetter) dv = cornerRowCarry 0 x dv by
          simpa [f0] using cornerRowCarry_comp 0 x dv,
        show cornerRowArm 1 (x.map flipLetter) dv = cornerRowArm 0 x dv by
          simpa [f0] using cornerRowArm_comp 0 x dv,
        f0, f1, hu, hu]
      omega

/-- Leg-swap symmetry preserves `CornerStep`. -/
theorem cornerStep_swap {S R : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hm : ∀ x y dv dh, mem y x dh dv ↔ mem x y dv dh)
    (hu : ∀ x y dv dh, u y x dh dv = u x y dv dh)
    {x y dv dh : List (Fin 2)} (h : CornerStep S R mem u x y dv dh) :
    CornerStep S R mem u y x dh dv := by
  rcases h with ⟨x0, x', dv0, dv', rfl, rfl, hmem, hc⟩ | ⟨y0, y', dh0, dh', rfl, rfl, hmem, hc⟩
  · refine Or.inr ⟨x0, x', dv0, dv', rfl, rfl, fun b => (hm _ _ _ _).mpr (hmem b), ?_⟩
    rw [hu (x0 :: x') y, hu (x' ++ [0]) y, hu (x' ++ [1]) y]; exact hc
  · refine Or.inl ⟨y0, y', dh0, dh', rfl, rfl, fun b => (hm _ _ _ _).mpr (hmem b), ?_⟩
    rw [hu x (y0 :: y'), hu x (y' ++ [0]), hu x (y' ++ [1])]; exact hc

/-- Two-sided `Lead1s` invariance preserves `CornerStep` whenever `mem` and `u` depend only on
`(zeroLead1s x dv, zeroLead1s y dh, dv, dh)`. -/
theorem cornerStep_of_zeroLead1s {S R : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hm : ∀ x y dv dh, mem (zeroLead1s x dv) (zeroLead1s y dh) dv dh ↔ mem x y dv dh)
    (hu : ∀ x y dv dh, u (zeroLead1s x dv) (zeroLead1s y dh) dv dh = u x y dv dh)
    {x y dv dh : List (Fin 2)}
    (h : CornerStep S R mem u (zeroLead1s x dv) (zeroLead1s y dh) dv dh) :
    CornerStep S R mem u x y dv dh := by
  have hml : ∀ x y dv dh, mem x y dv dh ↔ mem (zeroLead1s x dv) (zeroLead1s y dh) dv dh :=
    fun x y dv dh => (hm x y dv dh).symm
  rcases h with ⟨x0, x', dv0, dv', hx, hdv, hmem, hc⟩ | ⟨y0, y', dh0, dh', hy, hdh, hmem, hc⟩
  · subst hdv
    cases x with
    | nil => simp [zeroLead1s] at hx
    | cons ax xtail =>
      have hxt : x' = if dv0 = 1 then zeroLead1s xtail dv' else xtail := by
        simp only [zeroLead1s] at hx
        by_cases h1 : dv0 = 1
        · simp only [h1, ↓reduceIte] at hx ⊢; cases hx; rfl
        · simp only [h1, ↓reduceIte] at hx ⊢; cases hx; rfl
      have hsub_x : ∀ b c : Fin 2, zeroLead1s (x' ++ [b]) (dv' ++ [c]) = zeroLead1s (xtail ++ [b]) (dv' ++ [c]) := by
        intro b c; rw [hxt]; split
        · exact zeroLead1s_snoc_preserve xtail dv' b c
        · rfl
      have hsub_y : ∀ b : Fin 2,
          zeroLead1s (zeroLead1s y dh) (cornerRowArm b (zeroLead1s y dh) dh) =
            zeroLead1s y (cornerRowArm b y dh) := by
        intro b; rw [cornerRowArm_zeroLead1s, zeroLead1s_cornerRowArm]
      have hcarry : ∀ b : Fin 2, cornerRowCarry b (zeroLead1s y dh) dh = cornerRowCarry b y dh :=
        fun b => cornerRowCarry_zeroLead1s b y dh
      have harm : ∀ b : Fin 2, cornerRowArm b (zeroLead1s y dh) dh = cornerRowArm b y dh :=
        fun b => cornerRowArm_zeroLead1s b y dh
      refine Or.inl ⟨ax, xtail, dv0, dv', rfl, rfl, fun b => ?_, ?_⟩
      · have hb := (hml _ _ _ _).mp (hmem b)
        rw [hsub_x, hsub_y, hcarry, harm] at hb
        exact (hm _ _ _ _).mp hb
      · rw [hu] at hc
        have hu' : ∀ b : Fin 2,
            u (x' ++ [b]) (zeroLead1s y dh) (dv' ++ [cornerRowCarry b (zeroLead1s y dh) dh])
              (cornerRowArm b (zeroLead1s y dh) dh) =
            u (xtail ++ [b]) y (dv' ++ [cornerRowCarry b y dh]) (cornerRowArm b y dh) := by
          intro b
          rw [← hu, hsub_x, hsub_y, hcarry, harm, hu]
        rw [hu' 0, hu' 1] at hc
        exact hc
  · subst hdh
    cases y with
    | nil => simp [zeroLead1s] at hy
    | cons ay ytail =>
      have hyt : y' = if dh0 = 1 then zeroLead1s ytail dh' else ytail := by
        simp only [zeroLead1s] at hy
        by_cases h1 : dh0 = 1
        · simp only [h1, ↓reduceIte] at hy ⊢; cases hy; rfl
        · simp only [h1, ↓reduceIte] at hy ⊢; cases hy; rfl
      have hsub_y : ∀ b c : Fin 2, zeroLead1s (y' ++ [b]) (dh' ++ [c]) = zeroLead1s (ytail ++ [b]) (dh' ++ [c]) := by
        intro b c; rw [hyt]; split
        · exact zeroLead1s_snoc_preserve ytail dh' b c
        · rfl
      have hsub_x : ∀ b : Fin 2,
          zeroLead1s (zeroLead1s x dv) (cornerRowArm b (zeroLead1s x dv) dv) =
            zeroLead1s x (cornerRowArm b x dv) := by
        intro b; rw [cornerRowArm_zeroLead1s, zeroLead1s_cornerRowArm]
      have hcarry : ∀ b : Fin 2, cornerRowCarry b (zeroLead1s x dv) dv = cornerRowCarry b x dv :=
        fun b => cornerRowCarry_zeroLead1s b x dv
      have harm : ∀ b : Fin 2, cornerRowArm b (zeroLead1s x dv) dv = cornerRowArm b x dv :=
        fun b => cornerRowArm_zeroLead1s b x dv
      refine Or.inr ⟨ay, ytail, dh0, dh', rfl, rfl, fun b => ?_, ?_⟩
      · have hb := (hml _ _ _ _).mp (hmem b)
        rw [hsub_x, hsub_y, hcarry, harm] at hb
        exact (hm _ _ _ _).mp hb
      · rw [hu] at hc
        have hu' : ∀ b : Fin 2,
            u (zeroLead1s x dv) (y' ++ [b]) (cornerRowArm b (zeroLead1s x dv) dv)
              (dh' ++ [cornerRowCarry b (zeroLead1s x dv) dv]) =
            u x (ytail ++ [b]) (cornerRowArm b x dv) (dh' ++ [cornerRowCarry b x dv]) := by
          intro b
          rw [← hu, hsub_x, hsub_y, hcarry, harm, hu]
        rw [hu' 0, hu' 1] at hc
        exact hc

end Stats.Sequences
