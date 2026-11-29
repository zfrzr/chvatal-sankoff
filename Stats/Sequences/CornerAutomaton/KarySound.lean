import Stats.Sequences.CornerAutomaton.KaryDiagLimit

/-!
# The `k`-ary balanced corner automaton: soundness of certificates (Proposition 8.1)

Generalizes `CornerAutomaton/Sound.lean` from binary windows (`Fin 2`) to arbitrary finite
alphabets `Fin k` (`k : Nat`), while keeping the vertical and horizontal arms binary (`Fin 2`,
since appending one letter still changes `lcs` by `0` or `1`).

Main results (all in Lean 4 core, no Mathlib, no real numbers):
- `valid_karyCorner_start`, `valid_karyCorner_down`, `valid_karyCorner_right`:
  validity of L-corners over `Fin k` under `DOWN` and `RIGHT` moves.
- `KaryCornerCert.lower`: exact finite diagonal-maximum bound from any `k`-ary certificate
  satisfying `k * (u(s) + R) ≤ k * S * r_α + ∑_{b : Fin k} u(δ_α(s, b))`.
- `KaryCornerCert.asymptotic_total_lower`: via `KaryDiagLimit.lean`, for any `0 < k`, `0 < S`,
  and rational `p / q < R / S` (`0 < q`), there exists `N` such that for all `m ≥ N`,
  `p * k^(2 * m) * m ≤ q * total k m`, i.e., `E[L_{m,k}] / m ≥ p / q`.
- `karyCornerStep_perm`, `karyCornerStep_swap`, `karyCornerStep_of_zeroLead1s`:
  exactness of `S_k × Z_2` symmetry and two-sided `Lead1s` dead-letter invariance.
-/

namespace Stats.Sequences

/-! ### Uncapped `k`-ary LCS row step with binary arm and carry -/

/-- One uncapped LCS DP row update for letter `b : Fin k` along window `t : List (Fin k)` and
binary arm `d : List (Fin 2)`. Returns `(new_arm, carry)` where `carry ∈ {0, 1}`. -/
def karyCornerRowAux {k : Nat} (b : Fin k) :
    List (Fin k) → List (Fin 2) → Nat → Nat → List (Fin 2) × Nat
  | tj :: t, dj :: d, Tp, Rp =>
    let Rc := max (max Rp (Tp + dj.val)) (Tp + if b = tj then 1 else 0)
    let bit : Fin 2 := if Rp < Rc then 1 else 0
    let res := karyCornerRowAux b t d (Tp + dj.val) Rc
    (bit :: res.1, res.2)
  | _, _, Tp, Rp => ([], Rp - Tp)

/-- Uncapped row arm for letter `b : Fin k` along `(t, d)`. -/
def karyCornerRowArm {k : Nat} (b : Fin k) (t : List (Fin k)) (d : List (Fin 2)) : List (Fin 2) :=
  (karyCornerRowAux b t d 0 0).1

/-- Carry bit (`0` or `1`) at the end of the uncapped row step. -/
def karyCornerRowCarryNat {k : Nat} (b : Fin k) (t : List (Fin k)) (d : List (Fin 2)) : Nat :=
  (karyCornerRowAux b t d 0 0).2

/-- Carry bit as `Fin 2`. -/
def karyCornerRowCarry {k : Nat} (b : Fin k) (t : List (Fin k)) (d : List (Fin 2)) : Fin 2 :=
  if karyCornerRowCarryNat b t d = 0 then 0 else 1

private theorem karyCornerRowAux_step_bounds {k : Nat} (b tj : Fin k) (dj : Fin 2) {Tp Rp : Nat}
    (h1 : Tp ≤ Rp) (h2 : Rp ≤ Tp + 1) :
    let Rc := max (max Rp (Tp + dj.val)) (Tp + if b = tj then 1 else 0)
    Rp ≤ Rc ∧ Rc ≤ Rp + 1 ∧ Tp + dj.val ≤ Rc ∧ Rc ≤ Tp + dj.val + 1 := by
  have hd := dj.isLt
  dsimp only []
  by_cases hbt : b = tj <;> simp only [hbt, ↓reduceIte] <;> omega

theorem karyCornerRowAux_props {k : Nat} (b : Fin k) :
    ∀ (t : List (Fin k)) (d : List (Fin 2)) (Tp Rp : Nat),
      t.length = d.length → Tp ≤ Rp → Rp ≤ Tp + 1 →
      let res := karyCornerRowAux b t d Tp Rp
      res.1.length = t.length ∧
      res.2 ≤ 1 ∧
      Rp + cnt res.1 = Tp + cnt d + res.2 := by
  intro t
  induction t with
  | nil =>
    intro d Tp Rp hlen h1 h2
    cases d with
    | nil => simp [karyCornerRowAux]; omega
    | cons _ _ => simp at hlen
  | cons tj t ih =>
    intro d Tp Rp hlen h1 h2
    cases d with
    | nil => simp at hlen
    | cons dj d =>
      simp only [List.length_cons] at hlen
      have hlen' : t.length = d.length := by omega
      obtain ⟨hR1, hR2, hT1, hT2⟩ := karyCornerRowAux_step_bounds b tj dj h1 h2
      have hih := ih d (Tp + dj.val) (max (max Rp (Tp + dj.val)) (Tp + if b = tj then 1 else 0))
        hlen' hT1 hT2
      simp only [karyCornerRowAux, List.length_cons, cnt_cons]
      refine ⟨by omega, hih.2.1, ?_⟩
      by_cases hlt : Rp < max (max Rp (Tp + dj.val)) (Tp + if b = tj then 1 else 0)
      · simp only [hlt, ↓reduceIte, Fin.val_one]; omega
      · simp only [hlt, ↓reduceIte, Fin.val_zero]; omega

theorem karyCornerRowArm_length {k : Nat} (b : Fin k) {t : List (Fin k)} {d : List (Fin 2)}
    (h : t.length = d.length) : (karyCornerRowArm b t d).length = t.length :=
  (karyCornerRowAux_props b t d 0 0 h (Nat.le_refl _) (by omega)).1

theorem karyCornerRowCarryNat_le_one {k : Nat} (b : Fin k) {t : List (Fin k)} {d : List (Fin 2)}
    (h : t.length = d.length) : karyCornerRowCarryNat b t d ≤ 1 :=
  (karyCornerRowAux_props b t d 0 0 h (Nat.le_refl _) (by omega)).2.1

theorem karyCornerRow_cnt_eq {k : Nat} (b : Fin k) {t : List (Fin k)} {d : List (Fin 2)}
    (h : t.length = d.length) :
    cnt (karyCornerRowArm b t d) = cnt d + karyCornerRowCarryNat b t d := by
  have := (karyCornerRowAux_props b t d 0 0 h (Nat.le_refl _) (by omega)).2.2
  simp only [karyCornerRowArm, karyCornerRowCarryNat] at *
  omega

theorem karyCornerRowCarry_val {k : Nat} (b : Fin k) {t : List (Fin k)} {d : List (Fin 2)}
    (h : t.length = d.length) : (karyCornerRowCarry b t d).val = karyCornerRowCarryNat b t d := by
  have hle := karyCornerRowCarryNat_le_one b h
  unfold karyCornerRowCarry
  split <;> simp <;> omega

private theorem kary_add_max3_le {c a b d L : Nat} (ha : c + a ≤ L) (hb : c + b ≤ L)
    (hd : c + d ≤ L) : c + max (max a b) d ≤ L := by
  simp only [Nat.max_def]; split <;> split <;> omega

private theorem kary_lcs_snoc_snoc {k : Nat} (A Q : List (Fin k)) (x : Fin k) :
    lcs A Q + 1 ≤ lcs (A ++ [x]) (Q ++ [x]) := by
  have := lcs_append_append_ge A [x] Q [x]
  simpa [lcs_cons_cons] using this

theorem karyCornerRowAux_valid {k : Nat} (b : Fin k) (c : Nat) (A : List (Fin k)) :
    ∀ (t : List (Fin k)) (d : List (Fin 2)) (Tp Rp : Nat) (Q : List (Fin k)),
      Tp ≤ Rp → Rp ≤ Tp + 1 →
      c + Tp ≤ lcs A Q → c + Rp ≤ lcs (A ++ [b]) Q →
      (∀ j, c + Tp + cnt (d.take j) ≤ lcs A (Q ++ t.take j)) →
      ∀ j, c + Rp + cnt ((karyCornerRowAux b t d Tp Rp).1.take j) ≤
        lcs (A ++ [b]) (Q ++ t.take j) := by
  intro t
  induction t with
  | nil =>
    intro d Tp Rp Q _ _ _ hR _ j
    cases d <;> simp [karyCornerRowAux] <;> omega
  | cons tj t ih =>
    intro d Tp Rp Q h1 h2 hT hR hv j
    have hmono : lcs (A ++ [b]) Q ≤ lcs (A ++ [b]) (Q ++ (tj :: t).take j) :=
      lcs_mono_right _ (List.sublist_append_left Q _)
    cases d with
    | nil => simp [karyCornerRowAux]; omega
    | cons dj d =>
      cases j with
      | zero => simp [karyCornerRowAux]; omega
      | succ j =>
        obtain ⟨hR1, hR2, hT1, hT2⟩ := karyCornerRowAux_step_bounds b tj dj h1 h2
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
            have := kary_lcs_snoc_snoc A Q b
            simp only [↓reduceIte]; omega
          · simp only [hbt, ↓reduceIte]
            have : lcs A Q ≤ lcs (A ++ [b]) (Q ++ [tj]) :=
              Nat.le_trans (lcs_mono_left (List.sublist_append_left A _) _)
                (lcs_mono_right _ (List.sublist_append_left Q _))
            omega
        let Rc := max (max Rp (Tp + dj.val)) (Tp + if b = tj then 1 else 0)
        have key := ih d (Tp + dj.val) Rc (Q ++ [tj]) hT1 hT2 hT'
          (kary_add_max3_le hR_a hR_b hR_c)
          (fun j => by
            have := hv (j + 1)
            simpa [Nat.add_assoc] using this) j
        simp only [karyCornerRowAux, List.take_succ_cons, cnt_cons]
        simp only [List.append_assoc, List.singleton_append] at key
        by_cases hlt : Rp < max (max Rp (Tp + dj.val)) (Tp + if b = tj then 1 else 0)
        · simp only [hlt, ↓reduceIte, Fin.val_one]; dsimp only [Rc] at key; omega
        · simp only [hlt, ↓reduceIte, Fin.val_zero]; dsimp only [Rc] at key; omega

/-! ### Validity of a `k`-ary L-corner and the two moves -/

/-- The `k`-ary L-corner `(x, y, dv, dh)` is valid at consumed prefixes `(A, B)` with leg bases `(cv, ch)`. -/
def ValidKaryCorner {k : Nat} (cv ch : Nat) (A B x y : List (Fin k)) (dv dh : List (Fin 2)) : Prop :=
  dv.length = x.length ∧
  dh.length = y.length ∧
  cv + cnt dv = ch + cnt dh ∧
  (∀ i, cv + cnt (dv.take i) ≤ lcs (A ++ x.take i) (B ++ y)) ∧
  (∀ j, ch + cnt (dh.take j) ≤ lcs (A ++ x) (B ++ y.take j))

theorem ValidKaryCorner.symm {k : Nat} {cv ch : Nat} {A B x y : List (Fin k)} {dv dh : List (Fin 2)}
    (h : ValidKaryCorner cv ch A B x y dv dh) : ValidKaryCorner ch cv B A y x dh dv := by
  rcases h with ⟨hlv, hlh, heq, hv, hh⟩
  refine ⟨hlh, hlv, heq.symm, fun i => ?_, fun j => ?_⟩
  · rw [lcs_comm]; exact hh i
  · rw [lcs_comm]; exact hv j

theorem valid_karyCorner_start {k : Nat} (w : Nat) (x y : List (Fin k))
    (hx : x.length = w) (hy : y.length = w) :
    ValidKaryCorner 0 0 [] [] x y (List.replicate w 0) (List.replicate w 0) := by
  refine ⟨by simp [hx], by simp [hy], by simp [cnt_replicate_zero], fun i => ?_, fun j => ?_⟩
  · rw [cnt_take_replicate_zero]; exact Nat.zero_le _
  · rw [cnt_take_replicate_zero]; exact Nat.zero_le _

theorem valid_karyCorner_down {k : Nat} {cv ch : Nat} {A B x' y : List (Fin k)}
    {dv' dh : List (Fin 2)} {x0 : Fin k} {dv0 : Fin 2}
    (b : Fin k) (h : ValidKaryCorner cv ch A B (x0 :: x') y (dv0 :: dv') dh) :
    ValidKaryCorner (cv + dv0.val) ch (A ++ [x0]) B (x' ++ [b]) y
      (dv' ++ [karyCornerRowCarry b y dh]) (karyCornerRowArm b y dh) := by
  rcases h with ⟨hlv, hlh, heq, hv, hh⟩
  have hly : y.length = dh.length := hlh.symm
  have hlen_arm : (karyCornerRowArm b y dh).length = y.length := karyCornerRowArm_length b hly
  have hcarry : (karyCornerRowCarry b y dh).val = karyCornerRowCarryNat b y dh := karyCornerRowCarry_val b hly
  have hcnt : cnt (karyCornerRowArm b y dh) = cnt dh + karyCornerRowCarryNat b y dh := karyCornerRow_cnt_eq b hly
  have heq' : (cv + dv0.val) + cnt (dv' ++ [karyCornerRowCarry b y dh]) = ch + cnt (karyCornerRowArm b y dh) := by
    simp only [cnt_append, cnt_cons, cnt_nil, Nat.add_zero] at heq ⊢
    omega
  have hAx : (A ++ [x0]) ++ (x' ++ [b]) = (A ++ (x0 :: x')) ++ [b] := by
    simp [List.append_assoc]
  have hh0 : ch ≤ lcs (A ++ (x0 :: x')) B := by simpa using hh 0
  have hh' : ∀ j, ch + cnt ((karyCornerRowArm b y dh).take j) ≤
      lcs ((A ++ [x0]) ++ (x' ++ [b])) (B ++ y.take j) := by
    intro j
    rw [hAx]
    have key := karyCornerRowAux_valid b ch (A ++ (x0 :: x')) y dh 0 0 B (Nat.le_refl _) (by omega)
      hh0 (Nat.le_trans hh0 (lcs_mono_left (List.sublist_append_left _ _) _))
      (fun j' => by simpa using hh j') j
    simpa [karyCornerRowArm] using key
  have hv' : ∀ i, (cv + dv0.val) + cnt ((dv' ++ [karyCornerRowCarry b y dh]).take i) ≤
      lcs ((A ++ [x0]) ++ (x' ++ [b]).take i) (B ++ y) := by
    intro i
    have hdv' : dv'.length = x'.length := by simp at hlv; omega
    by_cases hi : i ≤ x'.length
    · have ht1 : (dv' ++ [karyCornerRowCarry b y dh]).take i = dv'.take i := by
        rw [List.take_append_of_le_length (by omega)]
      have ht2 : (x' ++ [b]).take i = x'.take i := by
        rw [List.take_append_of_le_length hi]
      rw [ht1, ht2]
      have hprev := hv (i + 1)
      simp only [List.take_succ_cons, cnt_cons, List.append_assoc, List.singleton_append] at hprev ⊢
      omega
    · have ht1 : (dv' ++ [karyCornerRowCarry b y dh]).take i = dv' ++ [karyCornerRowCarry b y dh] := by
        apply List.take_of_length_le; simp; omega
      have ht2 : (x' ++ [b]).take i = x' ++ [b] := by
        apply List.take_of_length_le; simp; omega
      rw [ht1, ht2, heq']
      have hcorner := hh' y.length
      rw [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (by omega)] at hcorner
      exact hcorner
  refine ⟨by simp at hlv ⊢; omega, hlen_arm, heq', hv', hh'⟩

theorem valid_karyCorner_right {k : Nat} {cv ch : Nat} {A B x y' : List (Fin k)}
    {dv dh' : List (Fin 2)} {y0 : Fin k} {dh0 : Fin 2}
    (b : Fin k) (h : ValidKaryCorner cv ch A B x (y0 :: y') dv (dh0 :: dh')) :
    ValidKaryCorner cv (ch + dh0.val) A (B ++ [y0]) x (y' ++ [b])
      (karyCornerRowArm b x dv) (dh' ++ [karyCornerRowCarry b x dv]) :=
  (valid_karyCorner_down b h.symm).symm

/-! ### `k`-ary corner certificates (Proposition 8.1) -/

/-- State `(x, y, dv, dh)` has a `DOWN` or `RIGHT` move satisfying Equation (8.1):
`k * (u(s) + R) ≤ k * S * r_α + ∑_{b : Fin k} u(δ_α(s, b))`. -/
def KaryCornerStep (k S R : Nat)
    (mem : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Prop)
    (u : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Nat)
    (x y : List (Fin k)) (dv dh : List (Fin 2)) : Prop :=
  (∃ x0 x' dv0 dv', x = x0 :: x' ∧ dv = dv0 :: dv' ∧
    (∀ b : Fin k, mem (x' ++ [b]) y (dv' ++ [karyCornerRowCarry b y dh]) (karyCornerRowArm b y dh)) ∧
    k * (u x y dv dh + R) ≤ k * S * dv0.val +
      sumFin k fun b => u (x' ++ [b]) y (dv' ++ [karyCornerRowCarry b y dh]) (karyCornerRowArm b y dh)) ∨
  (∃ y0 y' dh0 dh', y = y0 :: y' ∧ dh = dh0 :: dh' ∧
    (∀ b : Fin k, mem x (y' ++ [b]) (karyCornerRowArm b x dv) (dh' ++ [karyCornerRowCarry b x dv])) ∧
    k * (u x y dv dh + R) ≤ k * S * dh0.val +
      sumFin k fun b => u x (y' ++ [b]) (karyCornerRowArm b x dv) (dh' ++ [karyCornerRowCarry b x dv]))

/-- A `k`-ary corner-automaton certificate (Proposition 8.1). -/
structure KaryCornerCert (k S R K : Nat)
    (mem : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Prop)
    (u : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Nat) : Prop where
  bound : ∀ x y dv dh, mem x y dv dh → u x y dv dh ≤ K
  step : ∀ x y dv dh, mem x y dv dh → KaryCornerStep k S R mem u x y dv dh

/-- Polymorphic `bestLcs` over `Fin k`. -/
def karyBestLcs {k : Nat} (n : Nat) (A Bq X Y : List (Fin k)) : Nat :=
  diagMax n fun i j => lcs (A ++ X.take i) (Bq ++ Y.take j)

/-- Total of `karyBestLcs (n + 2 * w)` over `p` further letters of `X` and `q` further letters of `Y`. -/
def karyCornerBestTot (k w n p q : Nat) (A B x y : List (Fin k)) : Nat :=
  sumStr k p fun X' => sumStr k q fun Y' => karyBestLcs (n + 2 * w) A B (x ++ X') (y ++ Y')

private theorem kary_lcs_corner_le_bestLcs {k : Nat} (w n : Nat) (A B x y X' Y' : List (Fin k))
    (hx : x.length = w) (hy : y.length = w) :
    lcs (A ++ x) (B ++ y) ≤ karyBestLcs (n + 2 * w) A B (x ++ X') (y ++ Y') := by
  have htakeX : (x ++ X').take w = x := by rw [← hx]; exact List.take_left
  have hle : lcs (A ++ (x ++ X').take w) (B ++ (y ++ Y').take (n + w)) ≤
      karyBestLcs (n + 2 * w) A B (x ++ X') (y ++ Y') :=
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

private theorem le_karyCornerBestTot {k : Nat} (w n p q : Nat) {A B x y : List (Fin k)} {c : Nat}
    (hx : x.length = w) (hy : y.length = w) (h : c ≤ lcs (A ++ x) (B ++ y)) :
    k ^ (p + q) * c ≤ karyCornerBestTot k w n p q A B x y := by
  have : sumStr k p (fun _ => sumStr k q fun _ => c) ≤ karyCornerBestTot k w n p q A B x y :=
    sumStr_le p fun X' => sumStr_le q fun Y' => Nat.le_trans h (kary_lcs_corner_le_bestLcs w n A B x y X' Y' hx hy)
  simpa [sumStr_const, Nat.pow_add, Nat.mul_assoc] using this

private theorem karyBestLcs_down {k : Nat} (n : Nat) (A B x' y X' Y' : List (Fin k)) (x0 b : Fin k) :
    karyBestLcs n (A ++ [x0]) B ((x' ++ [b]) ++ X') (y ++ Y') ≤
      karyBestLcs (n + 1) A B ((x0 :: x') ++ (b :: X')) (y ++ Y') := by
  refine diagMax_le fun i j hij => ?_
  have h := le_diagMax (f := fun i j => lcs (A ++ ((x0 :: x') ++ (b :: X')).take i) (B ++ (y ++ Y').take j))
    (show (i + 1) + j = n + 1 by omega)
  have heq : (A ++ [x0]) ++ ((x' ++ [b]) ++ X').take i =
      A ++ ((x0 :: x') ++ (b :: X')).take (i + 1) := by
    simp [List.append_assoc]
  simpa [karyBestLcs, heq] using h

private theorem karyBestLcs_right {k : Nat} (n : Nat) (A B x y' X' Y' : List (Fin k)) (y0 b : Fin k) :
    karyBestLcs n A (B ++ [y0]) (x ++ X') ((y' ++ [b]) ++ Y') ≤
      karyBestLcs (n + 1) A B (x ++ X') ((y0 :: y') ++ (b :: Y')) := by
  refine diagMax_le fun i j hij => ?_
  have h := le_diagMax (f := fun i j => lcs (A ++ (x ++ X').take i) (B ++ ((y0 :: y') ++ (b :: Y')).take j))
    (show i + (j + 1) = n + 1 by omega)
  have heq : (B ++ [y0]) ++ ((y' ++ [b]) ++ Y').take j =
      B ++ ((y0 :: y') ++ (b :: Y')).take (j + 1) := by
    simp [List.append_assoc]
  simpa [karyBestLcs, heq] using h

private theorem karyCornerBestTot_down {k : Nat} (w n p q : Nat) (A B x' y : List (Fin k)) (x0 : Fin k) :
    sumFin k (fun b => karyCornerBestTot k w n p q (A ++ [x0]) B (x' ++ [b]) y) ≤
      karyCornerBestTot k w (n + 1) (p + 1) q A B (x0 :: x') y := by
  simp only [karyCornerBestTot, sumStr]
  have h1 : n + 1 + 2 * w = (n + 2 * w) + 1 := by omega
  rw [h1]
  exact sumFin_le fun b =>
    sumStr_le p fun X' => sumStr_le q fun Y' => karyBestLcs_down (n + 2 * w) A B x' y X' Y' x0 b

private theorem karyCornerBestTot_right {k : Nat} (w n p q : Nat) (A B x y' : List (Fin k)) (y0 : Fin k) :
    sumFin k (fun b => karyCornerBestTot k w n p q A (B ++ [y0]) x (y' ++ [b])) ≤
      karyCornerBestTot k w (n + 1) p (q + 1) A B x (y0 :: y') := by
  simp only [karyCornerBestTot, sumStr, sumStr_sumFin_comm]
  have h1 : n + 1 + 2 * w = (n + 2 * w) + 1 := by omega
  rw [h1]
  exact sumFin_le fun b =>
    sumStr_le p fun X' => sumStr_le q fun Y' => karyBestLcs_right (n + 2 * w) A B x y' X' Y' y0 b

private theorem kary_arith_step {k W S c rew R n u K B : Nat} {ub sb : Fin k → Nat}
    (hc : k * (u + R) ≤ k * S * rew + sumFin k ub)
    (hih : ∀ b : Fin k, W * (S * (c + rew) + R * n + ub b) ≤ 2 * S * sb b + W * K)
    (hB : sumFin k sb ≤ B) :
    k * W * (S * c + R * (n + 1) + u) ≤ 2 * S * B + k * W * K := by
  have hsum := sumFin_le hih
  simp only [sumFin_add, sumFin_mul_left, sumFin_const] at hsum
  have h2 := Nat.mul_le_mul_left W hc
  have h3 := Nat.mul_le_mul_left (2 * S) hB
  generalize sumFin k ub = U at hc hsum h2
  generalize sumFin k sb = SB at hsum hB h3
  grind

private def KaryCornerMain (k w S R K : Nat)
    (mem : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Prop)
    (u : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Nat) (n : Nat) : Prop :=
  ∀ p q, n ≤ p → n ≤ q → ∀ A B cv ch x y dv dh,
    x.length = w → y.length = w →
    mem x y dv dh → ValidKaryCorner cv ch A B x y dv dh →
    k ^ (p + q) * (S * (cv + ch) + R * n + u x y dv dh) ≤
      2 * S * karyCornerBestTot k w n p q A B x y + k ^ (p + q) * K

private theorem karyCornerMain_zero {k w S R K : Nat}
    {mem : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Nat}
    (h : KaryCornerCert k S R K mem u) : KaryCornerMain k w S R K mem u 0 := by
  intro p q _ _ A B cv ch x y dv dh hx hy hm hv
  have hb := h.bound x y dv dh hm
  rcases hv with ⟨hlv, hlh, heq, hvv, _⟩
  have hcorner : cv + cnt dv ≤ lcs (A ++ x) (B ++ y) := by
    have := hvv x.length
    rw [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (by omega)] at this
    exact this
  have hsum : cv + ch ≤ 2 * lcs (A ++ x) (B ++ y) := by omega
  have hB : k ^ (p + q) * (cv + ch) ≤ 2 * karyCornerBestTot k w 0 p q A B x y := by
    have h2 : k ^ (p + q) * (cv + ch) ≤ k ^ (p + q) * (2 * lcs (A ++ x) (B ++ y)) :=
      Nat.mul_le_mul_left _ hsum
    have h3 : k ^ (p + q) * (2 * lcs (A ++ x) (B ++ y)) = 2 * (k ^ (p + q) * lcs (A ++ x) (B ++ y)) := by
      ac_rfl
    have h4 : 2 * (k ^ (p + q) * lcs (A ++ x) (B ++ y)) ≤ 2 * karyCornerBestTot k w 0 p q A B x y :=
      Nat.mul_le_mul_left 2 (le_karyCornerBestTot w 0 p q (A := A) (B := B) hx hy (Nat.le_refl _))
    omega
  have hS := Nat.mul_le_mul_left S hB
  have hK : k ^ (p + q) * u x y dv dh ≤ k ^ (p + q) * K :=
    Nat.mul_le_mul_left _ hb
  grind

private theorem karyCornerMain_succ {k w S R K : Nat}
    {mem : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Nat}
    (h : KaryCornerCert k S R K mem u) (n : Nat) (ih : KaryCornerMain k w S R K mem u n) :
    KaryCornerMain k w S R K mem u (n + 1) := by
  intro p q hp hq A B cv ch x y dv dh hx hy hm hv
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rcases h.step x y dv dh hm with
      ⟨x0, x', dv0, dv', rfl, rfl, hmem, hc⟩ | ⟨y0, y', dh0, dh', rfl, rfl, hmem, hc⟩
  · have hx' : ∀ b : Fin k, (x' ++ [b]).length = w := fun b => by simp at hx ⊢; omega
    have hih : ∀ b : Fin k,
        k ^ (p + (q + 1)) * (S * (cv + ch + dv0.val) + R * n +
          u (x' ++ [b]) y (dv' ++ [karyCornerRowCarry b y dh]) (karyCornerRowArm b y dh)) ≤
        2 * S * karyCornerBestTot k w n p (q + 1) (A ++ [x0]) B (x' ++ [b]) y +
          k ^ (p + (q + 1)) * K := by
      intro b
      have eb := ih p (q + 1) (by omega) (by omega) (A ++ [x0]) B (cv + dv0.val) ch (x' ++ [b]) y _ _
        (hx' b) hy (hmem b) (valid_karyCorner_down b hv)
      simpa [show cv + dv0.val + ch = cv + ch + dv0.val by omega] using eb
    have hstep := kary_arith_step hc hih (karyCornerBestTot_down w n p (q + 1) A B x' y x0)
    rw [show p + 1 + (q + 1) = (p + (q + 1)) + 1 by omega, Nat.pow_succ]
    grind
  · have hy' : ∀ b : Fin k, (y' ++ [b]).length = w := fun b => by simp at hy ⊢; omega
    have hih : ∀ b : Fin k,
        k ^ (p + 1 + q) * (S * (cv + ch + dh0.val) + R * n +
          u x (y' ++ [b]) (karyCornerRowArm b x dv) (dh' ++ [karyCornerRowCarry b x dv])) ≤
        2 * S * karyCornerBestTot k w n (p + 1) q A (B ++ [y0]) x (y' ++ [b]) +
          k ^ (p + 1 + q) * K := by
      intro b
      have eb := ih (p + 1) q (by omega) (by omega) A (B ++ [y0]) cv (ch + dh0.val) x (y' ++ [b]) _ _
        hx (hy' b) (hmem b) (valid_karyCorner_right b hv)
      simpa [Nat.add_assoc] using eb
    have hstep := kary_arith_step hc hih (karyCornerBestTot_right w n (p + 1) q A B x y' y0)
    rw [show p + 1 + (q + 1) = (p + 1 + q) + 1 by omega, Nat.pow_succ]
    grind

private theorem karyCornerMain {k w S R K : Nat}
    {mem : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Nat}
    (h : KaryCornerCert k S R K mem u) : ∀ n, KaryCornerMain k w S R K mem u n
  | 0 => karyCornerMain_zero h
  | n + 1 => karyCornerMain_succ h n (karyCornerMain h n)

private theorem sumStr_split_karyCorner (k w p q : Nat) (G : List (Fin k) → List (Fin k) → Nat) :
    sumStr k (w + p) (fun X => sumStr k (w + q) fun Y => G X Y) =
      sumStr k w fun x => sumStr k w fun y => sumStr k p fun X' => sumStr k q fun Y' =>
        G (x ++ X') (y ++ Y') := by
  simp only [sumStr_append]
  congr 1; funext x
  exact sumStr_comm p w _

/-- **Proposition 8.1 (finite diagonal-maximum bound).** If every starting corner
`(x, y, 0^w, 0^w)` over `Fin k` is in the certificate, then for all `m ≥ n + w`:
`k^(2*m) * (R * n) ≤ 2 * S * ∑_{X,Y ∈ (Fin k)^m} diagMax (n + 2*w) + k^(2*m) * K`. -/
theorem KaryCornerCert.lower {k S R K : Nat}
    {mem : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Nat}
    (h : KaryCornerCert k S R K mem u) (w : Nat)
    (hstart : ∀ x y : List (Fin k), x.length = w → y.length = w →
      mem x y (List.replicate w 0) (List.replicate w 0))
    (n m : Nat) (hm : n + w ≤ m) :
    k ^ (2 * m) * (R * n) ≤
      2 * S * (sumStr k m fun X => sumStr k m fun Y =>
        diagMax (n + 2 * w) fun i j => lcs (X.take i) (Y.take j)) + k ^ (2 * m) * K := by
  obtain ⟨p, hp⟩ : ∃ p, m = w + p := ⟨m - w, by omega⟩
  have key : ∀ x y : List (Fin k), x.length = w → y.length = w →
      k ^ (p + p) * (R * n) ≤ 2 * S * karyCornerBestTot k w n p p [] [] x y + k ^ (p + p) * K := by
    intro x y hx hy
    have hmain := karyCornerMain (w := w) h n p p (by omega) (by omega) [] [] 0 0 x y _ _
      hx hy (hstart x y hx hy) (valid_karyCorner_start w x y hx hy)
    have hle : k ^ (p + p) * (R * n) ≤
        k ^ (p + p) * (S * (0 + 0) + R * n + u x y (List.replicate w 0) (List.replicate w 0)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have tot : sumStr k m (fun X => sumStr k m fun Y =>
        diagMax (n + 2 * w) fun i j => lcs (X.take i) (Y.take j)) =
      sumStr k w fun x => sumStr k w fun y => karyCornerBestTot k w n p p [] [] x y := by
    rw [hp]
    simpa [karyCornerBestTot, karyBestLcs] using
      sumStr_split_karyCorner k w p p fun X Y => diagMax (n + 2 * w) fun i j => lcs (X.take i) (Y.take j)
  have sumY : ∀ x : List (Fin k), x.length = w →
      k ^ w * (k ^ (p + p) * (R * n)) ≤
        2 * S * (sumStr k w fun y => karyCornerBestTot k w n p p [] [] x y) +
          k ^ w * (k ^ (p + p) * K) := by
    intro x hx
    have hle := sumStr_le_of_length (k := k) w
      (f := fun _ => k ^ (p + p) * (R * n))
      (g := fun y => 2 * S * karyCornerBestTot k w n p p [] [] x y + k ^ (p + p) * K)
      (fun y hy => key x y hx hy)
    simpa [sumStr_const, sumStr_add, sumStr_mul_left] using hle
  have sumXY := sumStr_le_of_length (k := k) w
    (f := fun _ => k ^ w * (k ^ (p + p) * (R * n)))
    (g := fun x => 2 * S * (sumStr k w fun y => karyCornerBestTot k w n p p [] [] x y) +
      k ^ w * (k ^ (p + p) * K))
    sumY
  simp only [sumStr_const, sumStr_add, sumStr_mul_left] at sumXY
  rw [← tot] at sumXY
  have hpow : k ^ w * (k ^ w * k ^ (p + p)) = k ^ (2 * m) := by
    rw [← Nat.pow_add, ← Nat.pow_add, hp]
    congr 1; omega
  calc k ^ (2 * m) * (R * n)
      = k ^ w * (k ^ w * (k ^ (p + p) * (R * n))) := by rw [← hpow]; ac_rfl
    _ ≤ 2 * S * (sumStr k m fun X => sumStr k m fun Y =>
          diagMax (n + 2 * w) fun i j => lcs (X.take i) (Y.take j)) +
        k ^ w * (k ^ w * (k ^ (p + p) * K)) := sumXY
    _ = 2 * S * (sumStr k m fun X => sumStr k m fun Y =>
          diagMax (n + 2 * w) fun i j => lcs (X.take i) (Y.take j)) + k ^ (2 * m) * K := by
        rw [← hpow]; ac_rfl

/-- **Proposition 8.1 (asymptotic rate lower bound).** From any `k`-ary corner certificate (`0 < k`,
`0 < S`), for every rational `p / q < R / S` (`0 < q`), there exists `N` such that for all `m ≥ N`,
`p * k^(2 * m) * m ≤ q * total k m`, i.e., `E[L_{m,k}] / m ≥ p / q`. -/
theorem KaryCornerCert.asymptotic_total_lower {k S R K : Nat}
    {mem : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Nat}
    (h : KaryCornerCert k S R K mem u) (w : Nat)
    (hstart : ∀ x y : List (Fin k), x.length = w → y.length = w →
      mem x y (List.replicate w 0) (List.replicate w 0))
    (hk : 0 < k) (hS : 0 < S) {p q : Nat} (hq : 0 < q) (hlt : p * S < R * q) :
    ∃ N, ∀ m, N ≤ m → p * k ^ (2 * m) * m ≤ q * total k m := by
  refine asymptotic_total_lower_of_diag_bound_k (C := K + 2 * w * R) hk hS (fun n => ?_) hq hlt
  by_cases hn : n < 2 * w
  · have hle : R * n ≤ K + 2 * w * R := by
      have : R * n ≤ R * (2 * w) := Nat.mul_le_mul_left R (by omega)
      have : R * (2 * w) = 2 * w * R := Nat.mul_comm _ _
      omega
    have hmul := Nat.mul_le_mul_left (k ^ (2 * n)) hle
    omega
  · have hlow := h.lower w hstart (n - 2 * w) n (by omega)
    rw [show n - 2 * w + 2 * w = n by omega] at hlow
    have hdiag : (sumStr k n fun X => sumStr k n fun Y =>
        diagMax n fun i j => lcs (X.take i) (Y.take j)) = diagTotalK k n := rfl
    rw [hdiag] at hlow
    have hmul : k ^ (2 * n) * (R * n) = k ^ (2 * n) * (R * (n - 2 * w)) + k ^ (2 * n) * (2 * w * R) := by
      have : R * n = R * (n - 2 * w) + 2 * w * R := by
        have e1 : n = (n - 2 * w) + 2 * w := by omega
        calc R * n = R * ((n - 2 * w) + 2 * w) := by rw [← e1]
          _ = R * (n - 2 * w) + R * (2 * w) := Nat.mul_add _ _ _
          _ = R * (n - 2 * w) + 2 * w * R := by rw [Nat.mul_comm R (2 * w)]
      rw [this, Nat.mul_add]
    have hK : k ^ (2 * n) * (K + 2 * w * R) = k ^ (2 * n) * K + k ^ (2 * n) * (2 * w * R) :=
      Nat.mul_add _ _ _
    omega

/-! ### `S_k × Z_2` symmetry and two-sided `Lead1s` dead-letter invariance -/

private theorem karyCornerRowAux_perm {k : Nat} (π : Fin k → Fin k)
    (hinj : ∀ a b, π a = π b → a = b) (b : Fin k) :
    ∀ (t : List (Fin k)) (d : List (Fin 2)) (Tp Rp : Nat),
      karyCornerRowAux (π b) (t.map π) d Tp Rp = karyCornerRowAux b t d Tp Rp := by
  intro t
  induction t with
  | nil => intro d Tp Rp; cases d <;> rfl
  | cons tj t ih =>
    intro d Tp Rp
    cases d with
    | nil => rfl
    | cons dj d =>
      have hiff : π b = π tj ↔ b = tj := ⟨hinj b tj, fun h => h ▸ rfl⟩
      simp only [List.map_cons, karyCornerRowAux, hiff, ih]

theorem karyCornerRowArm_perm {k : Nat} (π : Fin k → Fin k)
    (hinj : ∀ a b, π a = π b → a = b) (b : Fin k) (t : List (Fin k)) (d : List (Fin 2)) :
    karyCornerRowArm (π b) (t.map π) d = karyCornerRowArm b t d := by
  simp only [karyCornerRowArm, karyCornerRowAux_perm π hinj]

theorem karyCornerRowCarry_perm {k : Nat} (π : Fin k → Fin k)
    (hinj : ∀ a b, π a = π b → a = b) (b : Fin k) (t : List (Fin k)) (d : List (Fin 2)) :
    karyCornerRowCarry (π b) (t.map π) d = karyCornerRowCarry b t d := by
  unfold karyCornerRowCarry karyCornerRowCarryNat
  rw [karyCornerRowAux_perm π hinj]

private theorem list_sum_map_eq_zero {β : Type} (l : List β) (g : β → Nat)
    (h : ∀ x ∈ l, g x = 0) : (l.map g).sum = 0 := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons, h z (List.mem_cons_self ..), Nat.zero_add]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem sumFin_perm {k : Nat} (π πinv : Fin k → Fin k)
    (hl : ∀ a, πinv (π a) = a) (hr : ∀ a, π (πinv a) = a) (f : Fin k → Nat) :
    sumFin k (fun b => f (πinv b)) = sumFin k f := by
  -- Prove via double sum: `∑_b f (πinv b) = ∑_b ∑_a (if πinv b = a then f a else 0)`
  have hL : ∀ b : Fin k, f (πinv b) = sumFin k (fun a => if a = πinv b then f a else 0) := by
    intro b
    have haux : ∀ (l : List (Fin k)) (x : Fin k), l.Nodup → x ∈ l →
        (l.map fun a => if a = x then f a else 0).sum = f x := by
      intro l x hnd hmem
      induction l with
      | nil => cases hmem
      | cons y ys ih =>
        have ⟨hny, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons]
        by_cases hyx : y = x
        · subst hyx
          have hz : (ys.map fun a => if a = y then f a else 0).sum = 0 :=
            list_sum_map_eq_zero ys _ fun a ha => by
              have hne : a ≠ y := fun h => hny (h ▸ ha)
              simp [hne]
          simp [hz]
        · simp only [hyx, ↓reduceIte, Nat.zero_add]
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact absurd rfl hyx
          · exact ih hnd' hmem'
    exact (haux (List.finRange k) (πinv b) (List.nodup_finRange k) (List.mem_finRange _)).symm
  have hR : ∀ a : Fin k, f a = sumFin k (fun b => if a = πinv b then f a else 0) := by
    intro a
    have hiff : ∀ b : Fin k, (a = πinv b) ↔ (b = π a) := fun b =>
      ⟨fun h => by rw [h, hr], fun h => by rw [h, hl]⟩
    have h1 : (fun b => if a = πinv b then f a else 0) = (fun b => if b = π a then f a else 0) := by
      funext b; simp only [hiff]
    rw [h1]
    have haux : ∀ (l : List (Fin k)) (x : Fin k), l.Nodup → x ∈ l →
        (l.map fun b => if b = x then f a else 0).sum = f a := by
      intro l x hnd hmem
      induction l with
      | nil => cases hmem
      | cons y ys ih =>
        have ⟨hny, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons]
        by_cases hyx : y = x
        · subst hyx
          have hz : (ys.map fun b => if b = y then f a else 0).sum = 0 :=
            list_sum_map_eq_zero ys _ fun b hb => by
              have hne : b ≠ y := fun h => hny (h ▸ hb)
              simp [hne]
          simp [hz]
        · simp only [hyx, ↓reduceIte, Nat.zero_add]
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact absurd rfl hyx
          · exact ih hnd' hmem'
    exact (haux (List.finRange k) (π a) (List.nodup_finRange k) (List.mem_finRange _)).symm
  calc sumFin k (fun b => f (πinv b))
      = sumFin k (fun b => sumFin k fun a => if a = πinv b then f a else 0) := by
          congr 1; funext b; exact hL b
    _ = sumFin k (fun a => sumFin k fun b => if a = πinv b then f a else 0) := sumFin_comm _
    _ = sumFin k f := by congr 1; funext a; exact (hR a).symm

/-- Alphabet permutation symmetry (`S_k`) preserves `KaryCornerStep`. -/
theorem karyCornerStep_perm {k S R : Nat}
    {mem : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Nat}
    (π πinv : Fin k → Fin k) (hl : ∀ a, πinv (π a) = a) (hr : ∀ a, π (πinv a) = a)
    (hm : ∀ x y dv dh, mem (x.map π) (y.map π) dv dh ↔ mem x y dv dh)
    (hu : ∀ x y dv dh, u (x.map π) (y.map π) dv dh = u x y dv dh)
    {x y : List (Fin k)} {dv dh : List (Fin 2)} (h : KaryCornerStep k S R mem u x y dv dh) :
    KaryCornerStep k S R mem u (x.map π) (y.map π) dv dh := by
  have hinj : ∀ a b, π a = π b → a = b := fun a b hab => by
    have := congrArg πinv hab; rwa [hl, hl] at this
  have hsnoc : ∀ (l : List (Fin k)) (b : Fin k),
      l.map π ++ [b] = (l ++ [πinv b]).map π := fun l b => by
    simp [hr]
  rcases h with ⟨x0, x', dv0, dv', rfl, rfl, hmem, hc⟩ | ⟨y0, y', dh0, dh', rfl, rfl, hmem, hc⟩
  · refine Or.inl ⟨π x0, x'.map π, dv0, dv', rfl, rfl, fun b => ?_, ?_⟩
    · rw [hsnoc,
        show karyCornerRowCarry b (y.map π) dh = karyCornerRowCarry (πinv b) y dh by
          simpa [hr] using karyCornerRowCarry_perm π hinj (πinv b) y dh,
        show karyCornerRowArm b (y.map π) dh = karyCornerRowArm (πinv b) y dh by
          simpa [hr] using karyCornerRowArm_perm π hinj (πinv b) y dh, hm]
      exact hmem (πinv b)
    · rw [hu]
      have hsum : (sumFin k fun b => u (x'.map π ++ [b]) (y.map π)
            (dv' ++ [karyCornerRowCarry b (y.map π) dh]) (karyCornerRowArm b (y.map π) dh)) =
          sumFin k fun b => u (x' ++ [b]) y (dv' ++ [karyCornerRowCarry b y dh]) (karyCornerRowArm b y dh) := by
        have h1 : (fun b => u (x'.map π ++ [b]) (y.map π)
              (dv' ++ [karyCornerRowCarry b (y.map π) dh]) (karyCornerRowArm b (y.map π) dh)) =
            (fun b => u (x' ++ [πinv b]) y (dv' ++ [karyCornerRowCarry (πinv b) y dh])
              (karyCornerRowArm (πinv b) y dh)) := by
          funext b
          rw [hsnoc,
            show karyCornerRowCarry b (y.map π) dh = karyCornerRowCarry (πinv b) y dh by
              simpa [hr] using karyCornerRowCarry_perm π hinj (πinv b) y dh,
            show karyCornerRowArm b (y.map π) dh = karyCornerRowArm (πinv b) y dh by
              simpa [hr] using karyCornerRowArm_perm π hinj (πinv b) y dh, hu]
        rw [h1]
        exact sumFin_perm π πinv hl hr
          (fun b => u (x' ++ [b]) y (dv' ++ [karyCornerRowCarry b y dh]) (karyCornerRowArm b y dh))
      rw [hsum]; exact hc
  · refine Or.inr ⟨π y0, y'.map π, dh0, dh', rfl, rfl, fun b => ?_, ?_⟩
    · rw [hsnoc,
        show karyCornerRowCarry b (x.map π) dv = karyCornerRowCarry (πinv b) x dv by
          simpa [hr] using karyCornerRowCarry_perm π hinj (πinv b) x dv,
        show karyCornerRowArm b (x.map π) dv = karyCornerRowArm (πinv b) x dv by
          simpa [hr] using karyCornerRowArm_perm π hinj (πinv b) x dv, hm]
      exact hmem (πinv b)
    · rw [hu]
      have hsum : (sumFin k fun b => u (x.map π) (y'.map π ++ [b])
            (karyCornerRowArm b (x.map π) dv) (dh' ++ [karyCornerRowCarry b (x.map π) dv])) =
          sumFin k fun b => u x (y' ++ [b]) (karyCornerRowArm b x dv) (dh' ++ [karyCornerRowCarry b x dv]) := by
        have h1 : (fun b => u (x.map π) (y'.map π ++ [b])
              (karyCornerRowArm b (x.map π) dv) (dh' ++ [karyCornerRowCarry b (x.map π) dv])) =
            (fun b => u x (y' ++ [πinv b]) (karyCornerRowArm (πinv b) x dv)
              (dh' ++ [karyCornerRowCarry (πinv b) x dv])) := by
          funext b
          rw [hsnoc,
            show karyCornerRowCarry b (x.map π) dv = karyCornerRowCarry (πinv b) x dv by
              simpa [hr] using karyCornerRowCarry_perm π hinj (πinv b) x dv,
            show karyCornerRowArm b (x.map π) dv = karyCornerRowArm (πinv b) x dv by
              simpa [hr] using karyCornerRowArm_perm π hinj (πinv b) x dv, hu]
        rw [h1]
        exact sumFin_perm π πinv hl hr
          (fun b => u x (y' ++ [b]) (karyCornerRowArm b x dv) (dh' ++ [karyCornerRowCarry b x dv]))
      rw [hsum]; exact hc

/-- Leg-swap symmetry (`Z_2`) preserves `KaryCornerStep`. -/
theorem karyCornerStep_swap {k S R : Nat}
    {mem : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Nat}
    (hm : ∀ x y dv dh, mem y x dh dv ↔ mem x y dv dh)
    (hu : ∀ x y dv dh, u y x dh dv = u x y dv dh)
    {x y : List (Fin k)} {dv dh : List (Fin 2)} (h : KaryCornerStep k S R mem u x y dv dh) :
    KaryCornerStep k S R mem u y x dh dv := by
  rcases h with ⟨x0, x', dv0, dv', rfl, rfl, hmem, hc⟩ | ⟨y0, y', dh0, dh', rfl, rfl, hmem, hc⟩
  · refine Or.inr ⟨x0, x', dv0, dv', rfl, rfl, fun b => (hm _ _ _ _).mpr (hmem b), ?_⟩
    rw [hu (x0 :: x') y]
    have h1 : (fun b => u y (x' ++ [b]) (karyCornerRowArm b y dh) (dv' ++ [karyCornerRowCarry b y dh])) =
        (fun b => u (x' ++ [b]) y (dv' ++ [karyCornerRowCarry b y dh]) (karyCornerRowArm b y dh)) :=
      funext fun b => hu (x' ++ [b]) y _ _
    rw [h1]; exact hc
  · refine Or.inl ⟨y0, y', dh0, dh', rfl, rfl, fun b => (hm _ _ _ _).mpr (hmem b), ?_⟩
    rw [hu x (y0 :: y')]
    have h1 : (fun b => u (y' ++ [b]) x (dh' ++ [karyCornerRowCarry b x dv]) (karyCornerRowArm b x dv)) =
        (fun b => u x (y' ++ [b]) (karyCornerRowArm b x dv) (dh' ++ [karyCornerRowCarry b x dv])) :=
      funext fun b => hu x (y' ++ [b]) _ _
    rw [h1]; exact hc

/-- Replace the leading `leadOnes d` dead letters of a `Fin k` window `t` by a fixed sentinel `z`. -/
def zeroLead1sK {k : Nat} (z : Fin k) : List (Fin k) → List (Fin 2) → List (Fin k)
  | tj :: t, dj :: d => if dj = 1 then z :: zeroLead1sK z t d else tj :: t
  | t, _ => t

private theorem karyCornerRowAux_zeroLead1sK {k : Nat} (z b : Fin k) :
    ∀ (t : List (Fin k)) (d : List (Fin 2)) (Tp : Nat),
      karyCornerRowAux b (zeroLead1sK z t d) d Tp Tp = karyCornerRowAux b t d Tp Tp := by
  intro t
  induction t with
  | nil => intro d Tp; cases d <;> rfl
  | cons tj t ih =>
    intro d Tp
    cases d with
    | nil => rfl
    | cons dj d =>
      simp only [zeroLead1sK]
      by_cases h1 : dj = 1
      · subst h1
        have hmax1 : max (max Tp (Tp + 1)) (Tp + if b = z then 1 else 0) = Tp + 1 := by
          split <;> omega
        have hmax2 : max (max Tp (Tp + 1)) (Tp + if b = tj then 1 else 0) = Tp + 1 := by
          split <;> omega
        simp only [↓reduceIte, karyCornerRowAux, Fin.val_one]
        simp only [hmax1, hmax2, ih d (Tp + 1)]
      · simp only [h1, ↓reduceIte]

private theorem karyCornerRowAux_lead1sK_preserve {k : Nat} (z b : Fin k) :
    ∀ (t : List (Fin k)) (d : List (Fin 2)) (Tp : Nat),
      zeroLead1sK z t (karyCornerRowAux b t d Tp Tp).1 =
        zeroLead1sK z (zeroLead1sK z t d) (karyCornerRowAux b t d Tp Tp).1 := by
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
        simp only [zeroLead1sK, ↓reduceIte, karyCornerRowAux, Fin.val_one]
        simp only [hmax, hlt, ↓reduceIte]
        congr 1
        exact ih d (Tp + 1)
      · simp only [zeroLead1sK, h1, ↓reduceIte]

private theorem zeroLead1sK_snoc_preserve {k : Nat} (z : Fin k) (t' : List (Fin k)) (d' : List (Fin 2))
    (b : Fin k) (c : Fin 2) :
    zeroLead1sK z (zeroLead1sK z t' d' ++ [b]) (d' ++ [c]) = zeroLead1sK z (t' ++ [b]) (d' ++ [c]) := by
  induction t' generalizing d' with
  | nil => cases d' <;> rfl
  | cons tj t' ih =>
    cases d' with
    | nil => rfl
    | cons dj d' =>
      by_cases h1 : dj = 1
      · subst h1
        simp only [zeroLead1sK, List.cons_append, ↓reduceIte]
        congr 1
        exact ih d'
      · simp only [zeroLead1sK, h1, ↓reduceIte]

/-- Two-sided `Lead1s` dead-letter invariance preserves `KaryCornerStep`. -/
theorem karyCornerStep_of_zeroLead1s {k S R : Nat} (z : Fin k)
    {mem : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Nat}
    (hm : ∀ x y dv dh, mem (zeroLead1sK z x dv) (zeroLead1sK z y dh) dv dh ↔ mem x y dv dh)
    (hu : ∀ x y dv dh, u (zeroLead1sK z x dv) (zeroLead1sK z y dh) dv dh = u x y dv dh)
    {x y : List (Fin k)} {dv dh : List (Fin 2)}
    (h : KaryCornerStep k S R mem u (zeroLead1sK z x dv) (zeroLead1sK z y dh) dv dh) :
    KaryCornerStep k S R mem u x y dv dh := by
  have hml : ∀ x y dv dh, mem x y dv dh ↔ mem (zeroLead1sK z x dv) (zeroLead1sK z y dh) dv dh :=
    fun x y dv dh => (hm x y dv dh).symm
  have harm_eq : ∀ (b : Fin k) (t : List (Fin k)) (d : List (Fin 2)),
      karyCornerRowArm b (zeroLead1sK z t d) d = karyCornerRowArm b t d :=
    fun b t d => by simp [karyCornerRowArm, karyCornerRowAux_zeroLead1sK]
  have hcarry_eq : ∀ (b : Fin k) (t : List (Fin k)) (d : List (Fin 2)),
      karyCornerRowCarry b (zeroLead1sK z t d) d = karyCornerRowCarry b t d := by
    intro b t d; unfold karyCornerRowCarry karyCornerRowCarryNat; rw [karyCornerRowAux_zeroLead1sK]
  have hpres : ∀ (b : Fin k) (t : List (Fin k)) (d : List (Fin 2)),
      zeroLead1sK z (zeroLead1sK z t d) (karyCornerRowArm b t d) =
        zeroLead1sK z t (karyCornerRowArm b t d) :=
    fun b t d => (karyCornerRowAux_lead1sK_preserve z b t d 0).symm
  rcases h with ⟨x0, x', dv0, dv', hx, hdv, hmem, hc⟩ | ⟨y0, y', dh0, dh', hy, hdh, hmem, hc⟩
  · subst hdv
    cases x with
    | nil => simp [zeroLead1sK] at hx
    | cons ax xtail =>
      have hxt : x' = if dv0 = 1 then zeroLead1sK z xtail dv' else xtail := by
        simp only [zeroLead1sK] at hx
        by_cases h1 : dv0 = 1 <;> simp only [h1, ↓reduceIte] at hx ⊢ <;> cases hx <;> rfl
      have hsub_x : ∀ (b : Fin k) (c : Fin 2),
          zeroLead1sK z (x' ++ [b]) (dv' ++ [c]) = zeroLead1sK z (xtail ++ [b]) (dv' ++ [c]) := by
        intro b c; rw [hxt]; split
        · exact zeroLead1sK_snoc_preserve z xtail dv' b c
        · rfl
      have hsub_y : ∀ b : Fin k,
          zeroLead1sK z (zeroLead1sK z y dh) (karyCornerRowArm b (zeroLead1sK z y dh) dh) =
            zeroLead1sK z y (karyCornerRowArm b y dh) := by
        intro b; rw [harm_eq, hpres]
      refine Or.inl ⟨ax, xtail, dv0, dv', rfl, rfl, fun b => ?_, ?_⟩
      · have hb := (hml _ _ _ _).mp (hmem b)
        rw [hsub_x, hsub_y, hcarry_eq, harm_eq] at hb
        exact (hm _ _ _ _).mp hb
      · rw [hu] at hc
        have hfun : (fun b => u (x' ++ [b]) (zeroLead1sK z y dh)
              (dv' ++ [karyCornerRowCarry b (zeroLead1sK z y dh) dh])
              (karyCornerRowArm b (zeroLead1sK z y dh) dh)) =
            (fun b => u (xtail ++ [b]) y (dv' ++ [karyCornerRowCarry b y dh])
              (karyCornerRowArm b y dh)) := by
          funext b; rw [← hu, hsub_x, hsub_y, hcarry_eq, harm_eq, hu]
        rw [hfun] at hc; exact hc
  · subst hdh
    cases y with
    | nil => simp [zeroLead1sK] at hy
    | cons ay ytail =>
      have hyt : y' = if dh0 = 1 then zeroLead1sK z ytail dh' else ytail := by
        simp only [zeroLead1sK] at hy
        by_cases h1 : dh0 = 1 <;> simp only [h1, ↓reduceIte] at hy ⊢ <;> cases hy <;> rfl
      have hsub_y : ∀ (b : Fin k) (c : Fin 2),
          zeroLead1sK z (y' ++ [b]) (dh' ++ [c]) = zeroLead1sK z (ytail ++ [b]) (dh' ++ [c]) := by
        intro b c; rw [hyt]; split
        · exact zeroLead1sK_snoc_preserve z ytail dh' b c
        · rfl
      have hsub_x : ∀ b : Fin k,
          zeroLead1sK z (zeroLead1sK z x dv) (karyCornerRowArm b (zeroLead1sK z x dv) dv) =
            zeroLead1sK z x (karyCornerRowArm b x dv) := by
        intro b; rw [harm_eq, hpres]
      refine Or.inr ⟨ay, ytail, dh0, dh', rfl, rfl, fun b => ?_, ?_⟩
      · have hb := (hml _ _ _ _).mp (hmem b)
        rw [hsub_x, hsub_y, hcarry_eq, harm_eq] at hb
        exact (hm _ _ _ _).mp hb
      · rw [hu] at hc
        have hfun : (fun b => u (zeroLead1sK z x dv) (y' ++ [b])
              (karyCornerRowArm b (zeroLead1sK z x dv) dv)
              (dh' ++ [karyCornerRowCarry b (zeroLead1sK z x dv) dv])) =
            (fun b => u x (ytail ++ [b]) (karyCornerRowArm b x dv)
              (dh' ++ [karyCornerRowCarry b x dv])) := by
          funext b; rw [← hu, hsub_x, hsub_y, hcarry_eq, harm_eq, hu]
        rw [hfun] at hc; exact hc

end Stats.Sequences
