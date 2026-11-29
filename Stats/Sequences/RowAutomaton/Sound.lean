import Stats.Sequences.LCS.Basic
import Stats.Sequences.Sum

/-!
# The row automaton: soundness of certificates

A state is `(x, t, d)`: the next letter `x` of `X`, the next letters `t` of `Y` (the window),
and an arm `d` of unit steps along the window. With `A`, `Bq` the consumed prefixes of `X`,
`Y` and `c` the reward collected so far, the arm is *valid* if for every `j`

    c + (number of steps among the first j) ≤ lcs A (Bq ++ first j letters of t).

Three moves keep the arm valid (`valid_row`, `valid_col`, `valid_diag`): consume `x` (one
step of the LCS recurrence along the window), consume the first window letter (collecting
its step as reward), or both.

A certificate (`RowCert`) is a potential `u` on a set `mem` of states such that every state
has a move after which the potential plus reward grows by `R` per letter consumed, on
average over the revealed letters. `RowCert.lower` turns it into a lower bound for the
total, over all pairs of binary strings, of the largest LCS of two prefixes using `n`
letters altogether (`diagMax`).
-/

namespace Stats.Sequences

/-! ### The largest value on an antidiagonal -/

/-- `max` of `f k (n - k)` over `k ≤ i`. -/
def dmaxAux (f : Nat → Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => f 0 n
  | i + 1 => max (f (i + 1) (n - (i + 1))) (dmaxAux f n i)

/-- `max` of `f i j` over `i + j = n`. -/
def diagMax (n : Nat) (f : Nat → Nat → Nat) : Nat := dmaxAux f n n

theorem le_dmaxAux (f : Nat → Nat → Nat) (n : Nat) {k i : Nat} (h : k ≤ i) :
    f k (n - k) ≤ dmaxAux f n i := by
  induction i with
  | zero => obtain rfl : k = 0 := by omega
            exact Nat.le_refl _
  | succ i ih =>
    by_cases hk : k = i + 1
    · subst hk; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_right _ _)

theorem dmaxAux_le {f : Nat → Nat → Nat} {n i B : Nat} (h : ∀ k, k ≤ i → f k (n - k) ≤ B) :
    dmaxAux f n i ≤ B := by
  induction i with
  | zero => exact h 0 (Nat.le_refl _)
  | succ i ih =>
    exact Nat.max_le.mpr ⟨h (i + 1) (Nat.le_refl _), ih fun k hk => h k (by omega)⟩

theorem le_diagMax {f : Nat → Nat → Nat} {n i j : Nat} (h : i + j = n) : f i j ≤ diagMax n f := by
  obtain rfl : j = n - i := by omega
  exact le_dmaxAux f n (by omega)

theorem diagMax_le {f : Nat → Nat → Nat} {n B : Nat} (h : ∀ i j, i + j = n → f i j ≤ B) :
    diagMax n f ≤ B :=
  dmaxAux_le fun k hk => h k (n - k) (by omega)

/-- Largest LCS of a prefix of `A ++ X` containing `A` with a prefix of `Bq ++ Y` containing
`Bq`, using `n` letters of `X` and `Y` altogether. -/
def bestLcs (n : Nat) (A Bq X Y : List (Fin 2)) : Nat :=
  diagMax n fun i j => lcs (A ++ X.take i) (Bq ++ Y.take j)

theorem lcs_le_bestLcs (n : Nat) (A Bq X Y : List (Fin 2)) : lcs A Bq ≤ bestLcs n A Bq X Y := by
  refine Nat.le_trans ?_ (le_diagMax (f := fun i j => lcs (A ++ X.take i) (Bq ++ Y.take j))
    (Nat.zero_add n))
  simpa using lcs_mono_right A (List.sublist_append_left Bq (Y.take n))

theorem bestLcs_row (n : Nat) (A Bq X Y : List (Fin 2)) (x : Fin 2) :
    bestLcs (n + 1) (A ++ [x]) Bq X Y ≤ bestLcs (n + 2) A Bq (x :: X) Y := by
  refine diagMax_le fun i j hij => ?_
  have := le_diagMax (f := fun i j => lcs (A ++ (x :: X).take i) (Bq ++ Y.take j))
    (show (i + 1) + j = n + 2 by omega)
  simpa [bestLcs] using this

theorem bestLcs_col (n : Nat) (A Bq X Y : List (Fin 2)) (a : Fin 2) :
    bestLcs (n + 1) A (Bq ++ [a]) X Y ≤ bestLcs (n + 2) A Bq X (a :: Y) := by
  refine diagMax_le fun i j hij => ?_
  have := le_diagMax (f := fun i j => lcs (A ++ X.take i) (Bq ++ (a :: Y).take j))
    (show i + (j + 1) = n + 2 by omega)
  simpa [bestLcs] using this

theorem bestLcs_diag (n : Nat) (A Bq X Y : List (Fin 2)) (x a : Fin 2) :
    bestLcs n (A ++ [x]) (Bq ++ [a]) X Y ≤ bestLcs (n + 2) A Bq (x :: X) (a :: Y) := by
  refine diagMax_le fun i j hij => ?_
  have := le_diagMax (f := fun i j => lcs (A ++ (x :: X).take i) (Bq ++ (a :: Y).take j))
    (show (i + 1) + (j + 1) = n + 2 by omega)
  simpa [bestLcs] using this

/-! ### Arms and moves -/

/-- Number of steps in an arm. -/
def cnt : List (Fin 2) → Nat
  | [] => 0
  | a :: l => a.val + cnt l

@[simp] theorem cnt_nil : cnt [] = 0 := rfl
@[simp] theorem cnt_cons (a : Fin 2) (l : List (Fin 2)) : cnt (a :: l) = a.val + cnt l := rfl

theorem cnt_append (l m : List (Fin 2)) : cnt (l ++ m) = cnt l + cnt m := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_assoc]

theorem cnt_take_append_zero (e : List (Fin 2)) (j : Nat) :
    cnt ((e ++ [0]).take j) = cnt (e.take j) := by
  rw [List.take_append, cnt_append]
  cases j - e.length <;> simp

theorem cnt_replicate_zero (b : Nat) : cnt (List.replicate b (0 : Fin 2)) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => simp [List.replicate_succ, ih]

theorem cnt_take_replicate_zero (b j : Nat) : cnt ((List.replicate b (0 : Fin 2)).take j) = 0 := by
  rw [List.take_replicate, cnt_replicate_zero]

/-- The arm `d` along the window `t` is valid after consuming `A` and `Bq` with reward `c`. -/
def Valid (c : Nat) (A Bq t d : List (Fin 2)) : Prop :=
  ∀ j, c + cnt (d.take j) ≤ lcs A (Bq ++ t.take j)

/-- One step of the LCS recurrence along the window. `Tp`, `Rp` are the old and new row
values at the previous position, `k` the steps emitted so far, `off` a reward subtracted
from the new row, `cap` the largest height kept. -/
def rowAux (x : Fin 2) (cap off : Nat) : List (Fin 2) → List (Fin 2) → Nat → Nat → Nat → List (Fin 2)
  | tj :: t, dj :: d, Tp, Rp, k =>
    let Rc := max (max Rp (Tp + dj.val)) (Tp + if x = tj then 1 else 0)
    let bit : Fin 2 := if k < min (Rc - off) cap then 1 else 0
    bit :: rowAux x cap off t d (Tp + dj.val) Rc (k + bit.val)
  | _, _, _, _, _ => []

/-- The arm after consuming `x`. -/
def row (cap : Nat) (x : Fin 2) (t d : List (Fin 2)) : List (Fin 2) := rowAux x cap 0 t d 0 0 0

/-- Reward of the diagonal move. -/
def diagRew (x t1 d1 : Fin 2) : Nat := max d1.val (if x = t1 then 1 else 0)

/-- The arm after consuming `x` and the first window letter `t1`. -/
def diagArm (cap : Nat) (x t1 : Fin 2) (t' : List (Fin 2)) (d1 : Fin 2) (d' : List (Fin 2)) :
    List (Fin 2) :=
  rowAux x cap (diagRew x t1 d1) t' d' d1.val (diagRew x t1 d1) 0 ++ [0]

private theorem add_max3_le {c a b d L : Nat} (ha : c + a ≤ L) (hb : c + b ≤ L) (hd : c + d ≤ L) :
    c + max (max a b) d ≤ L := by
  simp only [Nat.max_def]; split <;> split <;> omega

private theorem emit_le {off k Rp Rc cap : Nat} (hk : off + k ≤ Rp) (hle : Rp ≤ Rc) :
    off + (k + (if k < min (Rc - off) cap then (1 : Fin 2) else 0).val) ≤ Rc := by
  by_cases hh : k < min (Rc - off) cap
  · have := (Nat.lt_min.mp hh).1
    simp only [hh, ↓reduceIte, Fin.val_one]; omega
  · simp only [hh, ↓reduceIte, Fin.val_zero]; omega

private theorem lcs_snoc_snoc (A Q : List (Fin 2)) (x : Fin 2) :
    lcs A Q + 1 ≤ lcs (A ++ [x]) (Q ++ [x]) := by
  have := lcs_append_append_ge A [x] Q [x]
  simpa [lcs_cons_cons] using this

theorem rowAux_valid (x : Fin 2) (cap off c : Nat) (A : List (Fin 2)) :
    ∀ (t d : List (Fin 2)) (Tp Rp k : Nat) (Q : List (Fin 2)),
      c + Tp ≤ lcs A Q → c + Rp ≤ lcs (A ++ [x]) Q → off + k ≤ Rp →
      (∀ j, c + Tp + cnt (d.take j) ≤ lcs A (Q ++ t.take j)) →
      ∀ j, c + off + k + cnt ((rowAux x cap off t d Tp Rp k).take j) ≤
        lcs (A ++ [x]) (Q ++ t.take j) := by
  intro t
  induction t with
  | nil =>
    intro d Tp Rp k Q _ hR hk _ j
    cases d <;> simp [rowAux] <;> omega
  | cons tj t ih =>
    intro d Tp Rp k Q hT hR hk hv j
    have hmono : lcs (A ++ [x]) Q ≤ lcs (A ++ [x]) (Q ++ (tj :: t).take j) :=
      lcs_mono_right _ (List.sublist_append_left Q _)
    cases d with
    | nil => simp [rowAux]; omega
    | cons dj d =>
      cases j with
      | zero => simp [rowAux]; omega
      | succ j =>
        have hT' : c + (Tp + dj.val) ≤ lcs A (Q ++ [tj]) := by
          have := hv 1
          simpa [Nat.add_assoc] using this
        have hR1 : c + Rp ≤ lcs (A ++ [x]) (Q ++ [tj]) :=
          Nat.le_trans hR (lcs_mono_right _ (List.sublist_append_left Q _))
        have hR2 : c + (Tp + dj.val) ≤ lcs (A ++ [x]) (Q ++ [tj]) :=
          Nat.le_trans hT' (lcs_mono_left (List.sublist_append_left A _) _)
        have hR3 : c + (Tp + if x = tj then 1 else 0) ≤ lcs (A ++ [x]) (Q ++ [tj]) := by
          by_cases hx : x = tj
          · subst hx
            have := lcs_snoc_snoc A Q x
            simp only [↓reduceIte]; omega
          · simp only [hx, ↓reduceIte]
            have : lcs A Q ≤ lcs (A ++ [x]) (Q ++ [tj]) :=
              Nat.le_trans (lcs_mono_left (List.sublist_append_left A _) _)
                (lcs_mono_right _ (List.sublist_append_left Q _))
            omega
        have key := ih d (Tp + dj.val)
          (max (max Rp (Tp + dj.val)) (Tp + if x = tj then 1 else 0))
          (k + (if k < min (max (max Rp (Tp + dj.val)) (Tp + if x = tj then 1 else 0) - off) cap
            then (1 : Fin 2) else 0).val) (Q ++ [tj]) hT'
          (add_max3_le hR1 hR2 hR3)
          (emit_le hk (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
          (fun j => by
            have := hv (j + 1)
            simpa [Nat.add_assoc] using this) j
        simp only [rowAux, List.take_succ_cons, cnt_cons]
        simp only [List.append_assoc, List.singleton_append] at key
        omega

theorem valid_row {c : Nat} {A Bq t d : List (Fin 2)} (cap : Nat) (x : Fin 2)
    (h : Valid c A Bq t d) : Valid c (A ++ [x]) Bq t (row cap x t d) := by
  have h0 : c ≤ lcs A Bq := by simpa using h 0
  intro j
  have := rowAux_valid x cap 0 c A t d 0 0 0 Bq h0
    (Nat.le_trans h0 (lcs_mono_left (List.sublist_append_left A _) _)) (Nat.le_refl _)
    (fun j => by simpa using h j) j
  simpa [row] using this

/-- Shift the window by one letter: the arm gets a flat step at the end. -/
private theorem valid_extend {c : Nat} {A Q t' e : List (Fin 2)} (y : Fin 2)
    (h : ∀ j, c + cnt (e.take j) ≤ lcs A (Q ++ t'.take j)) :
    Valid c A Q (t' ++ [y]) (e ++ [0]) := by
  intro j
  rw [cnt_take_append_zero]
  refine Nat.le_trans (h j) (lcs_mono_right _ (List.Sublist.append (List.Sublist.refl Q) ?_))
  rw [List.take_append]
  exact List.sublist_append_left _ _

theorem valid_col {c : Nat} {A Bq t' d' : List (Fin 2)} {t1 d1 : Fin 2} (y : Fin 2)
    (h : Valid c A Bq (t1 :: t') (d1 :: d')) :
    Valid (c + d1.val) A (Bq ++ [t1]) (t' ++ [y]) (d' ++ [0]) := by
  refine valid_extend y fun j => ?_
  have := h (j + 1)
  simpa [Nat.add_assoc] using this

theorem valid_diag {c : Nat} {A Bq t' d' : List (Fin 2)} {t1 d1 : Fin 2} (cap : Nat)
    (x y : Fin 2) (h : Valid c A Bq (t1 :: t') (d1 :: d')) :
    Valid (c + diagRew x t1 d1) (A ++ [x]) (Bq ++ [t1]) (t' ++ [y]) (diagArm cap x t1 t' d1 d') := by
  have h0 : c ≤ lcs A Bq := by simpa using h 0
  have h1 : c + d1.val ≤ lcs A (Bq ++ [t1]) := by simpa using h 1
  have hR : c + diagRew x t1 d1 ≤ lcs (A ++ [x]) (Bq ++ [t1]) := by
    have a1 : lcs A (Bq ++ [t1]) ≤ lcs (A ++ [x]) (Bq ++ [t1]) :=
      lcs_mono_left (List.sublist_append_left A _) _
    unfold diagRew
    by_cases hx : x = t1
    · subst hx
      have := lcs_snoc_snoc A Bq x
      simp only [↓reduceIte, Nat.max_def]; split <;> omega
    · simp only [hx, ↓reduceIte, Nat.max_def]; split <;> omega
  refine valid_extend y fun j => ?_
  have := rowAux_valid x cap (diagRew x t1 d1) c A t' d' d1.val (diagRew x t1 d1) 0
    (Bq ++ [t1]) h1 hR (Nat.le_refl _)
    (fun j => by
      have := h (j + 1)
      simpa [Nat.add_assoc] using this) j
  simpa [Nat.add_assoc] using this

theorem valid_start (b : Nat) (t : List (Fin 2)) : Valid 0 [] [] t (List.replicate b 0) := by
  intro j
  rw [cnt_take_replicate_zero]
  exact Nat.zero_le _

/-! ### Certificates -/

/-- State `(x, t, d)` has a move that pays for itself. -/
def Step (cap S R : Nat) (mem : Fin 2 → List (Fin 2) → List (Fin 2) → Prop)
    (u : Fin 2 → List (Fin 2) → List (Fin 2) → Nat) (x : Fin 2) (t d : List (Fin 2)) : Prop :=
  ((∀ x', mem x' t (row cap x t d)) ∧
      2 * (u x t d + R) ≤ u 0 t (row cap x t d) + u 1 t (row cap x t d)) ∨
  (∃ t1 t' d1 d', t = t1 :: t' ∧ d = d1 :: d' ∧ (∀ y, mem x (t' ++ [y]) (d' ++ [0])) ∧
      2 * (u x t d + R) ≤ 2 * S * d1.val + (u x (t' ++ [0]) (d' ++ [0]) + u x (t' ++ [1]) (d' ++ [0]))) ∨
  (∃ t1 t' d1 d', t = t1 :: t' ∧ d = d1 :: d' ∧
      (∀ x' y, mem x' (t' ++ [y]) (diagArm cap x t1 t' d1 d')) ∧
      4 * (u x t d + 2 * R) ≤ 4 * S * diagRew x t1 d1 +
        ((u 0 (t' ++ [0]) (diagArm cap x t1 t' d1 d') + u 0 (t' ++ [1]) (diagArm cap x t1 t' d1 d')) +
         (u 1 (t' ++ [0]) (diagArm cap x t1 t' d1 d') + u 1 (t' ++ [1]) (diagArm cap x t1 t' d1 d'))))

/-- A certificate: a potential `u` on the states in `mem`. -/
structure RowCert (cap S R K : Nat) (mem : Fin 2 → List (Fin 2) → List (Fin 2) → Prop)
    (u : Fin 2 → List (Fin 2) → List (Fin 2) → Nat) : Prop where
  bound : ∀ x t d, mem x t d → u x t d + R ≤ K
  step : ∀ x t d, mem x t d → Step cap S R mem u x t d

/-- Total of `bestLcs` over `p` further letters of `X` and `q` further letters of `Y`. -/
def bestTot (n p q : Nat) (A Bq : List (Fin 2)) (x : Fin 2) (t : List (Fin 2)) : Nat :=
  sumStr 2 p fun X' => sumStr 2 q fun Y' => bestLcs n A Bq (x :: X') (t ++ Y')

theorem le_bestTot (n p q : Nat) {A Bq : List (Fin 2)} (x : Fin 2) (t : List (Fin 2)) {c : Nat}
    (h : c ≤ lcs A Bq) : 2 ^ (p + q) * c ≤ bestTot n p q A Bq x t := by
  have : sumStr 2 p (fun _ => sumStr 2 q fun _ => c) ≤ bestTot n p q A Bq x t :=
    sumStr_le p fun X' => sumStr_le q fun Y' => Nat.le_trans h (lcs_le_bestLcs _ _ _ _ _)
  simpa [sumStr_const, Nat.pow_add, Nat.mul_assoc] using this

theorem bestTot_row (n p q : Nat) (A Bq : List (Fin 2)) (x : Fin 2) (t : List (Fin 2)) :
    bestTot (n + 1) p q (A ++ [x]) Bq 0 t + bestTot (n + 1) p q (A ++ [x]) Bq 1 t ≤
      bestTot (n + 2) (p + 1) q A Bq x t := by
  simp only [bestTot, sumStr, sumFin_two]
  exact Nat.add_le_add
    (sumStr_le p fun X' => sumStr_le q fun Y' => bestLcs_row _ _ _ _ _ _)
    (sumStr_le p fun X' => sumStr_le q fun Y' => bestLcs_row _ _ _ _ _ _)

theorem bestTot_col (n p q : Nat) (A Bq : List (Fin 2)) (x t1 : Fin 2) (t' : List (Fin 2)) :
    bestTot (n + 1) p q A (Bq ++ [t1]) x (t' ++ [0]) + bestTot (n + 1) p q A (Bq ++ [t1]) x (t' ++ [1]) ≤
      bestTot (n + 2) p (q + 1) A Bq x (t1 :: t') := by
  simp only [bestTot, sumStr, sumFin_two, sumStr_add]
  exact Nat.add_le_add
    (sumStr_le p fun X' => sumStr_le q fun Y' => by
      simpa using bestLcs_col n A Bq (x :: X') (t' ++ 0 :: Y') t1)
    (sumStr_le p fun X' => sumStr_le q fun Y' => by
      simpa using bestLcs_col n A Bq (x :: X') (t' ++ 1 :: Y') t1)

theorem bestTot_diag (n p q : Nat) (A Bq : List (Fin 2)) (x t1 : Fin 2) (t' : List (Fin 2)) :
    (bestTot n p q (A ++ [x]) (Bq ++ [t1]) 0 (t' ++ [0]) + bestTot n p q (A ++ [x]) (Bq ++ [t1]) 0 (t' ++ [1])) +
      (bestTot n p q (A ++ [x]) (Bq ++ [t1]) 1 (t' ++ [0]) + bestTot n p q (A ++ [x]) (Bq ++ [t1]) 1 (t' ++ [1])) ≤
      bestTot (n + 2) (p + 1) (q + 1) A Bq x (t1 :: t') := by
  simp only [bestTot, sumStr, sumFin_two, sumStr_add]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (Nat.add_le_add ?_ ?_) <;>
    exact sumStr_le p fun X' => sumStr_le q fun Y' => by
      simpa using bestLcs_diag n A Bq _ (t' ++ _ :: Y') x t1

private theorem arith_base {W S c R n u K B : Nat} (hn : R * n + u ≤ K) (hB : W * c ≤ B) :
    W * (S * c + R * n + u) ≤ S * B + W * K := by
  have h1 := Nat.mul_le_mul_left S hB
  have h2 := Nat.mul_le_mul_left W hn
  grind

private theorem arith_two {W S c rew R n u u0 u1 K s0 s1 B : Nat}
    (hc : 2 * (u + R) ≤ 2 * S * rew + (u0 + u1))
    (h0 : W * (S * (c + rew) + R * (n + 1) + u0) ≤ S * s0 + W * K)
    (h1 : W * (S * (c + rew) + R * (n + 1) + u1) ≤ S * s1 + W * K)
    (hB : s0 + s1 ≤ B) :
    2 * W * (S * c + R * (n + 2) + u) ≤ S * B + 2 * W * K := by
  have h2 := Nat.mul_le_mul_left W hc
  have h3 := Nat.mul_le_mul_left S hB
  grind

private theorem arith_four {W S c rew R n u u0 u1 u2 u3 K s0 s1 s2 s3 B : Nat}
    (hc : 4 * (u + 2 * R) ≤ 4 * S * rew + ((u0 + u1) + (u2 + u3)))
    (h0 : W * (S * (c + rew) + R * n + u0) ≤ S * s0 + W * K)
    (h1 : W * (S * (c + rew) + R * n + u1) ≤ S * s1 + W * K)
    (h2 : W * (S * (c + rew) + R * n + u2) ≤ S * s2 + W * K)
    (h3 : W * (S * (c + rew) + R * n + u3) ≤ S * s3 + W * K)
    (hB : (s0 + s1) + (s2 + s3) ≤ B) :
    4 * W * (S * c + R * (n + 2) + u) ≤ S * B + 4 * W * K := by
  have h4 := Nat.mul_le_mul_left W hc
  have h5 := Nat.mul_le_mul_left S hB
  grind

/-- The statement proved by induction on the number `n` of letters still to consume. -/
private def Main (S R K : Nat) (mem : Fin 2 → List (Fin 2) → List (Fin 2) → Prop)
    (u : Fin 2 → List (Fin 2) → List (Fin 2) → Nat) (n : Nat) : Prop :=
  ∀ p q, n ≤ p → n ≤ q → ∀ (A Bq : List (Fin 2)) (c : Nat) (x : Fin 2) (t d : List (Fin 2)),
    mem x t d → Valid c A Bq t d →
    2 ^ (p + q) * (S * c + R * n + u x t d) ≤ S * bestTot n p q A Bq x t + 2 ^ (p + q) * K

variable {cap S R K : Nat} {mem : Fin 2 → List (Fin 2) → List (Fin 2) → Prop}
  {u : Fin 2 → List (Fin 2) → List (Fin 2) → Nat}

private theorem main_base (h : RowCert cap S R K mem u) (n : Nat) (hn : n ≤ 1) :
    Main S R K mem u n := by
  intro p q _ _ A Bq c x t d hm hv
  have hb := h.bound x t d hm
  have h0 : c ≤ lcs A Bq := by simpa using hv 0
  refine arith_base ?_ (le_bestTot n p q x t h0)
  have : R * n ≤ R := by simpa using Nat.mul_le_mul_left R hn
  omega

private theorem main_step (h : RowCert cap S R K mem u) (n : Nat)
    (ih0 : Main S R K mem u n) (ih1 : Main S R K mem u (n + 1)) : Main S R K mem u (n + 2) := by
  intro p q hp hq A Bq c x t d hm hv
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rcases h.step x t d hm with ⟨hmem, hc⟩ | ⟨t1, t', d1, d', rfl, rfl, hmem, hc⟩ |
      ⟨t1, t', d1, d', rfl, rfl, hmem, hc⟩
  · have e0 := ih1 p (q + 1) (by omega) (by omega) (A ++ [x]) Bq c 0 t _ (hmem 0) (valid_row cap x hv)
    have e1 := ih1 p (q + 1) (by omega) (by omega) (A ++ [x]) Bq c 1 t _ (hmem 1) (valid_row cap x hv)
    have := arith_two (rew := 0) (by simpa using hc) (by simpa using e0) (by simpa using e1)
      (bestTot_row n p (q + 1) A Bq x t)
    rw [show p + 1 + (q + 1) = (p + (q + 1)) + 1 by omega, Nat.pow_succ]
    grind
  · have e0 := ih1 (p + 1) q (by omega) (by omega) A (Bq ++ [t1]) (c + d1.val) x _ _ (hmem 0)
      (valid_col 0 hv)
    have e1 := ih1 (p + 1) q (by omega) (by omega) A (Bq ++ [t1]) (c + d1.val) x _ _ (hmem 1)
      (valid_col 1 hv)
    have := arith_two hc e0 e1 (bestTot_col n (p + 1) q A Bq x t1 t')
    rw [show p + 1 + (q + 1) = (p + 1 + q) + 1 by omega, Nat.pow_succ]
    grind
  · have e (x' y : Fin 2) := ih0 p q (by omega) (by omega) (A ++ [x]) (Bq ++ [t1])
      (c + diagRew x t1 d1) x' _ _ (hmem x' y) (valid_diag cap x y hv)
    have := arith_four hc (e 0 0) (e 0 1) (e 1 0) (e 1 1) (bestTot_diag n p q A Bq x t1 t')
    rw [show p + 1 + (q + 1) = (p + q) + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
    grind

private theorem main (h : RowCert cap S R K mem u) : ∀ n, Main S R K mem u n ∧ Main S R K mem u (n + 1)
  | 0 => ⟨main_base h 0 (by omega), main_base h 1 (by omega)⟩
  | n + 1 => ⟨(main h n).2, main_step h n (main h n).1 (main h n).2⟩

private theorem sumStr_split (p b q : Nat) (G : List (Fin 2) → List (Fin 2) → Nat) :
    sumStr 2 (p + 1) (fun X => sumStr 2 (b + q) fun Y => G X Y) =
      sumFin 2 fun x => sumStr 2 b fun t => sumStr 2 p fun X' => sumStr 2 q fun Y' =>
        G (x :: X') (t ++ Y') := by
  simp only [sumStr, sumStr_append]
  congr 1; funext x
  exact sumStr_comm p b _

/-- **Lower bound from a certificate.** If every state with a window of length `b` and a flat
arm is in the certificate, then for `m ≥ n + b` the total over all pairs of binary strings of
length `m` of the largest LCS of two prefixes with `n` letters altogether is at least
`4 ^ m * (R * n - K) / S`. -/
theorem RowCert.lower (h : RowCert cap S R K mem u) (b : Nat)
    (hstart : ∀ x t, t.length = b → mem x t (List.replicate b 0)) (n m : Nat) (hm : n + b ≤ m)
    (hb : 0 < b) :
    2 ^ (2 * m) * (R * n) ≤
      S * (sumStr 2 m fun X => sumStr 2 m fun Y =>
        diagMax n fun i j => lcs (X.take i) (Y.take j)) + 2 ^ (2 * m) * K := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, p + 1 = b + q := ⟨p + 1 - b, by omega⟩
  have key : ∀ x t, t.length = b →
      2 ^ (p + q) * (R * n) ≤ S * bestTot n p q [] [] x t + 2 ^ (p + q) * K := by
    intro x t ht
    have := (main h n).1 p q (by omega) (by omega) [] [] 0 x t _ (hstart x t ht) (valid_start b t)
    have hle : 2 ^ (p + q) * (R * n) ≤ 2 ^ (p + q) * (S * 0 + R * n + u x t (List.replicate b 0)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  -- Sum `key` over `x` and `t`.
  have tot : sumStr 2 (p + 1) (fun X => sumStr 2 (p + 1) fun Y =>
        diagMax n fun i j => lcs (X.take i) (Y.take j)) =
      sumFin 2 fun x => sumStr 2 b fun t => bestTot n p q [] [] x t := by
    have := sumStr_split p b q fun X Y => diagMax n fun i j => lcs (X.take i) (Y.take j)
    rw [← hq] at this
    simpa [bestTot, bestLcs] using this
  have sum1 : ∀ x, 2 ^ b * (2 ^ (p + q) * (R * n)) ≤
      S * (sumStr 2 b fun t => bestTot n p q [] [] x t) + 2 ^ b * (2 ^ (p + q) * K) := by
    intro x
    have := sumStr_le_of_length (k := 2) b (f := fun _ => 2 ^ (p + q) * (R * n))
      (g := fun t => S * bestTot n p q [] [] x t + 2 ^ (p + q) * K) (fun t ht => key x t ht)
    simpa [sumStr_const, sumStr_add, sumStr_mul_left] using this
  have s0 := sum1 0
  have s1 := sum1 1
  rw [tot, sumFin_two, show 2 * (p + 1) = (b + (p + q)) + 1 by omega, Nat.pow_succ, Nat.pow_add]
  grind

end Stats.Sequences
