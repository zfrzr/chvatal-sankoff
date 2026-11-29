import Stats.Sequences.RowAutomaton.Sound
import Stats.Sequences.Expected

/-!
# General `k`-ary rational fourth-moment bridge to expected LCS length

Generalizes `RowAutomaton/DiagLimit.lean` from binary strings (`k = 2`) to arbitrary finite
alphabets `Fin k` (`0 < k`), completely inside Lean 4 core (no Mathlib, no real numbers):

1. `two_mul_rectTotalK_le`: `2 * k^(i + j) * rectTotalK k i j ≤ total k (i + j)`.
2. `sum_pow4_bound_k`: a Doob-martingale fourth-moment bound for any `L`-Lipschitz function on
   `List (Fin k)` of length `n`, using the elementary identity
   `(y + d)^4 + 2 * d^2 * (y - d)^2 = y^4 + 4 * y^3 * d + 8 * y^2 * d^2 + 3 * d^4`.
3. `diagTotalK_fourth_bound`: `(2 * diagTotalK k n - total k n)^4 ≤ 64 * n^3 * k^(8 * n)`.
4. `asymptotic_total_lower_of_diag_bound_k`: any diagonal-maximum bound
   `k^(2 * n) * (R * n) ≤ 2 * S * diagTotalK k n + k^(2 * n) * C` implies that for every
   rational `p / q < R / S` (`0 < q`), eventually `p * k^(2 * m) * m ≤ q * total k m`,
   i.e., `E[L_{m,k}] / m ≥ p / q`.
-/

namespace Stats.Sequences

/-! ### Algebraic helpers -/

private theorem k_sumStr_congr_len {k n : Nat} {f g : List (Fin k) → Nat}
    (h : ∀ s, s.length = n → f s = g s) : sumStr k n f = sumStr k n g :=
  Nat.le_antisymm
    (sumStr_le_of_length n fun s hs => Nat.le_of_eq (h s hs))
    (sumStr_le_of_length n fun s hs => Nat.le_of_eq (h s hs).symm)

private theorem k_pow2_eq_int (x : Int) : x ^ 2 = x * x := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem k_pow4_eq_int (x : Int) : x ^ 4 = (x * x) * (x * x) := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  ac_rfl

private theorem k_sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h' : 0 ≤ -x := by omega
    have : x * x = (-x) * (-x) := by grind
    rw [this]; exact Int.mul_nonneg h' h'

private theorem k_pow_two_nonneg_int (x : Int) : 0 ≤ x ^ 2 := by
  rw [k_pow2_eq_int]; exact k_sq_nonneg_int x

private theorem k_pow_four_nonneg_int (x : Int) : 0 ≤ x ^ 4 := by
  rw [k_pow4_eq_int]; exact k_sq_nonneg_int _

private theorem k_sq_le_of_abs_le {x L : Int} (h1 : x ≤ L) (h2 : -x ≤ L) : x ^ 2 ≤ L ^ 2 := by
  have hmul : 0 ≤ (L - x) * (L + x) := Int.mul_nonneg (by omega) (by omega)
  have heq : (L - x) * (L + x) = L ^ 2 - x ^ 2 := by
    rw [k_pow2_eq_int, k_pow2_eq_int]; grind
  omega

private theorem k_sq_le_sq_of_nonneg {a b : Int} (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have hmul : 0 ≤ (b - a) * (b + a) := Int.mul_nonneg (by omega) (by omega)
  have heq : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by
    rw [k_pow2_eq_int, k_pow2_eq_int]; grind
  omega

private theorem k_pow4_add_le (y d : Int) :
    (y + d) ^ 4 ≤ y ^ 4 + 4 * y ^ 3 * d + 8 * y ^ 2 * d ^ 2 + 3 * d ^ 4 := by
  have hnn : 0 ≤ 2 * (d * d) * ((y - d) * (y - d)) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (k_sq_nonneg_int d)) (k_sq_nonneg_int (y - d))
  have h3 : y ^ 3 = y * y * y := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [k_pow4_eq_int, k_pow4_eq_int, k_pow4_eq_int, k_pow2_eq_int, k_pow2_eq_int, h3]
  grind

/-! ### Rectangular `k`-ary LCS totals and symmetry -/

/-- Sum of `lcs A B` over `A ∈ (Fin k)^i` and `B ∈ (Fin k)^j`. -/
def rectTotalK (k i j : Nat) : Nat :=
  sumStr k i fun A => sumStr k j fun B => lcs A B

theorem rectTotalK_comm (k i j : Nat) : rectTotalK k i j = rectTotalK k j i := by
  unfold rectTotalK
  rw [sumStr_comm]
  refine congrArg (sumStr k j) ?_
  funext B
  refine congrArg (sumStr k i) ?_
  funext A
  exact lcs_comm A B

/-- `2 * E[L_{i,j}] ≤ E[L_{i+j}]` over `Fin k`, cleared of denominators. -/
theorem two_mul_rectTotalK_le (k i j : Nat) :
    2 * k ^ (i + j) * rectTotalK k i j ≤ total k (i + j) := by
  have key : sumStr k i (fun A => sumStr k j fun A' =>
      sumStr k j fun B => sumStr k i fun B' => lcs A B + lcs A' B') ≤ total k (i + j) := by
    unfold total
    rw [sumStr_append i j]
    apply sumStr_le; intro A
    apply sumStr_le; intro A'
    rw [show i + j = j + i by omega, sumStr_append j i]
    apply sumStr_le; intro B
    apply sumStr_le; intro B'
    exact lcs_append_append_ge A A' B B'
  have e1 : (sumStr k i fun A => sumStr k j fun _ => sumStr k j fun B => sumStr k i fun _ => lcs A B) =
      k ^ (i + j) * rectTotalK k i j := by
    unfold rectTotalK
    have hB : ∀ A : List (Fin k), (sumStr k j fun B => sumStr k i fun _ => lcs A B) =
        k ^ i * sumStr k j fun B => lcs A B := by
      intro A
      have h1 : (fun B => sumStr k i fun _ => lcs A B) = (fun B => k ^ i * lcs A B) := by
        funext B; exact sumStr_const k i (lcs A B)
      rw [h1, sumStr_mul_left]
    have hA' : ∀ A : List (Fin k), (sumStr k j fun _ => sumStr k j fun B => sumStr k i fun _ => lcs A B) =
        k ^ j * (k ^ i * sumStr k j fun B => lcs A B) := by
      intro A; rw [sumStr_const k j, hB A]
    have htop : (fun A => sumStr k j fun _ => sumStr k j fun B => sumStr k i fun _ => lcs A B) =
        (fun A => (k ^ j * k ^ i) * sumStr k j fun B => lcs A B) := by
      funext A; rw [hA' A, Nat.mul_assoc]
    rw [htop, sumStr_mul_left, Nat.pow_add, Nat.mul_comm (k ^ i) (k ^ j)]
  have e2 : (sumStr k i fun _ => sumStr k j fun A' => sumStr k j fun _ => sumStr k i fun B' => lcs A' B') =
      k ^ (i + j) * rectTotalK k j i := by
    unfold rectTotalK
    have hA' : ∀ A' : List (Fin k), (sumStr k j fun _ => sumStr k i fun B' => lcs A' B') =
        k ^ j * sumStr k i fun B' => lcs A' B' := fun A' => sumStr_const k j _
    have h1 : (sumStr k j fun A' => sumStr k j fun _ => sumStr k i fun B' => lcs A' B') =
        k ^ j * sumStr k j fun A' => sumStr k i fun B' => lcs A' B' := by
      have : (fun A' => sumStr k j fun _ => sumStr k i fun B' => lcs A' B') =
          (fun A' => k ^ j * sumStr k i fun B' => lcs A' B') := funext hA'
      rw [this, sumStr_mul_left]
    rw [sumStr_const k i, h1, ← Nat.mul_assoc, ← Nat.pow_add]
  have lhs_eq : sumStr k i (fun A => sumStr k j fun A' =>
      sumStr k j fun B => sumStr k i fun B' => lcs A B + lcs A' B') =
      k ^ (i + j) * rectTotalK k i j + k ^ (i + j) * rectTotalK k j i := by
    have hs1 : ∀ A A', (sumStr k j fun B => sumStr k i fun B' => lcs A B + lcs A' B') =
        (sumStr k j fun B => sumStr k i fun _ => lcs A B) +
        (sumStr k j fun _ => sumStr k i fun B' => lcs A' B') := by
      intro A A'
      have : (fun B => sumStr k i fun B' => lcs A B + lcs A' B') =
          (fun B => (sumStr k i fun _ => lcs A B) + (sumStr k i fun B' => lcs A' B')) := by
        funext B; exact sumStr_add i _ _
      rw [this, sumStr_add]
    have hs2 : ∀ A, (sumStr k j fun A' => sumStr k j fun B => sumStr k i fun B' => lcs A B + lcs A' B') =
        (sumStr k j fun _ => sumStr k j fun B => sumStr k i fun _ => lcs A B) +
        (sumStr k j fun A' => sumStr k j fun _ => sumStr k i fun B' => lcs A' B') := by
      intro A
      have : (fun A' => sumStr k j fun B => sumStr k i fun B' => lcs A B + lcs A' B') =
          (fun A' => (sumStr k j fun B => sumStr k i fun _ => lcs A B) +
                     (sumStr k j fun _ => sumStr k i fun B' => lcs A' B')) := funext (hs1 A)
      rw [this, sumStr_add]
    have : (fun A => sumStr k j fun A' => sumStr k j fun B => sumStr k i fun B' => lcs A B + lcs A' B') =
        (fun A => (sumStr k j fun _ => sumStr k j fun B => sumStr k i fun _ => lcs A B) +
                 (sumStr k j fun A' => sumStr k j fun _ => sumStr k i fun B' => lcs A' B')) := funext hs2
    rw [this, sumStr_add, e1, e2]
  rw [lhs_eq, rectTotalK_comm k j i] at key
  grind

/-! ### Integer sums over `Fin k` and `List (Fin k)` -/

/-- Sum of an `Int`-valued function over `Fin k`. -/
def sumFinI (k : Nat) (f : Fin k → Int) : Int :=
  ((List.finRange k).map f).sum

/-- Sum of an `Int`-valued function over all strings of length `n` on `Fin k`. -/
def sumStrIK (k : Nat) : Nat → (List (Fin k) → Int) → Int
  | 0, f => f []
  | n + 1, f => sumFinI k fun c => sumStrIK k n fun s => f (c :: s)

private theorem sum_map_int_add {β : Type} (l : List β) (f g : β → Int) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_int_sub {β : Type} (l : List β) (f g : β → Int) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_int_mul_left {β : Type} (l : List β) (c : Int) (f : β → Int) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem sum_map_int_const {β : Type} (l : List β) (c : Int) :
    (l.map fun _ => c).sum = (l.length : Int) * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast; grind

private theorem sum_map_int_le {β : Type} (l : List β) {f g : β → Int} (h : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x
    omega

private theorem sum_map_int_ofNat {β : Type} (l : List β) (f : β → Nat) :
    (l.map fun x => (f x : Int)).sum = ((l.map f).sum : Int) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sumFinI_add (k : Nat) (f g : Fin k → Int) :
    sumFinI k (fun c => f c + g c) = sumFinI k f + sumFinI k g :=
  sum_map_int_add _ f g

theorem sumFinI_sub (k : Nat) (f g : Fin k → Int) :
    sumFinI k (fun c => f c - g c) = sumFinI k f - sumFinI k g :=
  sum_map_int_sub _ f g

theorem sumFinI_mul_left (k : Nat) (c : Int) (f : Fin k → Int) :
    sumFinI k (fun x => c * f x) = c * sumFinI k f :=
  sum_map_int_mul_left _ c f

theorem sumFinI_const (k : Nat) (c : Int) : sumFinI k (fun _ => c) = (k : Int) * c := by
  simp only [sumFinI, sum_map_int_const, List.length_finRange]

theorem sumFinI_le (k : Nat) {f g : Fin k → Int} (h : ∀ c, f c ≤ g c) :
    sumFinI k f ≤ sumFinI k g :=
  sum_map_int_le _ h

theorem sumFinI_ofNat (k : Nat) (f : Fin k → Nat) :
    sumFinI k (fun c => (f c : Int)) = (sumFin k f : Int) :=
  sum_map_int_ofNat _ f

theorem sumStrIK_add (k n : Nat) (f g : List (Fin k) → Int) :
    sumStrIK k n (fun s => f s + g s) = sumStrIK k n f + sumStrIK k n g := by
  induction n generalizing f g with
  | zero => simp [sumStrIK]
  | succ n ih =>
    simp only [sumStrIK]
    have : (fun c => sumStrIK k n fun s => f (c :: s) + g (c :: s)) =
        (fun c => sumStrIK k n (fun s => f (c :: s)) + sumStrIK k n (fun s => g (c :: s))) :=
      funext fun c => ih _ _
    rw [this, sumFinI_add]

theorem sumStrIK_mul_left (k n : Nat) (c : Int) (f : List (Fin k) → Int) :
    sumStrIK k n (fun s => c * f s) = c * sumStrIK k n f := by
  induction n generalizing f with
  | zero => simp [sumStrIK]
  | succ n ih =>
    simp only [sumStrIK]
    have : (fun a => sumStrIK k n fun s => c * f (a :: s)) =
        (fun a => c * sumStrIK k n fun s => f (a :: s)) := funext fun a => ih _
    rw [this, sumFinI_mul_left]

theorem sumStrIK_const (k n : Nat) (c : Int) :
    sumStrIK k n (fun _ => c) = ((k ^ n : Nat) : Int) * c := by
  induction n with
  | zero => simp [sumStrIK]
  | succ n ih =>
    simp only [sumStrIK, ih, sumFinI_const, Nat.pow_succ]
    push_cast; grind

theorem sumStrIK_le (k n : Nat) {f g : List (Fin k) → Int}
    (h : ∀ s, s.length = n → f s ≤ g s) : sumStrIK k n f ≤ sumStrIK k n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    exact sumFinI_le k fun c => ih fun s hs => h (c :: s) (by simp [hs])

theorem sumStrIK_congr_len (k n : Nat) {f g : List (Fin k) → Int}
    (h : ∀ s, s.length = n → f s = g s) : sumStrIK k n f = sumStrIK k n g :=
  Int.le_antisymm
    (sumStrIK_le k n fun s hs => Int.le_of_eq (h s hs))
    (sumStrIK_le k n fun s hs => Int.le_of_eq (h s hs).symm)

theorem sumStrIK_ofNat (k n : Nat) (f : List (Fin k) → Nat) :
    sumStrIK k n (fun s => (f s : Int)) = (sumStr k n f : Int) := by
  induction n generalizing f with
  | zero => simp [sumStrIK, sumStr]
  | succ n ih =>
    simp only [sumStrIK, sumStr]
    have : (fun c => sumStrIK k n fun s => (f (c :: s) : Int)) =
        (fun c => (sumStr k n fun s => f (c :: s) : Int)) := funext fun c => ih _
    rw [this, sumFinI_ofNat]

theorem sumStrIK_sumFinI_comm (k n : Nat) (g : Fin k → List (Fin k) → Int) :
    sumFinI k (fun a => sumStrIK k n fun s => g a s) =
      sumStrIK k n (fun s => sumFinI k fun a => g a s) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have hstep : ∀ (l : List (Fin k)) (h : Fin k → Fin k → Int),
        (l.map fun a => sumFinI k fun c => h a c).sum =
          sumFinI k fun c => (l.map fun a => h a c).sum := by
      intro l
      induction l with
      | nil =>
        intro h
        simp only [List.map_nil, List.sum_nil, sumFinI_const, Int.mul_zero]
      | cons a l ihl =>
        intro h
        simp only [List.map_cons, List.sum_cons, ihl, sumFinI_add]
    simp only [sumStrIK]
    have h1 : (fun a => sumFinI k fun c => sumStrIK k n fun s => g a (c :: s)) =
        (fun a => sumFinI k fun c => sumStrIK k n fun s => g a (c :: s)) := rfl
    rw [show sumFinI k (fun a => sumFinI k fun c => sumStrIK k n fun s => g a (c :: s)) =
        sumFinI k (fun c => sumFinI k fun a => sumStrIK k n fun s => g a (c :: s)) from
      hstep (List.finRange k) _]
    congr 1; funext c
    exact ih (fun a s => g a (c :: s))

/-! ### `k`-ary Lipschitz functions and 2nd/4th-moment martingale bounds -/

/-- `f` changes by at most `L` when any one letter of a length-`n` `Fin k`-string changes. -/
def LipK (k : Nat) (L : Int) : Nat → (List (Fin k) → Int) → Prop
  | 0, _ => True
  | n + 1, f =>
    (∀ s, s.length = n → ∀ a b : Fin k, f (a :: s) - f (b :: s) ≤ L) ∧
    (∀ a : Fin k, LipK k L n (fun s => f (a :: s)))

private theorem lipK_zero (k n : Nat) : LipK k 0 n (fun _ => 0) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨fun _ _ _ _ => by dsimp only []; omega, fun _ => ih⟩

private theorem lipK_add {k n : Nat} {L₁ L₂ : Int} {f g : List (Fin k) → Int}
    (hf : LipK k L₁ n f) (hg : LipK k L₂ n g) : LipK k (L₁ + L₂) n (fun s => f s + g s) := by
  induction n generalizing f g with
  | zero => trivial
  | succ n ih =>
    rcases hf with ⟨df, hf'⟩
    rcases hg with ⟨dg, hg'⟩
    refine ⟨fun s hs a b => ?_, fun a => ih (hf' a) (hg' a)⟩
    have d1 := df s hs a b
    have d2 := dg s hs a b
    dsimp only []
    omega

private theorem lipK_list_sum {k n : Nat} {L : Int} {β : Type} (l : List β)
    (g : β → List (Fin k) → Int) (hg : ∀ x, LipK k L n (g x)) :
    LipK k ((l.length : Int) * L) n (fun s => (l.map fun x => g x s).sum) := by
  induction l with
  | nil =>
    simp only [List.length_nil, Int.natCast_zero, Int.zero_mul, List.map_nil, List.sum_nil]
    exact lipK_zero k n
  | cons x xs ih =>
    have hadd := lipK_add (hg x) ih
    have heq : (((x :: xs).length : Nat) : Int) * L = L + (xs.length : Int) * L := by
      simp only [List.length_cons]; push_cast; grind
    rw [heq]
    simpa only [List.map_cons, List.sum_cons] using hadd

private theorem lipK_sumFin {k n : Nat} {L : Int} {f : List (Fin k) → Int}
    (hf : LipK k L (n + 1) f) :
    LipK k ((k : Int) * L) n (fun s => sumFinI k fun a => f (a :: s)) := by
  have h := lipK_list_sum (List.finRange k) (fun a s => f (a :: s)) hf.2
  simpa only [List.length_finRange, sumFinI] using h

private theorem k_dev_bounds {k : Nat} {L : Int} (f : Fin k → Int)
    (hdiff : ∀ a b : Fin k, f a - f b ≤ L) (a : Fin k) :
    (k : Int) * f a - sumFinI k f ≤ (k : Int) * L ∧
    -(((k : Int) * f a - sumFinI k f)) ≤ (k : Int) * L := by
  have e1 : (k : Int) * f a - sumFinI k f = sumFinI k (fun b => f a - f b) := by
    rw [sumFinI_sub, sumFinI_const]
  have e2 : -((k : Int) * f a - sumFinI k f) = sumFinI k (fun b => f b - f a) := by
    rw [sumFinI_sub, sumFinI_const]; omega
  constructor
  · rw [e1]
    calc sumFinI k (fun b => f a - f b) ≤ sumFinI k (fun _ => L) := sumFinI_le k fun b => hdiff a b
      _ = (k : Int) * L := sumFinI_const k L
  · rw [e2]
    calc sumFinI k (fun b => f b - f a) ≤ sumFinI k (fun _ => L) := sumFinI_le k fun b => hdiff b a
      _ = (k : Int) * L := sumFinI_const k L

private theorem k_dev_sum_zero {k : Nat} (P : Int) (f : Fin k → Int) :
    sumFinI k (fun a => P * ((k : Int) * f a - sumFinI k f)) = 0 := by
  rw [sumFinI_mul_left, sumFinI_sub, sumFinI_mul_left, sumFinI_const]
  grind

/-- Second-moment bound for `L`-Lipschitz functions on `(Fin k)^n`:
`∑ (k^n * f(w) - ∑ f)^2 ≤ n * L^2 * k^(3*n)`. -/
theorem sum_sq_bound_k (k : Nat) : ∀ (n : Nat) (L : Int) (f : List (Fin k) → Int),
    0 ≤ L → LipK k L n f →
    sumStrIK k n (fun w => (((k ^ n : Nat) : Int) * f w - sumStrIK k n f) ^ 2) ≤
      (n : Int) * L ^ 2 * ((k ^ (3 * n) : Nat) : Int) := by
  intro n
  induction n with
  | zero =>
    intro L f _ _
    simp [sumStrIK]
  | succ n ih =>
    intro L f hL hf
    let H : List (Fin k) → Int := fun s => sumFinI k fun a => f (a :: s)
    let SH : Int := sumStrIK k n H
    have hSH : sumStrIK k (n + 1) f = SH := by
      simp only [sumStrIK, SH, H]
      exact sumStrIK_sumFinI_comm k n fun a s => f (a :: s)
    have hH_lip : LipK k ((k : Int) * L) n H := lipK_sumFin hf
    have h_ih := ih ((k : Int) * L) H (Int.mul_nonneg (Int.natCast_nonneg k) hL) hH_lip
    let P : Int := ((k ^ n : Nat) : Int)
    have hstep : sumStrIK k (n + 1) (fun w => (((k ^ (n + 1) : Nat) : Int) * f w - sumStrIK k (n + 1) f) ^ 2) ≤
        sumStrIK k n (fun s => (k : Int) * (P * H s - SH) ^ 2 + (k : Int) * ((k : Int) * P * L) ^ 2) := by
      simp only [sumStrIK]
      rw [sumStrIK_sumFinI_comm]
      refine sumStrIK_le k n fun s hs => ?_
      let y := P * H s - SH
      let d : Fin k → Int := fun a => P * ((k : Int) * f (a :: s) - H s)
      have hPk : ((k ^ (n + 1) : Nat) : Int) = (k : Int) * P := by
        simp only [P]; rw [Nat.pow_succ]; push_cast; grind
      have hsplit : ∀ a : Fin k,
          (((k ^ (n + 1) : Nat) : Int) * f (a :: s) - sumStrIK k (n + 1) f) ^ 2 =
            y ^ 2 + 2 * y * d a + (d a) ^ 2 := by
        intro a
        have he : ((k ^ (n + 1) : Nat) : Int) * f (a :: s) - sumStrIK k (n + 1) f = y + d a := by
          rw [hPk, hSH]; dsimp only [y, d]; grind
        rw [he, k_pow2_eq_int, k_pow2_eq_int, k_pow2_eq_int]; grind
      have hd2 : ∀ a : Fin k, (d a) ^ 2 ≤ ((k : Int) * P * L) ^ 2 := by
        intro a
        have hbd := k_dev_bounds (fun c => f (c :: s)) (hf.1 s hs) a
        have hsq := k_sq_le_of_abs_le hbd.1 hbd.2
        have hmul := Int.mul_le_mul_of_nonneg_left hsq (k_sq_nonneg_int P)
        have e1 : (d a) ^ 2 = (P * P) * ((k : Int) * f (a :: s) - H s) ^ 2 := by
          dsimp only [d]; rw [k_pow2_eq_int, k_pow2_eq_int]; grind
        have e2 : ((k : Int) * P * L) ^ 2 = (P * P) * ((k : Int) * L) ^ 2 := by
          rw [k_pow2_eq_int, k_pow2_eq_int]; grind
        dsimp only [H] at e1
        omega
      have hsum_eq : sumFinI k (fun a => (((k ^ (n + 1) : Nat) : Int) * f (a :: s) - sumStrIK k (n + 1) f) ^ 2) =
          (k : Int) * y ^ 2 + sumFinI k (fun a => (d a) ^ 2) := by
        have h1 : (fun a => (((k ^ (n + 1) : Nat) : Int) * f (a :: s) - sumStrIK k (n + 1) f) ^ 2) =
            (fun a => (y ^ 2 + 2 * y * d a) + (d a) ^ 2) := funext hsplit
        rw [h1, sumFinI_add, sumFinI_add, sumFinI_const]
        have hz : sumFinI k (fun a => 2 * y * d a) = 0 := by
          rw [sumFinI_mul_left]
          have : sumFinI k d = 0 := k_dev_sum_zero P (fun c => f (c :: s))
          rw [this, Int.mul_zero]
        rw [hz]; omega
      change (sumFinI k fun a => (((k ^ (n + 1) : Nat) : Int) * f (a :: s) - sumStrIK k (n + 1) f) ^ 2) ≤ _
      rw [hsum_eq]
      have hsum_d2 : sumFinI k (fun a => (d a) ^ 2) ≤ (k : Int) * ((k : Int) * P * L) ^ 2 := by
        calc sumFinI k (fun a => (d a) ^ 2)
            ≤ sumFinI k (fun _ => ((k : Int) * P * L) ^ 2) := sumFinI_le k hd2
          _ = (k : Int) * ((k : Int) * P * L) ^ 2 := sumFinI_const k _
      dsimp only [y] at hsum_eq ⊢
      omega
    rw [sumStrIK_add, sumStrIK_mul_left, sumStrIK_const] at hstep
    have ek3 : ((k ^ (3 * (n + 1)) : Nat) : Int) = ((k ^ 3 : Nat) : Int) * ((k ^ (3 * n) : Nat) : Int) := by
      rw [← Int.natCast_mul, ← Nat.pow_add, show 3 + 3 * n = 3 * (n + 1) by omega]
    have ekL2 : ((k : Int) * L) ^ 2 = ((k ^ 2 : Nat) : Int) * L ^ 2 := by
      rw [k_pow2_eq_int, k_pow2_eq_int, Nat.pow_two]; push_cast; grind
    have ekP2 : ((k ^ n : Nat) : Int) * ((k : Int) * ((k : Int) * P * L) ^ 2) =
        L ^ 2 * ((k ^ (3 * (n + 1)) : Nat) : Int) := by
      have hp : ((k ^ (3 * (n + 1)) : Nat) : Int) = (k : Int) * (k : Int) * (k : Int) * (P * (P * P)) := by
        have : k ^ (3 * (n + 1)) = k * k * k * (k ^ n * (k ^ n * k ^ n)) := by
          rw [show 3 * (n + 1) = 3 + (n + (n + n)) by omega, Nat.pow_add, Nat.pow_add, Nat.pow_add]
          simp [Nat.pow_succ, Nat.mul_assoc]
        simp only [P]; rw [this]; push_cast; grind
      rw [hp, k_pow2_eq_int]; simp only [P]; grind
    have hmul_ih := Int.mul_le_mul_of_nonneg_left h_ih (Int.natCast_nonneg k)
    have hrhs1 : (k : Int) * ((n : Int) * ((k : Int) * L) ^ 2 * ((k ^ (3 * n) : Nat) : Int)) =
        (n : Int) * L ^ 2 * ((k ^ (3 * (n + 1)) : Nat) : Int) := by
      rw [ekL2, ek3]
      have ek3' : ((k ^ 3 : Nat) : Int) = (k : Int) * ((k ^ 2 : Nat) : Int) := by
        rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl
      rw [ek3']; grind
    rw [ekP2] at hstep
    rw [hrhs1] at hmul_ih
    dsimp only [P, SH] at hstep
    have hcomb : (n : Int) * L ^ 2 * ((k ^ (3 * (n + 1)) : Nat) : Int) +
        L ^ 2 * ((k ^ (3 * (n + 1)) : Nat) : Int) =
        ((n + 1 : Nat) : Int) * L ^ 2 * ((k ^ (3 * (n + 1)) : Nat) : Int) := by
      push_cast; grind
    omega

/-- Fourth-moment bound for `L`-Lipschitz functions on `(Fin k)^n`:
`∑ (k^n * f(w) - ∑ f)^4 ≤ 4 * n^2 * L^4 * k^(5*n)`. -/
theorem sum_pow4_bound_k (k : Nat) : ∀ (n : Nat) (L : Int) (f : List (Fin k) → Int),
    0 ≤ L → LipK k L n f →
    sumStrIK k n (fun w => (((k ^ n : Nat) : Int) * f w - sumStrIK k n f) ^ 4) ≤
      4 * (n : Int) ^ 2 * L ^ 4 * ((k ^ (5 * n) : Nat) : Int) := by
  intro n
  induction n with
  | zero =>
    intro L f _ _
    simp [sumStrIK]
  | succ n ih =>
    intro L f hL hf
    let H : List (Fin k) → Int := fun s => sumFinI k fun a => f (a :: s)
    let SH : Int := sumStrIK k n H
    have hSH : sumStrIK k (n + 1) f = SH := by
      simp only [sumStrIK, SH, H]
      exact sumStrIK_sumFinI_comm k n fun a s => f (a :: s)
    have hH_lip : LipK k ((k : Int) * L) n H := lipK_sumFin hf
    have h4_ih := ih ((k : Int) * L) H (Int.mul_nonneg (Int.natCast_nonneg k) hL) hH_lip
    have h2_ih := sum_sq_bound_k k n ((k : Int) * L) H (Int.mul_nonneg (Int.natCast_nonneg k) hL) hH_lip
    let P : Int := ((k ^ n : Nat) : Int)
    let D : Int := (k : Int) * P * L
    have hstep : sumStrIK k (n + 1) (fun w => (((k ^ (n + 1) : Nat) : Int) * f w - sumStrIK k (n + 1) f) ^ 4) ≤
        sumStrIK k n (fun s =>
          (k : Int) * (P * H s - SH) ^ 4 +
          (8 * (k : Int) * D ^ 2) * (P * H s - SH) ^ 2 +
          3 * (k : Int) * D ^ 4) := by
      simp only [sumStrIK]
      rw [sumStrIK_sumFinI_comm]
      refine sumStrIK_le k n fun s hs => ?_
      let y := P * H s - SH
      let d : Fin k → Int := fun a => P * ((k : Int) * f (a :: s) - H s)
      have hPk : ((k ^ (n + 1) : Nat) : Int) = (k : Int) * P := by
        simp only [P]; rw [Nat.pow_succ]; push_cast; grind
      have hd2 : ∀ a : Fin k, (d a) ^ 2 ≤ D ^ 2 := by
        intro a
        have hbd := k_dev_bounds (fun c => f (c :: s)) (hf.1 s hs) a
        have hsq := k_sq_le_of_abs_le hbd.1 hbd.2
        have hmul := Int.mul_le_mul_of_nonneg_left hsq (k_sq_nonneg_int P)
        have e1 : (d a) ^ 2 = (P * P) * ((k : Int) * f (a :: s) - H s) ^ 2 := by
          dsimp only [d]; rw [k_pow2_eq_int, k_pow2_eq_int]; grind
        have e2 : D ^ 2 = (P * P) * ((k : Int) * L) ^ 2 := by
          dsimp only [D]; rw [k_pow2_eq_int, k_pow2_eq_int]; grind
        dsimp only [H] at e1
        omega
      have hd4 : ∀ a : Fin k, (d a) ^ 4 ≤ D ^ 4 := by
        intro a
        have hsq := k_sq_le_sq_of_nonneg (k_pow_two_nonneg_int (d a)) (hd2 a)
        have e1 : (d a) ^ 4 = ((d a) ^ 2) ^ 2 := by rw [k_pow4_eq_int, k_pow2_eq_int, k_pow2_eq_int]
        have e2 : D ^ 4 = (D ^ 2) ^ 2 := by rw [k_pow4_eq_int, k_pow2_eq_int, k_pow2_eq_int]
        omega
      have hpt : ∀ a : Fin k,
          (((k ^ (n + 1) : Nat) : Int) * f (a :: s) - sumStrIK k (n + 1) f) ^ 4 ≤
            (y ^ 4 + 4 * y ^ 3 * d a) + (8 * D ^ 2 * y ^ 2 + 3 * D ^ 4) := by
        intro a
        have he : ((k ^ (n + 1) : Nat) : Int) * f (a :: s) - sumStrIK k (n + 1) f = y + d a := by
          rw [hPk, hSH]; dsimp only [y, d]; grind
        rw [he]
        have h4 := k_pow4_add_le y (d a)
        have h8 : 8 * y ^ 2 * (d a) ^ 2 ≤ 8 * D ^ 2 * y ^ 2 := by
          have hm := Int.mul_le_mul_of_nonneg_left (hd2 a)
            (Int.mul_nonneg (by omega : (0 : Int) ≤ 8) (k_pow_two_nonneg_int y))
          grind
        have h3 : 3 * (d a) ^ 4 ≤ 3 * D ^ 4 := Int.mul_le_mul_of_nonneg_left (hd4 a) (by omega)
        omega
      have hsum_le := sumFinI_le k hpt
      rw [sumFinI_add, sumFinI_add, sumFinI_const, sumFinI_const] at hsum_le
      have hz : sumFinI k (fun a => 4 * y ^ 3 * d a) = 0 := by
        rw [sumFinI_mul_left]
        have : sumFinI k d = 0 := k_dev_sum_zero P (fun c => f (c :: s))
        rw [this, Int.mul_zero]
      rw [hz] at hsum_le
      change (sumFinI k fun a => (((k ^ (n + 1) : Nat) : Int) * f (a :: s) - sumStrIK k (n + 1) f) ^ 4) ≤ _
      dsimp only [y] at hsum_le ⊢
      have hrhs_eq : ((k : Int) * (P * H s - SH) ^ 4 + 0) +
          (k : Int) * (8 * D ^ 2 * (P * H s - SH) ^ 2 + 3 * D ^ 4) =
          (k : Int) * (P * H s - SH) ^ 4 + 8 * (k : Int) * D ^ 2 * (P * H s - SH) ^ 2 +
            3 * (k : Int) * D ^ 4 := by grind
      omega
    rw [sumStrIK_add, sumStrIK_add, sumStrIK_mul_left, sumStrIK_mul_left, sumStrIK_const] at hstep
    have hP5 : ((k ^ (5 * (n + 1)) : Nat) : Int) = (k : Int) ^ 5 * ((k ^ (5 * n) : Nat) : Int) := by
      rw [show 5 * (n + 1) = 5 + 5 * n by omega, Nat.pow_add]; push_cast; rfl
    have hterm1 : (k : Int) * sumStrIK k n (fun s => (P * H s - SH) ^ 4) ≤
        4 * (n : Int) ^ 2 * L ^ 4 * ((k ^ (5 * (n + 1)) : Nat) : Int) := by
      have hm := Int.mul_le_mul_of_nonneg_left h4_ih (Int.natCast_nonneg k)
      have heq : (k : Int) * (4 * (n : Int) ^ 2 * ((k : Int) * L) ^ 4 * ((k ^ (5 * n) : Nat) : Int)) =
          4 * (n : Int) ^ 2 * L ^ 4 * ((k ^ (5 * (n + 1)) : Nat) : Int) := by
        rw [hP5]
        have hk5 : (k : Int) ^ 5 = (k : Int) * (k : Int) ^ 4 := by
          rw [Int.pow_succ, Int.mul_comm]
        rw [hk5, k_pow4_eq_int, k_pow4_eq_int, k_pow4_eq_int]; grind
      dsimp only [P, SH]
      omega
    have hterm2 : 8 * (k : Int) * D ^ 2 * sumStrIK k n (fun s => (P * H s - SH) ^ 2) ≤
        8 * (n : Int) * L ^ 4 * ((k ^ (5 * (n + 1)) : Nat) : Int) := by
      have hnn : 0 ≤ 8 * (k : Int) * D ^ 2 :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg k)) (k_pow_two_nonneg_int D)
      have hm := Int.mul_le_mul_of_nonneg_left h2_ih hnn
      have heq : 8 * (k : Int) * D ^ 2 * ((n : Int) * ((k : Int) * L) ^ 2 * ((k ^ (3 * n) : Nat) : Int)) =
          8 * (n : Int) * L ^ 4 * ((k ^ (5 * (n + 1)) : Nat) : Int) := by
        have hp : ((k ^ (5 * (n + 1)) : Nat) : Int) =
            (k : Int) ^ 5 * (P * P * ((k ^ (3 * n) : Nat) : Int)) := by
          have : k ^ (5 * (n + 1)) = k ^ 5 * (k ^ n * k ^ n * k ^ (3 * n)) := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
            congr 1; omega
          simp only [P]; rw [this]; push_cast; grind
        have hk5 : (k : Int) ^ 5 = (k : Int) * ((k : Int) * (k : Int)) * ((k : Int) * (k : Int)) := by
          simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; grind
        rw [hp, hk5]; dsimp only [D]
        rw [k_pow2_eq_int, k_pow2_eq_int, k_pow4_eq_int]; grind
      dsimp only [P, SH]
      omega
    have hterm3 : ((k ^ n : Nat) : Int) * (3 * (k : Int) * D ^ 4) =
        3 * L ^ 4 * ((k ^ (5 * (n + 1)) : Nat) : Int) := by
      have hp : ((k ^ (5 * (n + 1)) : Nat) : Int) =
          (k : Int) * (k : Int) ^ 4 * (P * P ^ 4) := by
        have : k ^ (5 * (n + 1)) = k * k ^ 4 * (k ^ n * (k ^ n) ^ 4) := by
          have hk5 : k * k ^ 4 = k ^ 5 := by rw [show k ^ 5 = k ^ 4 * k from Nat.pow_succ k 4, Nat.mul_comm]
          rw [hk5, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
          congr 1; omega
        simp only [P]; rw [this]; push_cast; rfl
      rw [hp]; dsimp only [D]
      rw [k_pow4_eq_int, k_pow4_eq_int, k_pow4_eq_int, k_pow4_eq_int]; simp only [P]; grind
    have hL4Q : 0 ≤ L ^ 4 * ((k ^ (5 * (n + 1)) : Nat) : Int) :=
      Int.mul_nonneg (k_pow_four_nonneg_int L) (Int.natCast_nonneg _)
    have hpoly : (4 * (n : Int) ^ 2 + 8 * (n : Int) + 3) ≤ 4 * ((n + 1 : Nat) : Int) ^ 2 := by
      push_cast; rw [k_pow2_eq_int, k_pow2_eq_int]; grind
    have hfin := Int.mul_le_mul_of_nonneg_right hpoly hL4Q
    rw [hterm3] at hstep
    have hlhs : 4 * (n : Int) ^ 2 * L ^ 4 * ((k ^ (5 * (n + 1)) : Nat) : Int) +
        8 * (n : Int) * L ^ 4 * ((k ^ (5 * (n + 1)) : Nat) : Int) +
        3 * L ^ 4 * ((k ^ (5 * (n + 1)) : Nat) : Int) =
        (4 * (n : Int) ^ 2 + 8 * (n : Int) + 3) * (L ^ 4 * ((k ^ (5 * (n + 1)) : Nat) : Int)) := by
      grind
    have hrhs : 4 * ((n + 1 : Nat) : Int) ^ 2 * (L ^ 4 * ((k ^ (5 * (n + 1)) : Nat) : Int)) =
        4 * ((n + 1 : Nat) : Int) ^ 2 * L ^ 4 * ((k ^ (5 * (n + 1)) : Nat) : Int) := by
      grind
    omega

/-! ### Applying the 4th-moment bound to `k`-ary `lcs` and `diagMax` -/

theorem lipK_lcs_split {k : Nat} (A B : List (Fin k)) (i n : Nat) :
    LipK k 1 n (fun w => (lcs (A ++ w.take i) (B ++ w.drop i) : Int)) := by
  induction n generalizing A B i with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun s _ a b => ?_, fun a => ?_⟩
    · cases i with
      | zero =>
        simp only [List.take_zero, List.drop_zero, List.append_nil]
        have h1 : lcs A (B ++ a :: s) ≤ lcs A (B ++ b :: s) + 1 := by
          rw [lcs_comm A, lcs_comm A]; exact lcs_change_one B s A a b
        omega
      | succ i =>
        simp only [List.take_succ_cons, List.drop_succ_cons]
        have h1 := lcs_change_one A (s.take i) (B ++ s.drop i) a b
        omega
    · cases i with
      | zero =>
        have h := ih A (B ++ [a]) 0
        simpa only [List.take_zero, List.drop_zero, List.append_nil, List.append_assoc, List.singleton_append] using h
      | succ i =>
        have h := ih (A ++ [a]) B i
        simpa only [List.take_succ_cons, List.drop_succ_cons, List.append_assoc, List.singleton_append] using h

private theorem sumStrIK_split_join (k i j : Nat) (f : List (Fin k) → Int) :
    sumStrIK k (i + j) f = sumStrIK k i (fun a => sumStrIK k j (fun b => f (a ++ b))) := by
  induction i generalizing f with
  | zero => simp [sumStrIK]
  | succ i ih =>
    simp only [Nat.add_right_comm i 1 j, sumStrIK]
    congr 1; funext c
    simpa only [List.cons_append] using ih (fun s => f (c :: s))

private theorem sumStrIK_lcs_split (k i j : Nat) :
    sumStrIK k (i + j) (fun w => (lcs (w.take i) (w.drop i) : Int)) = (rectTotalK k i j : Int) := by
  rw [sumStrIK_split_join k i j]
  have gen : ∀ (m : Nat) (g : List (Fin k) → Int) (h : List (Fin k) → Nat),
      (∀ a, a.length = m → sumStrIK k j (fun b => g (a ++ b)) = (sumStr k j (fun b => h (a ++ b)) : Int)) →
      sumStrIK k m (fun a => sumStrIK k j (fun b => g (a ++ b))) =
        (sumStr k m (fun a => sumStr k j (fun b => h (a ++ b))) : Int) := by
    intro m
    induction m with
    | zero => intro g h H; simpa [sumStrIK, sumStr] using H [] rfl
    | succ m ihm =>
      intro g h H
      simp only [sumStrIK, sumStr]
      have hc : (fun c => sumStrIK k m fun a => sumStrIK k j fun b => g ((c :: a) ++ b)) =
          (fun c => (sumStr k m fun a => sumStr k j fun b => h ((c :: a) ++ b) : Int)) := by
        funext c
        simpa only [List.cons_append] using ihm (fun s => g (c :: s)) (fun s => h (c :: s)) fun a ha => by
          simpa only [List.cons_append] using H (c :: a) (by simp [ha])
      rw [hc, sumFinI_ofNat]
  unfold rectTotalK
  rw [gen i (fun w => (lcs (w.take i) (w.drop i) : Int)) (fun w => lcs (w.take i) (w.drop i))]
  · congr 1
    refine k_sumStr_congr_len fun a ha => k_sumStr_congr_len fun b _ => ?_
    rw [← ha, List.take_left, List.drop_left]
  · intro a _
    rw [← sumStrIK_ofNat]

private theorem lcs_split_pow4_k (k i j : Nat) :
    sumStrIK k (i + j) (fun X => sumStrIK k (i + j) fun Y =>
      (((k ^ (i + j) : Nat) : Int) * (lcs (X.take i) (Y.take j) : Int) - (rectTotalK k i j : Int)) ^ 4) ≤
      4 * ((i + j : Nat) : Int) ^ 2 * ((k ^ (6 * (i + j)) : Nat) : Int) := by
  let n := i + j
  let g : List (Fin k) → Int := fun w =>
    (((k ^ n : Nat) : Int) * (lcs (w.take i) (w.drop i) : Int) - (rectTotalK k i j : Int)) ^ 4
  have hsum_f : sumStrIK k n (fun w => (lcs (w.take i) (w.drop i) : Int)) = (rectTotalK k i j : Int) :=
    sumStrIK_lcs_split k i j
  have h4 := sum_pow4_bound_k k n 1 (fun w => (lcs (w.take i) (w.drop i) : Int)) (by omega)
    (by simpa using lipK_lcs_split (k := k) [] [] i n)
  rw [hsum_f] at h4
  have h1pow : (1 : Int) ^ 4 = 1 := rfl
  rw [h1pow, Int.mul_one] at h4
  have hre : sumStrIK k n (fun X => sumStrIK k n fun Y =>
      (((k ^ n : Nat) : Int) * (lcs (X.take i) (Y.take j) : Int) - (rectTotalK k i j : Int)) ^ 4) =
      ((k ^ n : Nat) : Int) * sumStrIK k n g := by
    have hsplit : ∀ (X : List (Fin k)), X.length = n →
        sumStrIK k n (fun Y => (((k ^ n : Nat) : Int) * (lcs (X.take i) (Y.take j) : Int) - (rectTotalK k i j : Int)) ^ 4) =
          ((k ^ i : Nat) : Int) * sumStrIK k j fun B =>
            (((k ^ n : Nat) : Int) * (lcs (X.take i) B : Int) - (rectTotalK k i j : Int)) ^ 4 := by
      intro X _
      have hcomm : sumStrIK k (i + j) (fun Y =>
          (((k ^ n : Nat) : Int) * (lcs (X.take i) (Y.take j) : Int) - (rectTotalK k i j : Int)) ^ 4) =
          sumStrIK k (j + i) (fun Y =>
          (((k ^ n : Nat) : Int) * (lcs (X.take i) (Y.take j) : Int) - (rectTotalK k i j : Int)) ^ 4) := by
        rw [Nat.add_comm i j]
      rw [show n = i + j from rfl, hcomm, sumStrIK_split_join k j i]
      have hin : ∀ B : List (Fin k), B.length = j →
          sumStrIK k i (fun B' => (((k ^ n : Nat) : Int) * (lcs (X.take i) ((B ++ B').take j) : Int) -
            (rectTotalK k i j : Int)) ^ 4) =
            ((k ^ i : Nat) : Int) * (((k ^ n : Nat) : Int) * (lcs (X.take i) B : Int) - (rectTotalK k i j : Int)) ^ 4 := by
        intro B hB
        rw [← sumStrIK_const k i]
        refine sumStrIK_congr_len k i fun B' _ => ?_
        rw [← hB, List.take_left]
      rw [sumStrIK_congr_len k j hin, sumStrIK_mul_left]
    rw [sumStrIK_congr_len k n hsplit, sumStrIK_mul_left]
    have hXi : sumStrIK k n (fun X => sumStrIK k j fun B =>
        (((k ^ n : Nat) : Int) * (lcs (X.take i) B : Int) - (rectTotalK k i j : Int)) ^ 4) =
        ((k ^ j : Nat) : Int) * sumStrIK k i (fun A => sumStrIK k j fun B =>
          (((k ^ n : Nat) : Int) * (lcs A B : Int) - (rectTotalK k i j : Int)) ^ 4) := by
      rw [show n = i + j from rfl, sumStrIK_split_join k i j]
      have hX : ∀ A : List (Fin k), A.length = i →
          sumStrIK k j (fun A' => sumStrIK k j fun B =>
            (((k ^ n : Nat) : Int) * (lcs ((A ++ A').take i) B : Int) - (rectTotalK k i j : Int)) ^ 4) =
            ((k ^ j : Nat) : Int) * sumStrIK k j fun B =>
              (((k ^ n : Nat) : Int) * (lcs A B : Int) - (rectTotalK k i j : Int)) ^ 4 := by
        intro A hA
        rw [← sumStrIK_const k j]
        refine sumStrIK_congr_len k j fun A' _ => ?_
        refine sumStrIK_congr_len k j fun B _ => ?_
        rw [← hA, List.take_left]
      rw [sumStrIK_congr_len k i hX, sumStrIK_mul_left]
    have hg : sumStrIK k n g = sumStrIK k i (fun A => sumStrIK k j fun B =>
        (((k ^ n : Nat) : Int) * (lcs A B : Int) - (rectTotalK k i j : Int)) ^ 4) := by
      rw [show n = i + j from rfl, sumStrIK_split_join k i j]
      refine sumStrIK_congr_len k i fun A hA => sumStrIK_congr_len k j fun B _ => ?_
      dsimp only [g]
      rw [← hA, List.take_left, List.drop_left]
      simp only [n, hA]
    rw [hXi, ← hg]
    have hpow : ((k ^ i : Nat) : Int) * ((k ^ j : Nat) : Int) = ((k ^ n : Nat) : Int) := by
      rw [← Int.natCast_mul, ← Nat.pow_add]
    calc ((k ^ i : Nat) : Int) * (((k ^ j : Nat) : Int) * sumStrIK k n g)
        = (((k ^ i : Nat) : Int) * ((k ^ j : Nat) : Int)) * sumStrIK k n g := by grind
      _ = ((k ^ n : Nat) : Int) * sumStrIK k n g := by rw [hpow]
  rw [hre]
  have hmul := Int.mul_le_mul_of_nonneg_left h4 (Int.natCast_nonneg (k ^ n))
  have hp6 : ((k ^ n : Nat) : Int) * ((k ^ (5 * n) : Nat) : Int) = ((k ^ (6 * n) : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Nat.pow_add, show n + 5 * n = 6 * n by omega]
  calc ((k ^ n : Nat) : Int) * sumStrIK k n g
      ≤ ((k ^ n : Nat) : Int) * (4 * (n : Int) ^ 2 * ((k ^ (5 * n) : Nat) : Int)) := hmul
    _ = 4 * (n : Int) ^ 2 * (((k ^ n : Nat) : Int) * ((k ^ (5 * n) : Nat) : Int)) := by grind
    _ = 4 * (n : Int) ^ 2 * ((k ^ (6 * n) : Nat) : Int) := by rw [hp6]

/-! ### `k`-ary Cauchy–Schwarz -/

private theorem list_sum_sq_le {β : Type} (l : List β) (f : β → Nat) :
    (l.map f).sum ^ 2 ≤ l.length * (l.map fun x => f x ^ 2).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    generalize (xs.map f).sum = S at ih ⊢
    generalize (xs.map fun y => f y ^ 2).sum = Q at ih ⊢
    cases hm : xs.length with
    | zero =>
      rw [hm] at ih
      have hS0 : S = 0 := by
        have : S * S = 0 := by simpa [Nat.pow_two] using ih
        rcases Nat.mul_eq_zero.mp this with h | h <;> exact h
      subst hS0; simp
    | succ m' =>
      let m := m' + 1
      rw [hm] at ih
      have h1 : (0 : Int) ≤ ((m : Int) + 1) * ((m : Int) * (Q : Int) - (S : Int) ^ 2) := by
        have hih : ((S : Int) ^ 2) ≤ (m : Int) * (Q : Int) := by
          have := Int.ofNat_le.mpr ih
          push_cast at this; exact this
        exact Int.mul_nonneg (by omega) (by omega)
      have h2 : (0 : Int) ≤ ((S : Int) - (m : Int) * (f x : Int)) * ((S : Int) - (m : Int) * (f x : Int)) :=
        k_sq_nonneg_int _
      have hid : (m : Int) * (((m : Int) + 1) * ((f x : Int) ^ 2 + (Q : Int)) - ((f x : Int) + (S : Int)) ^ 2) =
          ((m : Int) + 1) * ((m : Int) * (Q : Int) - (S : Int) ^ 2) +
          ((S : Int) - (m : Int) * (f x : Int)) * ((S : Int) - (m : Int) * (f x : Int)) := by
        rw [k_pow2_eq_int, k_pow2_eq_int, k_pow2_eq_int]; grind
      have hmul_nn : (0 : Int) ≤ (m : Int) *
          (((m : Int) + 1) * ((f x : Int) ^ 2 + (Q : Int)) - ((f x : Int) + (S : Int)) ^ 2) := by
        omega
      have hdiff_nn : (0 : Int) ≤ ((m : Int) + 1) * ((f x : Int) ^ 2 + (Q : Int)) - ((f x : Int) + (S : Int)) ^ 2 := by
        cases Int.le_total 0 (((m : Int) + 1) * ((f x : Int) ^ 2 + (Q : Int)) - ((f x : Int) + (S : Int)) ^ 2) with
        | inl h => exact h
        | inr hle =>
          by_cases heq : ((m : Int) + 1) * ((f x : Int) ^ 2 + (Q : Int)) - ((f x : Int) + (S : Int)) ^ 2 = 0
          · omega
          · have hneg : ((m : Int) + 1) * ((f x : Int) ^ 2 + (Q : Int)) - ((f x : Int) + (S : Int)) ^ 2 ≤ -1 := by omega
            have hmpos : (0 : Int) < (m : Int) := by dsimp only [m]; omega
            have hprod := Int.mul_le_mul_of_nonneg_left hneg (Int.le_of_lt hmpos)
            omega
      have hcast : (((f x + S) ^ 2 : Nat) : Int) ≤ (((m + 1) * (f x ^ 2 + Q) : Nat) : Int) := by
        push_cast; omega
      exact Int.ofNat_le.mp hcast

theorem sumFin_sq_le (k : Nat) (f : Fin k → Nat) :
    sumFin k f ^ 2 ≤ k * sumFin k fun c => f c ^ 2 := by
  have h := list_sum_sq_le (List.finRange k) f
  simpa only [sumFin, List.length_finRange] using h

/-- Cauchy–Schwarz on `sumStr k m`: `(∑ g)^2 ≤ k^m * ∑ g^2`. -/
theorem sumStr_sq_le_k (k m : Nat) (g : List (Fin k) → Nat) :
    sumStr k m g ^ 2 ≤ k ^ m * sumStr k m fun w => g w ^ 2 := by
  induction m generalizing g with
  | zero => simp [sumStr]
  | succ m ih =>
    simp only [sumStr]
    have h1 := sumFin_sq_le k fun c => sumStr k m fun s => g (c :: s)
    have h2 : sumFin k (fun c => (sumStr k m fun s => g (c :: s)) ^ 2) ≤
        k ^ m * sumFin k (fun c => sumStr k m fun s => g (c :: s) ^ 2) := by
      rw [← sumFin_mul_left]
      exact sumFin_le fun c => ih fun s => g (c :: s)
    have h3 := Nat.mul_le_mul_left k h2
    have hpow : k ^ (m + 1) = k * k ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mul_assoc]
    exact Nat.le_trans h1 h3

/-- Fourth-power Cauchy–Schwarz on `sumStr k m`: `(∑ g)^4 ≤ k^(3*m) * ∑ g^4`. -/
theorem sumStr_pow4_le_k (k m : Nat) (g : List (Fin k) → Nat) :
    sumStr k m g ^ 4 ≤ k ^ (3 * m) * sumStr k m fun w => g w ^ 4 := by
  have h1 := sumStr_sq_le_k k m g
  have h1sq : (sumStr k m g ^ 2) ^ 2 ≤ (k ^ m * sumStr k m fun w => g w ^ 2) ^ 2 :=
    Nat.pow_le_pow_left h1 2
  have h2 := sumStr_sq_le_k k m (fun w => g w ^ 2)
  have h2m : (k ^ m) ^ 2 * (sumStr k m fun w => g w ^ 2) ^ 2 ≤
      (k ^ m) ^ 2 * (k ^ m * sumStr k m fun w => (g w ^ 2) ^ 2) :=
    Nat.mul_le_mul_left _ h2
  have e4 : ∀ x : Nat, (x ^ 2) ^ 2 = x ^ 4 := fun x => by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have e3m : (k ^ m) ^ 2 * k ^ m = k ^ (3 * m) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, show m * 2 + m = 3 * m by omega]
  rw [e4] at h1sq
  simp only [e4] at h2m
  rw [Nat.mul_pow] at h1sq
  have htr := Nat.le_trans h1sq h2m
  rw [← Nat.mul_assoc, e3m] at htr
  exact htr

/-- Cauchy–Schwarz twice on pairs `(X, Y) ∈ (Fin k)^n × (Fin k)^n`: `(∑ h)^4 ≤ k^(6*n) * ∑ h^4`. -/
theorem sumStr_pair_pow4_le_k (k n : Nat) (h : List (Fin k) → List (Fin k) → Nat) :
    (sumStr k n fun X => sumStr k n fun Y => h X Y) ^ 4 ≤
      k ^ (6 * n) * (sumStr k n fun X => sumStr k n fun Y => h X Y ^ 4) := by
  have h1 := sumStr_pow4_le_k k (2 * n) fun w => h (w.take n) (w.drop n)
  have e1 : (sumStr k (2 * n) fun w => h (w.take n) (w.drop n)) =
      sumStr k n fun X => sumStr k n fun Y => h X Y := by
    rw [show 2 * n = n + n by omega, sumStr_append n n]
    refine k_sumStr_congr_len fun X hX => k_sumStr_congr_len fun Y _ => ?_
    rw [← hX, List.take_left, List.drop_left]
  have e2 : (sumStr k (2 * n) fun w => h (w.take n) (w.drop n) ^ 4) =
      sumStr k n fun X => sumStr k n fun Y => h X Y ^ 4 := by
    rw [show 2 * n = n + n by omega, sumStr_append n n]
    refine k_sumStr_congr_len fun X hX => k_sumStr_congr_len fun Y _ => ?_
    rw [← hX, List.take_left, List.drop_left]
  rw [e1, e2, show 3 * (2 * n) = 6 * n by omega] at h1
  exact h1

/-! ### Diagonal maximum fourth-moment bound for arbitrary `k > 0` -/

/-- Total of `diagMax n` over all pairs of `Fin k`-strings of length `n`. -/
def diagTotalK (k n : Nat) : Nat :=
  sumStr k n fun X => sumStr k n fun Y => diagMax n fun i j => lcs (X.take i) (Y.take j)

private theorem sumStrIK_sumStr_pair (k n : Nat) (f : List (Fin k) → List (Fin k) → Nat) :
    sumStrIK k n (fun X => sumStrIK k n fun Y => (f X Y : Int)) =
      ((sumStr k n fun X => sumStr k n fun Y => f X Y) : Int) := by
  have h1 : ∀ X, sumStrIK k n (fun Y => (f X Y : Int)) = (sumStr k n fun Y => f X Y : Int) :=
    fun X => sumStrIK_ofNat k n (f X)
  have h2 : (fun X => sumStrIK k n fun Y => (f X Y : Int)) = (fun X => (sumStr k n fun Y => f X Y : Int)) :=
    funext h1
  rw [h2, sumStrIK_ofNat]

private theorem sumStrIK_pair_le (k n : Nat) {f g : List (Fin k) → List (Fin k) → Int}
    (h : ∀ X Y, X.length = n → Y.length = n → f X Y ≤ g X Y) :
    sumStrIK k n (fun X => sumStrIK k n fun Y => f X Y) ≤ sumStrIK k n (fun X => sumStrIK k n fun Y => g X Y) :=
  sumStrIK_le k n fun X hX => sumStrIK_le k n fun Y hY => h X Y hX hY

private theorem sumStrIK_pair_add (k n : Nat) (f g : List (Fin k) → List (Fin k) → Int) :
    sumStrIK k n (fun X => sumStrIK k n fun Y => f X Y + g X Y) =
      sumStrIK k n (fun X => sumStrIK k n fun Y => f X Y) +
      sumStrIK k n (fun X => sumStrIK k n fun Y => g X Y) := by
  have h1 : (fun X => sumStrIK k n fun Y => f X Y + g X Y) =
      (fun X => sumStrIK k n (f X) + sumStrIK k n (g X)) := funext fun X => sumStrIK_add k n (f X) (g X)
  rw [h1, sumStrIK_add]

/-- **Purely rational fourth-moment bound on `2 * diagTotalK k n - total k n`**:
`(2 * diagTotalK k n - total k n)^4 ≤ 64 * n^3 * k^(8 * n)` whenever `0 < k` and
`total k n ≤ 2 * diagTotalK k n`. -/
theorem diagTotalK_fourth_bound {k : Nat} (hk : 0 < k) (n : Nat)
    (hle : total k n ≤ 2 * diagTotalK k n) :
    (2 * diagTotalK k n - total k n) ^ 4 ≤ 64 * n ^ 3 * k ^ (8 * n) := by
  cases n with
  | zero =>
    have h1 : diagTotalK k 0 = 0 := by simp [diagTotalK, sumStr, diagMax, dmaxAux]
    have h2 : total k 0 = 0 := by simp [total, sumStr]
    rw [h1, h2]; simp
  | succ n' =>
    let n := n' + 1
    let μ := total k n
    let gap (X Y : List (Fin k)) : Nat :=
      (2 * k ^ (2 * n) * diagMax n fun i j => lcs (X.take i) (Y.take j)) - μ
    have hsum_gap : k ^ (2 * n) * (2 * diagTotalK k n - μ) ≤
        sumStr k n fun X => sumStr k n fun Y => gap X Y := by
      have key : sumStr k n (fun X => sumStr k n fun Y =>
          (2 * k ^ (2 * n) * diagMax n fun i j => lcs (X.take i) (Y.take j))) ≤
          sumStr k n (fun X => sumStr k n fun Y => gap X Y + μ) := by
        refine sumStr_le n fun X => sumStr_le n fun Y => ?_
        dsimp only [gap]; omega
      have hlhs : (sumStr k n fun X => sumStr k n fun Y =>
          2 * k ^ (2 * n) * diagMax n fun i j => lcs (X.take i) (Y.take j)) =
          k ^ (2 * n) * (2 * diagTotalK k n) := by
        have hY : (fun X : List (Fin k) => sumStr k n fun Y =>
            2 * k ^ (2 * n) * diagMax n fun i j => lcs (X.take i) (Y.take j)) =
            (fun X : List (Fin k) => 2 * k ^ (2 * n) * sumStr k n fun Y =>
              diagMax n fun i j => lcs (X.take i) (Y.take j)) := by
          funext X; exact sumStr_mul_left n (2 * k ^ (2 * n)) _
        rw [hY, sumStr_mul_left]
        unfold diagTotalK; ac_rfl
      have hrhs : (sumStr k n fun X => sumStr k n fun Y => gap X Y + μ) =
          (sumStr k n fun X => sumStr k n fun Y => gap X Y) + k ^ (2 * n) * μ := by
        have hY : (fun X : List (Fin k) => sumStr k n fun Y => gap X Y + μ) =
            (fun X : List (Fin k) => (sumStr k n fun Y => gap X Y) + k ^ n * μ) := by
          funext X; rw [sumStr_add, sumStr_const]
        have hp2 : k ^ n * (k ^ n * μ) = k ^ (2 * n) * μ := by
          rw [← Nat.mul_assoc, ← Nat.pow_add, show n + n = 2 * n by omega]
        rw [hY, sumStr_add, sumStr_const, hp2]
      rw [hlhs, hrhs] at key
      rw [Nat.mul_sub_left_distrib]
      omega
    let term (i : Nat) (X Y : List (Fin k)) : Int :=
      (16 * ((k ^ (4 * n) : Nat) : Int)) *
        (((k ^ n : Nat) : Int) * (lcs (X.take i) (Y.take (n - i)) : Int) - (rectTotalK k i (n - i) : Int)) ^ 4
    have hterm_nn : ∀ i X Y, 0 ≤ term i X Y := fun i X Y =>
      Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) (k_pow_four_nonneg_int _)
    have hsum_range_nn : ∀ m X Y, 0 ≤ ((List.range m).map (fun r => term (r + 1) X Y)).sum := by
      intro m X Y
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
        exact Int.add_nonneg ih (hterm_nn _ _ _)
    have hpt : ∀ X Y : List (Fin k), ((gap X Y : Int) ^ 4) ≤
        ((List.range (n - 1)).map (fun r => term (r + 1) X Y)).sum := by
      intro X Y
      by_cases hg : gap X Y = 0
      · simp only [hg, Int.natCast_zero]
        have hz : ((0 : Int) ^ 4) = 0 := rfl
        rw [hz]; exact hsum_range_nn (n - 1) X Y
      · have hpos : μ < 2 * k ^ (2 * n) * diagMax n fun i j => lcs (X.take i) (Y.take j) := by
          dsimp only [gap] at hg; omega
        have hex : ∃ i j, i + j = n ∧ diagMax n (fun i j => lcs (X.take i) (Y.take j)) ≤
            lcs (X.take i) (Y.take j) := by
          have aux : ∀ m : Nat, m ≤ n → ∃ i, i ≤ m ∧
              dmaxAux (fun i j => lcs (X.take i) (Y.take j)) n m ≤ lcs (X.take i) (Y.take (n - i)) := by
            intro m hm
            induction m with
            | zero => exact ⟨0, Nat.le_refl _, Nat.le_refl _⟩
            | succ m ih =>
              rcases Nat.le_total (lcs (X.take (m + 1)) (Y.take (n - (m + 1))))
                  (dmaxAux (fun i j => lcs (X.take i) (Y.take j)) n m) with h | h
              · obtain ⟨i, him, hi⟩ := ih (by omega)
                refine ⟨i, by omega, ?_⟩
                simp only [dmaxAux, Nat.max_eq_right h]; exact hi
              · refine ⟨m + 1, Nat.le_refl _, ?_⟩
                simp only [dmaxAux, Nat.max_eq_left h]; exact Nat.le_refl _
          obtain ⟨i, hin, hi⟩ := aux n (Nat.le_refl _)
          exact ⟨i, n - i, by omega, hi⟩
        obtain ⟨i, j, hij, hmax⟩ := hex
        obtain rfl : j = n - i := by omega
        have hi_pos : 0 < i := by
          by_cases hi0 : i = 0
          · subst hi0
            simp only [List.take_zero, lcs_nil_left, Nat.le_zero] at hmax
            rw [hmax, Nat.mul_zero] at hpos; omega
          · omega
        have hi_lt : i < n := by
          by_cases hin : i = n
          · subst hin
            simp only [Nat.sub_self, List.take_zero, lcs_nil_right, Nat.le_zero] at hmax
            rw [hmax, Nat.mul_zero] at hpos; omega
          · have : i ≤ n := by omega
            omega
        have hgap_le : (gap X Y : Int) ≤
            (2 * ((k ^ n : Nat) : Int)) *
              (((k ^ n : Nat) : Int) * (lcs (X.take i) (Y.take (n - i)) : Int) - (rectTotalK k i (n - i) : Int)) := by
          have hrect := two_mul_rectTotalK_le k i (n - i)
          rw [show i + (n - i) = n by omega] at hrect
          have hgap_nat : gap X Y ≤ 2 * k ^ (2 * n) * lcs (X.take i) (Y.take (n - i)) - μ := by
            dsimp only [gap]
            have := Nat.mul_le_mul_left (2 * k ^ (2 * n)) hmax
            omega
          have hp_eq : (2 * ((k ^ n : Nat) : Int)) * ((k ^ n : Nat) : Int) = 2 * ((k ^ (2 * n) : Nat) : Int) := by
            have : k ^ n * k ^ n = k ^ (2 * n) := by rw [← Nat.pow_add, show n + n = 2 * n by omega]
            have hc : ((k ^ n : Nat) : Int) * ((k ^ n : Nat) : Int) = ((k ^ (2 * n) : Nat) : Int) := by
              rw [← Int.natCast_mul, this]
            grind
          have hp_eq2 : (2 * ((k ^ n : Nat) : Int)) * (rectTotalK k i (n - i) : Int) ≤ (μ : Int) := by
            have := Int.ofNat_le.mpr hrect
            push_cast at this; exact this
          have hcast : (gap X Y : Int) ≤ 2 * ((k ^ (2 * n) : Nat) : Int) * (lcs (X.take i) (Y.take (n - i)) : Int) - (μ : Int) := by
            have h1 := Int.ofNat_le.mpr hgap_nat
            have hle_mu : μ ≤ 2 * k ^ (2 * n) * lcs (X.take i) (Y.take (n - i)) := by
              have := Nat.mul_le_mul_left (2 * k ^ (2 * n)) hmax
              omega
            rw [Int.ofNat_sub hle_mu] at h1
            push_cast at h1
            exact h1
          calc (gap X Y : Int)
              ≤ 2 * ((k ^ (2 * n) : Nat) : Int) * (lcs (X.take i) (Y.take (n - i)) : Int) - (μ : Int) := hcast
            _ ≤ 2 * ((k ^ (2 * n) : Nat) : Int) * (lcs (X.take i) (Y.take (n - i)) : Int) -
                  (2 * ((k ^ n : Nat) : Int)) * (rectTotalK k i (n - i) : Int) := by omega
            _ = (2 * ((k ^ n : Nat) : Int)) *
                  (((k ^ n : Nat) : Int) * (lcs (X.take i) (Y.take (n - i)) : Int) - (rectTotalK k i (n - i) : Int)) := by
                rw [← hp_eq]; grind
        have hgap4 : (gap X Y : Int) ^ 4 ≤ term i X Y := by
          have h1 := k_sq_le_sq_of_nonneg (Int.natCast_nonneg _) hgap_le
          have h2 := k_sq_le_sq_of_nonneg (k_pow_two_nonneg_int _) h1
          have e4 : ∀ z : Int, (z ^ 2) ^ 2 = z ^ 4 := fun z => by
            rw [k_pow4_eq_int, k_pow2_eq_int, k_pow2_eq_int]
          have e2p : (2 * ((k ^ n : Nat) : Int)) ^ 4 = 16 * ((k ^ (4 * n) : Nat) : Int) := by
            have : (k ^ n) ^ 4 = k ^ (4 * n) := by rw [← Nat.pow_mul, Nat.mul_comm]
            have hc : ((k ^ n : Nat) : Int) ^ 4 = ((k ^ (4 * n) : Nat) : Int) := by
              rw [← Int.natCast_pow, this]
            rw [← hc, k_pow4_eq_int, k_pow4_eq_int]; grind
          rw [e4, e4] at h2
          have emul : ((2 * ((k ^ n : Nat) : Int)) *
              (((k ^ n : Nat) : Int) * (lcs (X.take i) (Y.take (n - i)) : Int) - (rectTotalK k i (n - i) : Int))) ^ 4 =
              term i X Y := by
            dsimp only [term]
            rw [← e2p, k_pow4_eq_int, k_pow4_eq_int, k_pow4_eq_int]; grind
          rw [emul] at h2
          exact h2
        have hmem : term i X Y ≤ ((List.range (n - 1)).map (fun r => term (r + 1) X Y)).sum := by
          have hi' : i - 1 < n - 1 := by omega
          have heq : (i - 1) + 1 = i := by omega
          have gen_mem : ∀ m r, r < m → term (r + 1) X Y ≤ ((List.range m).map (fun t => term (t + 1) X Y)).sum := by
            intro m
            induction m with
            | zero => intro r hr; omega
            | succ m ihm =>
              intro r hr
              rw [List.range_succ, List.map_append, List.sum_append]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
              rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | rfl
              · have := ihm r hr'
                have hnn := hterm_nn (m + 1) X Y
                omega
              · have hnn := hsum_range_nn r X Y
                omega
          rw [← heq]
          exact gen_mem (n - 1) (i - 1) hi'
        omega
    have hsum_gap4 : (sumStrIK k n fun X => sumStrIK k n fun Y => (gap X Y : Int) ^ 4) ≤
        64 * ((n - 1 : Nat) : Int) * (n : Int) ^ 2 * ((k ^ (10 * n) : Nat) : Int) := by
      have h1 := sumStrIK_pair_le k n (f := fun X Y => (gap X Y : Int) ^ 4)
        (g := fun X Y => ((List.range (n - 1)).map (fun r => term (r + 1) X Y)).sum)
        fun X Y _ _ => hpt X Y
      have hswap : ∀ m : Nat,
          sumStrIK k n (fun X => sumStrIK k n fun Y => ((List.range m).map (fun r => term (r + 1) X Y)).sum) =
          ((List.range m).map (fun r => sumStrIK k n fun X => sumStrIK k n fun Y => term (r + 1) X Y)).sum := by
        intro m
        induction m with
        | zero =>
          simp only [List.range_zero, List.map_nil, List.sum_nil]
          have z1 : ∀ X : List (Fin k), sumStrIK k n (fun _ => (0 : Int)) = 0 := fun _ => by rw [sumStrIK_const]; omega
          rw [sumStrIK_congr_len k n (fun X _ => z1 X), sumStrIK_const]; omega
        | succ m ihm =>
          simp only [List.range_succ, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
          rw [sumStrIK_pair_add, ihm]
      rw [hswap] at h1
      have hterm_bd : ∀ r, r < n - 1 →
          (sumStrIK k n fun X => sumStrIK k n fun Y => term (r + 1) X Y) ≤
            64 * (n : Int) ^ 2 * ((k ^ (10 * n) : Nat) : Int) := by
        intro r hr
        have hre : (sumStrIK k n fun X => sumStrIK k n fun Y => term (r + 1) X Y) =
            (16 * ((k ^ (4 * n) : Nat) : Int)) * sumStrIK k n fun X => sumStrIK k n fun Y =>
              (((k ^ n : Nat) : Int) * (lcs (X.take (r + 1)) (Y.take (n - (r + 1))) : Int) -
                (rectTotalK k (r + 1) (n - (r + 1)) : Int)) ^ 4 := by
          have hY : (fun X => sumStrIK k n fun Y => term (r + 1) X Y) =
              (fun X => (16 * ((k ^ (4 * n) : Nat) : Int)) * sumStrIK k n fun Y =>
                (((k ^ n : Nat) : Int) * (lcs (X.take (r + 1)) (Y.take (n - (r + 1))) : Int) -
                  (rectTotalK k (r + 1) (n - (r + 1)) : Int)) ^ 4) := by
            funext X; exact sumStrIK_mul_left k n _ _
          rw [hY, sumStrIK_mul_left]
        rw [hre]
        have hsplit := lcs_split_pow4_k k (r + 1) (n - (r + 1))
        have hrn : r + 1 + (n - (r + 1)) = n := by omega
        rw [hrn] at hsplit
        have e10 : ((k ^ (4 * n) : Nat) : Int) * ((k ^ (6 * n) : Nat) : Int) = ((k ^ (10 * n) : Nat) : Int) := by
          rw [← Int.natCast_mul, ← Nat.pow_add, show 4 * n + 6 * n = 10 * n by omega]
        have hmul := Int.mul_le_mul_of_nonneg_left hsplit (Int.mul_nonneg (by omega : (0 : Int) ≤ 16) (Int.natCast_nonneg (k ^ (4 * n))))
        calc (16 * ((k ^ (4 * n) : Nat) : Int)) * sumStrIK k n (fun X => sumStrIK k n fun Y =>
              (((k ^ n : Nat) : Int) * (lcs (X.take (r + 1)) (Y.take (n - (r + 1))) : Int) -
                (rectTotalK k (r + 1) (n - (r + 1)) : Int)) ^ 4)
            ≤ (16 * ((k ^ (4 * n) : Nat) : Int)) * (4 * (n : Int) ^ 2 * ((k ^ (6 * n) : Nat) : Int)) := hmul
          _ = 64 * (n : Int) ^ 2 * (((k ^ (4 * n) : Nat) : Int) * ((k ^ (6 * n) : Nat) : Int)) := by grind
          _ = 64 * (n : Int) ^ 2 * ((k ^ (10 * n) : Nat) : Int) := by rw [e10]
      have hlist_bd : ∀ m, m ≤ n - 1 →
          ((List.range m).map (fun r => sumStrIK k n fun X => sumStrIK k n fun Y => term (r + 1) X Y)).sum ≤
            (m : Int) * (64 * (n : Int) ^ 2 * ((k ^ (10 * n) : Nat) : Int)) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          rw [List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
          have h1' := ihm (by omega)
          have h2' := hterm_bd m (by omega)
          generalize ((k ^ (10 * n) : Nat) : Int) = Q10 at h1' h2' ⊢
          push_cast; grind
      have hbd := hlist_bd (n - 1) (Nat.le_refl _)
      have heq_mul : ((n - 1 : Nat) : Int) * (64 * (n : Int) ^ 2 * ((k ^ (10 * n) : Nat) : Int)) =
          64 * ((n - 1 : Nat) : Int) * (n : Int) ^ 2 * ((k ^ (10 * n) : Nat) : Int) := by grind
      rw [← heq_mul]
      exact Int.le_trans h1 hbd
    have hcs := sumStr_pair_pow4_le_k k n gap
    have hpow_cs : (k ^ (2 * n) * (2 * diagTotalK k n - μ)) ^ 4 ≤
        (sumStr k n fun X => sumStr k n fun Y => gap X Y) ^ 4 :=
      Nat.pow_le_pow_left hsum_gap 4
    have hsum_nat : (sumStr k n fun X => sumStr k n fun Y => gap X Y ^ 4) ≤
        64 * (n - 1) * n ^ 2 * k ^ (10 * n) := by
      have hc : ((sumStr k n fun X => sumStr k n fun Y => gap X Y ^ 4) : Int) =
          sumStrIK k n fun X => sumStrIK k n fun Y => (gap X Y : Int) ^ 4 := by
        rw [← sumStrIK_sumStr_pair k n (fun X Y => gap X Y ^ 4)]
        refine sumStrIK_congr_len k n fun X _ => sumStrIK_congr_len k n fun Y _ => ?_
        push_cast; rfl
      have hle_int : ((sumStr k n fun X => sumStr k n fun Y => gap X Y ^ 4) : Int) ≤
          ((64 * (n - 1) * n ^ 2 * k ^ (10 * n) : Nat) : Int) := by
        rw [hc]; push_cast; exact hsum_gap4
      exact Int.ofNat_le.mp hle_int
    have hchain := Nat.le_trans hpow_cs (Nat.le_trans hcs (Nat.mul_le_mul_left _ hsum_nat))
    rw [Nat.mul_pow, ← Nat.pow_mul, show 2 * n * 4 = 8 * n by omega] at hchain
    have hrhs : k ^ (6 * n) * (64 * (n - 1) * n ^ 2 * k ^ (10 * n)) ≤
        k ^ (8 * n) * (64 * n ^ 3 * k ^ (8 * n)) := by
      have hp : k ^ (6 * n) * k ^ (10 * n) = k ^ (8 * n) * k ^ (8 * n) := by
        rw [← Nat.pow_add, ← Nat.pow_add, show 6 * n + 10 * n = 8 * n + 8 * n by omega]
      have hn1 : (n - 1) * n ^ 2 ≤ n ^ 3 := by
        rw [show n ^ 3 = n * n ^ 2 by rw [Nat.pow_succ, Nat.mul_comm]]
        exact Nat.mul_le_mul_right _ (by omega)
      calc k ^ (6 * n) * (64 * (n - 1) * n ^ 2 * k ^ (10 * n))
          = (64 * ((n - 1) * n ^ 2)) * (k ^ (6 * n) * k ^ (10 * n)) := by ac_rfl
        _ ≤ (64 * n ^ 3) * (k ^ (8 * n) * k ^ (8 * n)) := by
            rw [hp]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hn1)
        _ = k ^ (8 * n) * (64 * n ^ 3 * k ^ (8 * n)) := by ac_rfl
    have hfin := Nat.le_trans hchain hrhs
    exact Nat.le_of_mul_le_mul_left hfin (Nat.pow_pos hk)

/-! ### Superadditivity amplification and the `k`-ary rational rate theorem -/

private theorem totalK_mul_ge (k n r : Nat) :
    r * k ^ (2 * r * n) * total k n ≤ k ^ (2 * n) * total k (r * n) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsup := total_superadditive k (r * n) n
    rw [show r * n + n = (r + 1) * n by rw [Nat.succ_mul]] at hsup
    have hp1 : k ^ (2 * (r + 1) * n) = k ^ (2 * r * n) * k ^ (2 * n) := by
      rw [← Nat.pow_add]
      congr 1
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
    have hp2 : k ^ (2 * (r * n)) = k ^ (2 * r * n) := by rw [Nat.mul_assoc]
    have h1 := Nat.mul_le_mul_left (k ^ (2 * n)) ih
    have h2 := Nat.mul_le_mul_left (k ^ (2 * n)) hsup
    rw [Nat.mul_add] at h2
    have hcomb : r * k ^ (2 * (r + 1) * n) * total k n + k ^ (2 * n) * (k ^ (2 * r * n) * total k n) ≤
        k ^ (2 * n) * total k ((r + 1) * n) := by
      rw [hp1]
      calc r * (k ^ (2 * r * n) * k ^ (2 * n)) * total k n + k ^ (2 * n) * (k ^ (2 * r * n) * total k n)
          = k ^ (2 * n) * (r * k ^ (2 * r * n) * total k n) + k ^ (2 * n) * (k ^ (2 * r * n) * total k n) := by ac_rfl
        _ ≤ k ^ (2 * n) * (k ^ (2 * n) * total k (r * n)) + k ^ (2 * n) * (k ^ (2 * r * n) * total k n) := by
            exact Nat.add_le_add_right h1 _
        _ = k ^ (2 * n) * (k ^ (2 * n) * total k (r * n)) + k ^ (2 * n) * (k ^ (2 * (r * n)) * total k n) := by
            rw [hp2]
        _ ≤ k ^ (2 * n) * total k ((r + 1) * n) := h2
    have hlhs : (r + 1) * k ^ (2 * (r + 1) * n) * total k n =
        r * k ^ (2 * (r + 1) * n) * total k n + k ^ (2 * n) * (k ^ (2 * r * n) * total k n) := by
      rw [hp1, Nat.succ_mul, Nat.add_mul]; ac_rfl
    rw [hlhs]
    exact hcomb

private theorem totalK_mono_add (k a r : Nat) : k ^ (2 * r) * total k a ≤ total k (a + r) := by
  have h := total_superadditive k a r
  omega

private theorem k_pow4_mono_lt {a b : Nat} (h : a ^ 4 ≤ b ^ 4) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inl hlt =>
    have h2 : b ^ 2 < a ^ 2 := by
      simpa only [Nat.pow_two] using Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    have h4 : (b ^ 2) ^ 2 < (a ^ 2) ^ 2 := by
      simpa only [Nat.pow_two] using Nat.mul_lt_mul_of_lt_of_lt h2 h2
    have e4 : ∀ x : Nat, (x ^ 2) ^ 2 = x ^ 4 := fun x => by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    rw [e4, e4] at h4
    omega
  | inr hle => exact hle

/-- Generic `k`-ary asymptotic lower bound: any diagonal total bound of the form
`k ^ (2 * n) * (R * n) ≤ 2 * S * diagTotalK k n + k ^ (2 * n) * C` lifts via the
fourth-moment bridge to `p * k ^ (2 * m) * m ≤ q * total k m` (`E[L_{m,k}] / m ≥ p / q`)
for every rational `p / q < R / S`. -/
theorem asymptotic_total_lower_of_diag_bound_k {k S R C : Nat} (hk : 0 < k) (hS : 0 < S)
    (hdiag_fn : ∀ n, k ^ (2 * n) * (R * n) ≤ 2 * S * diagTotalK k n + k ^ (2 * n) * C)
    {p q : Nat} (hq : 0 < q) (hlt : p * S < R * q) :
    ∃ N, ∀ m, N ≤ m → p * k ^ (2 * m) * m ≤ q * total k m := by
  let P' := 2 * p * S + 1
  let Q' := 2 * q * S
  have hQ' : 0 < Q' := Nat.mul_pos (Nat.mul_pos (by omega) hq) hS
  have hgap : P' * S < R * Q' := by
    dsimp only [P', Q']
    have : p * S + 1 ≤ R * q := hlt
    have hmul := Nat.mul_le_mul_right (2 * S) this
    grind
  let A := C * Q' + 1
  let B := 64 * S ^ 4 * Q' ^ 4
  let half := A + 8 * B + 1
  let n := 2 * half
  have hn_pos : 0 < n := by omega
  have hdiag : k ^ (2 * n) * (R * n) ≤ 2 * S * diagTotalK k n + k ^ (2 * n) * C := hdiag_fn n
  have hn_good : P' * k ^ (2 * n) * n ≤ Q' * total k n := by
    have h2diag : R * k ^ (2 * n) * n ≤ S * (2 * diagTotalK k n) + C * k ^ (2 * n) := by
      have e1 : R * k ^ (2 * n) * n = k ^ (2 * n) * (R * n) := by ac_rfl
      have e2 : S * (2 * diagTotalK k n) = 2 * S * diagTotalK k n := by ac_rfl
      have e3 : C * k ^ (2 * n) = k ^ (2 * n) * C := by ac_rfl
      rw [e1, e2, e3]; exact hdiag
    have hbridge : Q' * S * (2 * diagTotalK k n) ≤ Q' * S * total k n + half * k ^ (2 * n) := by
      cases Nat.le_total (2 * diagTotalK k n) (total k n) with
      | inl hle =>
        have := Nat.mul_le_mul_left (Q' * S) hle
        omega
      | inr hge =>
        have h4 := diagTotalK_fourth_bound hk n hge
        have hdiff4 : (Q' * S * (2 * diagTotalK k n - total k n)) ^ 4 ≤ B * n ^ 3 * k ^ (8 * n) := by
          rw [Nat.mul_pow, Nat.mul_pow]
          have hB : Q' ^ 4 * S ^ 4 * 64 = B := by dsimp only [B]; ac_rfl
          calc Q' ^ 4 * S ^ 4 * (2 * diagTotalK k n - total k n) ^ 4
              ≤ Q' ^ 4 * S ^ 4 * (64 * n ^ 3 * k ^ (8 * n)) := Nat.mul_le_mul_left _ h4
            _ = (Q' ^ 4 * S ^ 4 * 64) * n ^ 3 * k ^ (8 * n) := by ac_rfl
            _ = B * n ^ 3 * k ^ (8 * n) := by rw [hB]
        have hpow_cmp : B * n ^ 3 * k ^ (8 * n) ≤ (half * k ^ (2 * n)) ^ 4 := by
          have hp4 : (half * k ^ (2 * n)) ^ 4 = half ^ 4 * k ^ (8 * n) := by
            rw [Nat.mul_pow, ← Nat.pow_mul, show 2 * n * 4 = 8 * n by omega]
          rw [hp4]
          refine Nat.mul_le_mul_right _ ?_
          have hn_pow : n ^ 3 = 8 * half ^ 3 := by
            have hn2 : n = 2 * half := rfl
            rw [hn2, Nat.mul_pow]
          have hhalf_ge : 8 * B ≤ half := by dsimp only [half]; omega
          rw [hn_pow, show half ^ 4 = half * half ^ 3 by rw [Nat.pow_succ, Nat.mul_comm]]
          calc B * (8 * half ^ 3) = (8 * B) * half ^ 3 := by ac_rfl
            _ ≤ half * half ^ 3 := Nat.mul_le_mul_right _ hhalf_ge
        have h1le := k_pow4_mono_lt (Nat.le_trans hdiff4 hpow_cmp)
        rw [Nat.mul_sub_left_distrib] at h1le
        have hQS := Nat.mul_le_mul_left (Q' * S) hge
        omega
    have hQ'2 := Nat.mul_le_mul_left Q' h2diag
    rw [Nat.mul_add] at hQ'2
    have hcomb : Q' * (R * k ^ (2 * n) * n) ≤
        Q' * S * total k n + half * k ^ (2 * n) + Q' * (C * k ^ (2 * n)) := by
      have eQS : Q' * (S * (2 * diagTotalK k n)) = Q' * S * (2 * diagTotalK k n) := by ac_rfl
      omega
    have hA_le : C * Q' + half ≤ n := by dsimp only [n, half, A]; omega
    have hgap1 : P' * S + 1 ≤ R * Q' := hgap
    have hleft : P' * S * k ^ (2 * n) * n + k ^ (2 * n) * n ≤ Q' * (R * k ^ (2 * n) * n) := by
      have hmul := Nat.mul_le_mul_right (k ^ (2 * n) * n) hgap1
      rw [Nat.add_mul, Nat.one_mul] at hmul
      calc P' * S * k ^ (2 * n) * n + k ^ (2 * n) * n
          = (P' * S) * (k ^ (2 * n) * n) + k ^ (2 * n) * n := by ac_rfl
        _ ≤ (R * Q') * (k ^ (2 * n) * n) := hmul
        _ = Q' * (R * k ^ (2 * n) * n) := by ac_rfl
    have hright : half * k ^ (2 * n) + Q' * (C * k ^ (2 * n)) ≤ k ^ (2 * n) * n := by
      calc half * k ^ (2 * n) + Q' * (C * k ^ (2 * n))
          = (C * Q' + half) * k ^ (2 * n) := by grind
        _ ≤ n * k ^ (2 * n) := Nat.mul_le_mul_right _ hA_le
        _ = k ^ (2 * n) * n := by ac_rfl
    have hS_cancel : S * (P' * k ^ (2 * n) * n) ≤ S * (Q' * total k n) := by
      have e1 : P' * S * k ^ (2 * n) * n = S * (P' * k ^ (2 * n) * n) := by ac_rfl
      have e2 : Q' * S * total k n = S * (Q' * total k n) := by ac_rfl
      omega
    exact Nat.le_of_mul_le_mul_left hS_cancel hS
  refine ⟨(2 * S * p + 1) * n, fun m hm => ?_⟩
  let t := m / n
  let r := m % n
  have hmr : m = t * n + r := by
    have := Nat.div_add_mod m n
    rw [Nat.mul_comm] at this
    exact this.symm
  have hr_lt : r < n := Nat.mod_lt m hn_pos
  have ht_ge : 2 * S * p + 1 ≤ t := by
    have : (2 * S * p + 1) * n ≤ m := hm
    have := Nat.div_le_div_right (c := n) this
    rwa [Nat.mul_div_cancel _ hn_pos] at this
  have hmul_tot := totalK_mul_ge k n t
  have hmono_tot := totalK_mono_add k (t * n) r
  have hp_m : k ^ (2 * m) = k ^ (2 * t * n) * k ^ (2 * r) := by
    rw [hmr, Nat.mul_add, Nat.pow_add, Nat.mul_assoc]
  have htotal_m : t * k ^ (2 * m) * total k n ≤ k ^ (2 * n) * total k m := by
    calc t * k ^ (2 * m) * total k n
        = k ^ (2 * r) * (t * k ^ (2 * t * n) * total k n) := by rw [hp_m]; ac_rfl
      _ ≤ k ^ (2 * r) * (k ^ (2 * n) * total k (t * n)) := Nat.mul_le_mul_left _ hmul_tot
      _ = k ^ (2 * n) * (k ^ (2 * r) * total k (t * n)) := by ac_rfl
      _ ≤ k ^ (2 * n) * total k (t * n + r) := Nat.mul_le_mul_left _ hmono_tot
      _ = k ^ (2 * n) * total k m := by rw [← hmr]
  have h1 : Q' * (t * k ^ (2 * m) * total k n) ≤ Q' * (k ^ (2 * n) * total k m) :=
    Nat.mul_le_mul_left Q' htotal_m
  have h2 : t * k ^ (2 * m) * (P' * k ^ (2 * n) * n) ≤ t * k ^ (2 * m) * (Q' * total k n) :=
    Nat.mul_le_mul_left _ hn_good
  have h3 : k ^ (2 * n) * (t * P' * k ^ (2 * m) * n) ≤ k ^ (2 * n) * (Q' * total k m) := by
    calc k ^ (2 * n) * (t * P' * k ^ (2 * m) * n)
        = t * k ^ (2 * m) * (P' * k ^ (2 * n) * n) := by ac_rfl
      _ ≤ t * k ^ (2 * m) * (Q' * total k n) := h2
      _ = Q' * (t * k ^ (2 * m) * total k n) := by ac_rfl
      _ ≤ Q' * (k ^ (2 * n) * total k m) := h1
      _ = k ^ (2 * n) * (Q' * total k m) := by ac_rfl
  have h4 := Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos hk)
  have htn_cmp : 2 * S * p * m ≤ t * P' * n := by
    have hp_r : 2 * S * p * r ≤ t * n := by
      calc 2 * S * p * r ≤ (2 * S * p) * n := Nat.mul_le_mul_left _ (Nat.le_of_lt hr_lt)
        _ ≤ t * n := Nat.mul_le_mul_right _ (by omega)
    dsimp only [P']
    rw [hmr, Nat.mul_add]
    calc 2 * S * p * (t * n) + 2 * S * p * r
        ≤ 2 * S * p * (t * n) + t * n := Nat.add_le_add_left hp_r _
      _ = t * (2 * p * S + 1) * n := by grind
  have h5 : 2 * S * (p * k ^ (2 * m) * m) ≤ 2 * S * (q * total k m) := by
    calc 2 * S * (p * k ^ (2 * m) * m)
        = (2 * S * p * m) * k ^ (2 * m) := by ac_rfl
      _ ≤ (t * P' * n) * k ^ (2 * m) := Nat.mul_le_mul_right _ htn_cmp
      _ = t * P' * k ^ (2 * m) * n := by ac_rfl
      _ ≤ Q' * total k m := h4
      _ = 2 * S * (q * total k m) := by dsimp only [Q']; ac_rfl
  exact Nat.le_of_mul_le_mul_left h5 (by omega)

end Stats.Sequences
