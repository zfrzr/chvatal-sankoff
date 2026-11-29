import Stats.Sequences.RowAutomaton.Sound
import Stats.Sequences.Expected

/-!
# Rational fourth-moment bridge from `RowCert` to expected LCS length

`RowCert.lower` bounds the diagonal maximum `diagMax n`. This module proves in Lean 4 core
(no Mathlib, no real numbers):

1. `two_mul_rectTotal_le`: `2 * 2^(i + j) * rectTotal i j ≤ total 2 (i + j)`.
2. `sum_pow4_bound`: a Doob-martingale fourth-moment bound for any `L`-Lipschitz function on
   binary strings of length `n`, proved by induction with no logarithms or exponentials.
3. `diagTotal_fourth_bound`: `(2 * diagTotal n - total 2 n)^4 ≤ 3 * n^3 * 2^(8 * n)`
   (whenever `total 2 n ≤ 2 * diagTotal n`).
4. `RowCert.asymptotic_total_lower`: for any rational `p / q < 2 * R / S`, there exists `N`
   such that for all `m ≥ N`, `p * 2^(2 * m) * m ≤ q * total 2 m` (i.e. `E[L_m] / m ≥ p / q`).
-/

namespace Stats.Sequences

/-! ### List & algebraic helpers -/

theorem sumStr_congr_len {k n : Nat} {f g : List (Fin k) → Nat}
    (h : ∀ s, s.length = n → f s = g s) : sumStr k n f = sumStr k n g :=
  Nat.le_antisymm
    (sumStr_le_of_length n fun s hs => Nat.le_of_eq (h s hs))
    (sumStr_le_of_length n fun s hs => Nat.le_of_eq (h s hs).symm)

private theorem pow2_eq_int (x : Int) : x ^ 2 = x * x := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem pow4_eq_int (x : Int) : x ^ 4 = (x * x) * (x * x) := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  ac_rfl

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h' : 0 ≤ -x := by omega
    have : x * x = (-x) * (-x) := by grind
    rw [this]; exact Int.mul_nonneg h' h'

private theorem pow2_nonneg_int (k : Nat) : (0 : Int) ≤ (2 ^ k : Int) :=
  Int.natCast_nonneg (2 ^ k)

private theorem pow_two_nonneg_int (x : Int) : 0 ≤ x ^ 2 := by
  rw [pow2_eq_int]; exact sq_nonneg_int x

private theorem pow_four_nonneg_int (x : Int) : 0 ≤ x ^ 4 := by
  rw [pow4_eq_int]; exact sq_nonneg_int _

private theorem sq_le_of_abs_le {x L : Int} (h1 : x ≤ L) (h2 : -x ≤ L) : x ^ 2 ≤ L ^ 2 := by
  have hmul : 0 ≤ (L - x) * (L + x) := Int.mul_nonneg (by omega) (by omega)
  have heq : (L - x) * (L + x) = L ^ 2 - x ^ 2 := by
    rw [pow2_eq_int, pow2_eq_int]; grind
  omega

private theorem sq_le_sq_of_nonneg {a b : Int} (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have hmul : 0 ≤ (b - a) * (b + a) := Int.mul_nonneg (by omega) (by omega)
  have heq : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by
    rw [pow2_eq_int, pow2_eq_int]; grind
  omega

private theorem nat_add_sq_le (a b : Nat) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have hnn : (0 : Int) ≤ ((a : Int) - (b : Int)) * ((a : Int) - (b : Int)) := sq_nonneg_int _
  have hdiff : ((a + b : Nat) : Int) ^ 2 ≤ 2 * ((a : Int) ^ 2 + (b : Int) ^ 2) := by
    rw [pow2_eq_int, pow2_eq_int, pow2_eq_int]
    push_cast
    grind
  have hcast : (((a + b) ^ 2 : Nat) : Int) ≤ ((2 * (a ^ 2 + b ^ 2) : Nat) : Int) := by
    push_cast; exact hdiff
  exact Int.ofNat_le.mp hcast

/-! ### Rectangular LCS totals and symmetry -/

/-- Sum of `lcs A B` over `A ∈ {0,1}^i` and `B ∈ {0,1}^j`. -/
def rectTotal (i j : Nat) : Nat :=
  sumStr 2 i fun A => sumStr 2 j fun B => lcs A B

theorem rectTotal_comm (i j : Nat) : rectTotal i j = rectTotal j i := by
  unfold rectTotal
  rw [sumStr_comm]
  refine congrArg (sumStr 2 j) ?_
  funext B
  refine congrArg (sumStr 2 i) ?_
  funext A
  exact lcs_comm A B

/-- `2 * E[L_{i,j}] ≤ E[L_{i+j}]`, cleared of denominators (`2^(2*(i+j))`). -/
theorem two_mul_rectTotal_le (i j : Nat) :
    2 * 2 ^ (i + j) * rectTotal i j ≤ total 2 (i + j) := by
  have key : sumStr 2 i (fun A => sumStr 2 j fun A' =>
      sumStr 2 j fun B => sumStr 2 i fun B' => lcs A B + lcs A' B') ≤ total 2 (i + j) := by
    unfold total
    rw [sumStr_append i j]
    apply sumStr_le; intro A
    apply sumStr_le; intro A'
    rw [show i + j = j + i by omega, sumStr_append j i]
    apply sumStr_le; intro B
    apply sumStr_le; intro B'
    exact lcs_append_append_ge A A' B B'
  have e1 : (sumStr 2 i fun A => sumStr 2 j fun _ => sumStr 2 j fun B => sumStr 2 i fun _ => lcs A B) =
      2 ^ (i + j) * rectTotal i j := by
    unfold rectTotal
    have hB : ∀ A : List (Fin 2), (sumStr 2 j fun B => sumStr 2 i fun _ => lcs A B) =
        2 ^ i * sumStr 2 j fun B => lcs A B := by
      intro A
      have h1 : (fun B => sumStr 2 i fun _ => lcs A B) = (fun B => 2 ^ i * lcs A B) := by
        funext B; exact sumStr_const 2 i (lcs A B)
      rw [h1, sumStr_mul_left]
    have hA' : ∀ A : List (Fin 2), (sumStr 2 j fun _ => sumStr 2 j fun B => sumStr 2 i fun _ => lcs A B) =
        2 ^ j * (2 ^ i * sumStr 2 j fun B => lcs A B) := by
      intro A; rw [sumStr_const 2 j, hB A]
    have htop : (fun A => sumStr 2 j fun _ => sumStr 2 j fun B => sumStr 2 i fun _ => lcs A B) =
        (fun A => (2 ^ j * 2 ^ i) * sumStr 2 j fun B => lcs A B) := by
      funext A; rw [hA' A, Nat.mul_assoc]
    rw [htop, sumStr_mul_left, Nat.pow_add, Nat.mul_comm (2 ^ i) (2 ^ j)]
  have e2 : (sumStr 2 i fun _ => sumStr 2 j fun A' => sumStr 2 j fun _ => sumStr 2 i fun B' => lcs A' B') =
      2 ^ (i + j) * rectTotal j i := by
    unfold rectTotal
    have hA' : ∀ A' : List (Fin 2), (sumStr 2 j fun _ => sumStr 2 i fun B' => lcs A' B') =
        2 ^ j * sumStr 2 i fun B' => lcs A' B' := fun A' => sumStr_const 2 j _
    have h1 : (sumStr 2 j fun A' => sumStr 2 j fun _ => sumStr 2 i fun B' => lcs A' B') =
        2 ^ j * sumStr 2 j fun A' => sumStr 2 i fun B' => lcs A' B' := by
      have : (fun A' => sumStr 2 j fun _ => sumStr 2 i fun B' => lcs A' B') =
          (fun A' => 2 ^ j * sumStr 2 i fun B' => lcs A' B') := funext hA'
      rw [this, sumStr_mul_left]
    rw [sumStr_const 2 i, h1, ← Nat.mul_assoc, ← Nat.pow_add]
  have lhs_eq : sumStr 2 i (fun A => sumStr 2 j fun A' =>
      sumStr 2 j fun B => sumStr 2 i fun B' => lcs A B + lcs A' B') =
      2 ^ (i + j) * rectTotal i j + 2 ^ (i + j) * rectTotal j i := by
    have hs1 : ∀ A A', (sumStr 2 j fun B => sumStr 2 i fun B' => lcs A B + lcs A' B') =
        (sumStr 2 j fun B => sumStr 2 i fun _ => lcs A B) +
        (sumStr 2 j fun _ => sumStr 2 i fun B' => lcs A' B') := by
      intro A A'
      have : (fun B => sumStr 2 i fun B' => lcs A B + lcs A' B') =
          (fun B => (sumStr 2 i fun _ => lcs A B) + (sumStr 2 i fun B' => lcs A' B')) := by
        funext B; exact sumStr_add i _ _
      rw [this, sumStr_add]
    have hs2 : ∀ A, (sumStr 2 j fun A' => sumStr 2 j fun B => sumStr 2 i fun B' => lcs A B + lcs A' B') =
        (sumStr 2 j fun _ => sumStr 2 j fun B => sumStr 2 i fun _ => lcs A B) +
        (sumStr 2 j fun A' => sumStr 2 j fun _ => sumStr 2 i fun B' => lcs A' B') := by
      intro A
      have : (fun A' => sumStr 2 j fun B => sumStr 2 i fun B' => lcs A B + lcs A' B') =
          (fun A' => (sumStr 2 j fun B => sumStr 2 i fun _ => lcs A B) +
                     (sumStr 2 j fun _ => sumStr 2 i fun B' => lcs A' B')) := funext (hs1 A)
      rw [this, sumStr_add]
    have : (fun A => sumStr 2 j fun A' => sumStr 2 j fun B => sumStr 2 i fun B' => lcs A B + lcs A' B') =
        (fun A => (sumStr 2 j fun _ => sumStr 2 j fun B => sumStr 2 i fun _ => lcs A B) +
                 (sumStr 2 j fun A' => sumStr 2 j fun _ => sumStr 2 i fun B' => lcs A' B')) := funext hs2
    rw [this, sumStr_add, e1, e2]
  rw [lhs_eq, rectTotal_comm j i] at key
  grind

/-! ### Integer sums over binary strings and 1-Lipschitz moment bounds -/

/-- Sum of an `Int`-valued function over all binary strings of length `n`. -/
def sumStrI : Nat → (List (Fin 2) → Int) → Int
  | 0, f => f []
  | n + 1, f => sumStrI n (fun s => f (0 :: s)) + sumStrI n (fun s => f (1 :: s))

theorem sumStrI_add (n : Nat) (f g : List (Fin 2) → Int) :
    sumStrI n (fun s => f s + g s) = sumStrI n f + sumStrI n g := by
  induction n generalizing f g with
  | zero => simp [sumStrI]
  | succ n ih => simp only [sumStrI, ih]; omega

theorem sumStrI_sub (n : Nat) (f g : List (Fin 2) → Int) :
    sumStrI n (fun s => f s - g s) = sumStrI n f - sumStrI n g := by
  induction n generalizing f g with
  | zero => simp [sumStrI]
  | succ n ih => simp only [sumStrI, ih]; omega

theorem sumStrI_mul_left (n : Nat) (c : Int) (f : List (Fin 2) → Int) :
    sumStrI n (fun s => c * f s) = c * sumStrI n f := by
  induction n generalizing f with
  | zero => simp [sumStrI]
  | succ n ih => simp only [sumStrI, ih, Int.mul_add]

theorem sumStrI_const (n : Nat) (c : Int) : sumStrI n (fun _ => c) = (2 ^ n : Int) * c := by
  induction n with
  | zero => simp [sumStrI]
  | succ n ih =>
    simp only [sumStrI, ih]
    rw [Int.pow_succ]
    grind

theorem sumStrI_nonneg (n : Nat) {f : List (Fin 2) → Int} (h : ∀ s, s.length = n → 0 ≤ f s) :
    0 ≤ sumStrI n f := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [sumStrI]
    exact Int.add_nonneg (ih fun s hs => h (0 :: s) (by simp [hs]))
      (ih fun s hs => h (1 :: s) (by simp [hs]))

theorem sumStrI_le (n : Nat) {f g : List (Fin 2) → Int} (h : ∀ s, s.length = n → f s ≤ g s) :
    sumStrI n f ≤ sumStrI n g := by
  have : 0 ≤ sumStrI n fun s => g s - f s := sumStrI_nonneg n fun s hs => Int.sub_nonneg.mpr (h s hs)
  rw [sumStrI_sub] at this
  omega

theorem sumStrI_congr_len (n : Nat) {f g : List (Fin 2) → Int}
    (h : ∀ s, s.length = n → f s = g s) : sumStrI n f = sumStrI n g :=
  Int.le_antisymm
    (sumStrI_le n fun s hs => Int.le_of_eq (h s hs))
    (sumStrI_le n fun s hs => Int.le_of_eq (h s hs).symm)

theorem sumStrI_ofNat (n : Nat) (f : List (Fin 2) → Nat) :
    sumStrI n (fun s => (f s : Int)) = (sumStr 2 n f : Int) := by
  induction n generalizing f with
  | zero => simp [sumStrI, sumStr]
  | succ n ih =>
    simp only [sumStrI, sumStr, sumFin_two, ih]
    omega

/-- `f` changes by at most `L` when any one bit of a length-`n` input flips. -/
def Lip (L : Int) : Nat → (List (Fin 2) → Int) → Prop
  | 0, _ => True
  | n + 1, f =>
    (∀ s, s.length = n → f (0 :: s) - f (1 :: s) ≤ L ∧ f (1 :: s) - f (0 :: s) ≤ L) ∧
    Lip L n (fun s => f (0 :: s)) ∧ Lip L n (fun s => f (1 :: s))

private theorem lip_add {L₁ L₂ : Int} {n : Nat} {f g : List (Fin 2) → Int}
    (hf : Lip L₁ n f) (hg : Lip L₂ n g) : Lip (L₁ + L₂) n (fun s => f s + g s) := by
  induction n generalizing f g with
  | zero => trivial
  | succ n ih =>
    rcases hf with ⟨df, hf0, hf1⟩
    rcases hg with ⟨dg, hg0, hg1⟩
    refine ⟨fun s hs => ?_, ih hf0 hg0, ih hf1 hg1⟩
    have d1 := df s hs
    have d2 := dg s hs
    dsimp only []
    omega

private theorem lip_pair_sum {L : Int} {n : Nat} {f : List (Fin 2) → Int} (hf : Lip L (n + 1) f) :
    Lip (2 * L) n (fun s => f (0 :: s) + f (1 :: s)) := by
  rw [show 2 * L = L + L by omega]
  exact lip_add hf.2.1 hf.2.2

/-- Second-moment bound for `L`-Lipschitz functions on binary strings of length `n`:
`4 * ∑ (2^n f(w) - ∑ f)^2 ≤ n * L^2 * 2^(3n)`. -/
theorem sum_sq_bound : ∀ (n : Nat) (L : Int) (f : List (Fin 2) → Int),
    0 ≤ L → Lip L n f →
    4 * sumStrI n (fun w => ((2 ^ n : Int) * f w - sumStrI n f) ^ 2) ≤
      (n : Int) * L ^ 2 * (2 ^ (3 * n) : Int) := by
  intro n
  induction n with
  | zero =>
    intro L f _ _
    simp [sumStrI]
  | succ n ih =>
    intro L f hL hf
    let H : List (Fin 2) → Int := fun s => f (0 :: s) + f (1 :: s)
    let SH : Int := sumStrI n H
    have hSH : sumStrI (n + 1) f = SH := by
      simp only [sumStrI, SH, H, sumStrI_add]
    have hH_lip : Lip (2 * L) n H := lip_pair_sum hf
    have h_ih := ih (2 * L) H (by omega) hH_lip
    let P : Int := (2 ^ n : Int)
    have hstep : sumStrI (n + 1) (fun w => ((2 ^ (n + 1) : Int) * f w - sumStrI (n + 1) f) ^ 2) ≤
        sumStrI n (fun s => 2 * (P * H s - SH) ^ 2 + 2 * (P * L) ^ 2) := by
      simp only [sumStrI]
      rw [← sumStrI_add]
      refine sumStrI_le n fun s hs => ?_
      have hd := hf.1 s hs
      let y := P * H s - SH
      let d := P * (f (0 :: s) - f (1 :: s))
      have hP2 : ((2 ^ (n + 1) : Nat) : Int) = 2 * P := by
        simp only [P]; rw [Nat.pow_succ]; push_cast; omega
      have h0 : ((2 ^ (n + 1) : Nat) : Int) * f (0 :: s) - sumStrI (n + 1) f = y + d := by
        rw [hP2, hSH]; dsimp only [y, d, H]; grind
      have h1 : ((2 ^ (n + 1) : Nat) : Int) * f (1 :: s) - sumStrI (n + 1) f = y - d := by
        rw [hP2, hSH]; dsimp only [y, d, H]; grind
      have hid : (y + d) ^ 2 + (y - d) ^ 2 = 2 * y ^ 2 + 2 * d ^ 2 := by
        rw [pow2_eq_int, pow2_eq_int, pow2_eq_int, pow2_eq_int]; grind
      have hd2 : d ^ 2 ≤ (P * L) ^ 2 := by
        have hsq := sq_le_of_abs_le (x := f (0 :: s) - f (1 :: s)) (L := L) hd.1 (by omega)
        have hmul := Int.mul_le_mul_of_nonneg_left hsq (sq_nonneg_int P)
        have e1 : d ^ 2 = (P * P) * (f (0 :: s) - f (1 :: s)) ^ 2 := by
          dsimp only [d]; rw [pow2_eq_int, pow2_eq_int]; grind
        have e2 : (P * L) ^ 2 = (P * P) * L ^ 2 := by
          rw [pow2_eq_int, pow2_eq_int]; grind
        omega
      change (((2 ^ (n + 1) : Nat) : Int) * f (0 :: s) - sumStrI (n + 1) f) ^ 2 +
          (((2 ^ (n + 1) : Nat) : Int) * f (1 :: s) - sumStrI (n + 1) f) ^ 2 ≤ _
      rw [h0, h1, hid]
      dsimp only [y]
      omega
    rw [sumStrI_add, sumStrI_mul_left, sumStrI_const] at hstep
    have e3 : (2 : Int) ^ (3 * (n + 1)) = 8 * (2 : Int) ^ (3 * n) := by
      rw [show 3 * (n + 1) = 3 * n + 3 by omega, Int.pow_add]; omega
    have eL : (2 * L) ^ 2 = 4 * L ^ 2 := by rw [pow2_eq_int, pow2_eq_int]; grind
    have ePL : (2 : Int) ^ n * (2 * (P * L) ^ 2) = 2 * (L ^ 2 * (2 : Int) ^ (3 * n)) := by
      have hp : (2 : Int) ^ (3 * n) = P * (P * P) := by
        simp only [P, show 3 * n = n + (n + n) by omega, Int.pow_add]
      rw [hp, pow2_eq_int]; grind
    rw [eL] at h_ih
    rw [ePL] at hstep
    rw [e3]
    generalize sumStrI n (fun s => (P * H s - SH) ^ 2) = S2 at h_ih hstep
    generalize sumStrI (n + 1) (fun w => ((2 ^ (n + 1) : Int) * f w - sumStrI (n + 1) f) ^ 2) = T2 at hstep ⊢
    generalize (2 : Int) ^ (3 * n) = Q3 at h_ih hstep ⊢
    have h4 : 4 * T2 ≤ 2 * (4 * S2) + 8 * (L ^ 2 * Q3) := by omega
    have h_ih' : 2 * (4 * S2) ≤ 2 * ((n : Int) * (4 * L ^ 2) * Q3) :=
      Int.mul_le_mul_of_nonneg_left h_ih (by omega)
    have hfin : 2 * ((n : Int) * (4 * L ^ 2) * Q3) + 8 * (L ^ 2 * Q3) =
        ((n + 1 : Nat) : Int) * L ^ 2 * (8 * Q3) := by
      push_cast; grind
    omega

/-- Fourth-moment bound for `L`-Lipschitz functions on binary strings of length `n`:
`16 * ∑ (2^n f(w) - ∑ f)^4 ≤ 3 * n^2 * L^4 * 2^(5n)`. -/
theorem sum_pow4_bound : ∀ (n : Nat) (L : Int) (f : List (Fin 2) → Int),
    0 ≤ L → Lip L n f →
    16 * sumStrI n (fun w => ((2 ^ n : Int) * f w - sumStrI n f) ^ 4) ≤
      3 * (n : Int) ^ 2 * L ^ 4 * (2 ^ (5 * n) : Int) := by
  intro n
  induction n with
  | zero =>
    intro L f _ _
    simp [sumStrI]
  | succ n ih =>
    intro L f hL hf
    let H : List (Fin 2) → Int := fun s => f (0 :: s) + f (1 :: s)
    let SH : Int := sumStrI n H
    have hSH : sumStrI (n + 1) f = SH := by
      simp only [sumStrI, SH, H, sumStrI_add]
    have hH_lip : Lip (2 * L) n H := lip_pair_sum hf
    have h4_ih := ih (2 * L) H (by omega) hH_lip
    have h2_ih := sum_sq_bound n (2 * L) H (by omega) hH_lip
    let P : Int := (2 ^ n : Int)
    have hstep : sumStrI (n + 1) (fun w => ((2 ^ (n + 1) : Int) * f w - sumStrI (n + 1) f) ^ 4) ≤
        sumStrI n (fun s => 2 * (P * H s - SH) ^ 4 + 12 * (P * L) ^ 2 * (P * H s - SH) ^ 2 + 2 * (P * L) ^ 4) := by
      simp only [sumStrI]
      rw [← sumStrI_add]
      refine sumStrI_le n fun s hs => ?_
      have hd := hf.1 s hs
      let y := P * H s - SH
      let d := P * (f (0 :: s) - f (1 :: s))
      have hP2 : (2 : Int) ^ (n + 1) = 2 * P := by
        simp only [P]; rw [Int.pow_succ]; omega
      have h0 : (2 : Int) ^ (n + 1) * f (0 :: s) - sumStrI (n + 1) f = y + d := by
        rw [hP2, hSH]; dsimp only [y, d, H]; grind
      have h1 : (2 : Int) ^ (n + 1) * f (1 :: s) - sumStrI (n + 1) f = y - d := by
        rw [hP2, hSH]; dsimp only [y, d, H]; grind
      have hid : (y + d) ^ 4 + (y - d) ^ 4 = 2 * y ^ 4 + 12 * d ^ 2 * y ^ 2 + 2 * d ^ 4 := by
        rw [pow4_eq_int, pow4_eq_int, pow4_eq_int, pow4_eq_int, pow2_eq_int, pow2_eq_int]; grind
      have hd2 : d ^ 2 ≤ (P * L) ^ 2 := by
        have hsq := sq_le_of_abs_le (x := f (0 :: s) - f (1 :: s)) (L := L) hd.1 (by omega)
        have hmul := Int.mul_le_mul_of_nonneg_left hsq (sq_nonneg_int P)
        have e1 : d ^ 2 = (P * P) * (f (0 :: s) - f (1 :: s)) ^ 2 := by
          dsimp only [d]; rw [pow2_eq_int, pow2_eq_int]; grind
        have e2 : (P * L) ^ 2 = (P * P) * L ^ 2 := by
          rw [pow2_eq_int, pow2_eq_int]; grind
        omega
      have hd4 : d ^ 4 ≤ (P * L) ^ 4 := by
        have hsq := sq_le_sq_of_nonneg (pow_two_nonneg_int d) hd2
        have e1 : d ^ 4 = (d ^ 2) ^ 2 := by rw [pow4_eq_int, pow2_eq_int, pow2_eq_int]
        have e2 : (P * L) ^ 4 = ((P * L) ^ 2) ^ 2 := by rw [pow4_eq_int, pow2_eq_int, pow2_eq_int]
        omega
      have hmul : 12 * d ^ 2 * y ^ 2 ≤ 12 * (P * L) ^ 2 * y ^ 2 := by
        have h12 := Int.mul_le_mul_of_nonneg_left hd2 (by omega : (0 : Int) ≤ 12)
        have h12' : 12 * d ^ 2 ≤ 12 * (P * L) ^ 2 := h12
        exact Int.mul_le_mul_of_nonneg_right h12' (pow_two_nonneg_int y)
      change ((2 : Int) ^ (n + 1) * f (0 :: s) - sumStrI (n + 1) f) ^ 4 +
          ((2 : Int) ^ (n + 1) * f (1 :: s) - sumStrI (n + 1) f) ^ 4 ≤ _
      rw [h0, h1, hid]
      dsimp only [y]
      have h12' : 12 * d ^ 2 * (P * H s - SH) ^ 2 ≤ 12 * (P * L) ^ 2 * (P * H s - SH) ^ 2 := hmul
      omega
    rw [sumStrI_add, sumStrI_add, sumStrI_mul_left, sumStrI_mul_left, sumStrI_const] at hstep
    have e2L2 : (2 * L) ^ 2 = 4 * L ^ 2 := by rw [pow2_eq_int, pow2_eq_int]; grind
    have e2L4 : (2 * L) ^ 4 = 16 * L ^ 4 := by rw [pow4_eq_int, pow4_eq_int]; grind
    rw [e2L2] at h2_ih
    rw [e2L4] at h4_ih
    have hP2pow : (P * L) ^ 2 * (2 : Int) ^ (3 * n) = L ^ 2 * (2 : Int) ^ (5 * n) := by
      have hp : (2 : Int) ^ (5 * n) = P * P * (2 : Int) ^ (3 * n) := by
        simp only [P, show 5 * n = n + n + 3 * n by omega, Int.pow_add]
      rw [hp, pow2_eq_int]; grind
    have hP4pow : (2 : Int) ^ n * (2 * (P * L) ^ 4) = 2 * (L ^ 4 * (2 : Int) ^ (5 * n)) := by
      have hp : (2 : Int) ^ (5 * n) = P * (P * P * P * P) := by
        simp only [P, show 5 * n = n + (n + n + n + n) by omega, Int.pow_add]
      rw [hp, pow4_eq_int]; grind
    have ht2 : 16 * (12 * (P * L) ^ 2 * sumStrI n fun s => (P * H s - SH) ^ 2) ≤
        192 * (n : Int) * L ^ 4 * (2 : Int) ^ (5 * n) := by
      have hmul := Int.mul_le_mul_of_nonneg_left h2_ih (pow_two_nonneg_int (P * L))
      have h1 : 16 * (12 * (P * L) ^ 2 * sumStrI n fun s => (P * H s - SH) ^ 2) =
          48 * ((P * L) ^ 2 * (4 * sumStrI n fun s => (P * H s - SH) ^ 2)) := by grind
      have h2 : 48 * ((P * L) ^ 2 * (4 * sumStrI n fun s => (P * H s - SH) ^ 2)) ≤
          48 * ((P * L) ^ 2 * ((n : Int) * (4 * L ^ 2) * (2 : Int) ^ (3 * n))) :=
        Int.mul_le_mul_of_nonneg_left hmul (by omega)
      have h3 : 48 * ((P * L) ^ 2 * ((n : Int) * (4 * L ^ 2) * (2 : Int) ^ (3 * n))) =
          192 * (n : Int) * L ^ 2 * ((P * L) ^ 2 * (2 : Int) ^ (3 * n)) := by grind
      rw [h3, hP2pow] at h2
      have h4 : 192 * (n : Int) * L ^ 2 * (L ^ 2 * (2 : Int) ^ (5 * n)) =
          192 * (n : Int) * L ^ 4 * (2 : Int) ^ (5 * n) := by
        rw [pow2_eq_int, pow4_eq_int]; grind
      omega
    have e5 : (2 : Int) ^ (5 * (n + 1)) = 32 * (2 : Int) ^ (5 * n) := by
      rw [show 5 * (n + 1) = 5 * n + 5 by omega, Int.pow_add]; omega
    have hQ5nn : 0 ≤ (2 : Int) ^ (5 * n) := Int.pow_nonneg (by omega)
    rw [hP4pow] at hstep
    rw [e5]
    generalize sumStrI n (fun s => (P * H s - SH) ^ 4) = S4 at hstep h4_ih
    generalize sumStrI n (fun s => (P * H s - SH) ^ 2) = S2 at hstep ht2
    generalize sumStrI (n + 1) (fun w => ((2 ^ (n + 1) : Int) * f w - sumStrI (n + 1) f) ^ 4) = T4 at hstep ⊢
    generalize (2 : Int) ^ (5 * n) = Q5 at hstep h4_ih ht2 hQ5nn ⊢
    have hL4Q : 0 ≤ L ^ 4 * Q5 := Int.mul_nonneg (pow_four_nonneg_int L) hQ5nn
    have ht1 : 16 * (2 * S4) ≤ 96 * (n : Int) ^ 2 * (L ^ 4 * Q5) := by
      have h2 := Int.mul_le_mul_of_nonneg_left h4_ih (by omega : (0 : Int) ≤ 2)
      have e1 : 16 * (2 * S4) = 2 * (16 * S4) := by omega
      have e2 : 2 * (3 * (n : Int) ^ 2 * (16 * L ^ 4) * Q5) = 96 * (n : Int) ^ 2 * (L ^ 4 * Q5) := by grind
      omega
    have hstep16 : 16 * T4 ≤
        16 * (2 * S4) + 16 * (12 * (P * L) ^ 2 * S2) + 32 * (L ^ 4 * Q5) := by
      omega
    have hsum16 : 16 * T4 ≤ (3 * (n : Int) ^ 2 + 6 * (n : Int) + 1) * (32 * (L ^ 4 * Q5)) := by
      have hrhs : 96 * (n : Int) ^ 2 * (L ^ 4 * Q5) + 192 * (n : Int) * (L ^ 4 * Q5) + 32 * (L ^ 4 * Q5) =
          (3 * (n : Int) ^ 2 + 6 * (n : Int) + 1) * (32 * (L ^ 4 * Q5)) := by grind
      have ht2' : 16 * (12 * (P * L) ^ 2 * S2) ≤ 192 * (n : Int) * (L ^ 4 * Q5) := by
        calc 16 * (12 * (P * L) ^ 2 * S2) ≤ 192 * (n : Int) * L ^ 4 * Q5 := ht2
          _ = 192 * (n : Int) * (L ^ 4 * Q5) := by grind
      omega
    have hpoly : (3 * (n : Int) ^ 2 + 6 * (n : Int) + 1) ≤ 3 * ((n + 1 : Nat) : Int) ^ 2 := by
      push_cast; rw [pow2_eq_int, pow2_eq_int]; grind
    have hfin := Int.mul_le_mul_of_nonneg_right hpoly (Int.mul_nonneg (by omega : (0 : Int) ≤ 32) hL4Q)
    have hrhs_eq : 3 * ((n + 1 : Nat) : Int) ^ 2 * (32 * (L ^ 4 * Q5)) =
        3 * ((n + 1 : Nat) : Int) ^ 2 * L ^ 4 * (32 * Q5) := by grind
    omega

/-! ### Applying the 4th-moment bound to `lcs` and `diagMax` -/

theorem lip_lcs_split (A B : List (Fin 2)) (i n : Nat) :
    Lip 1 n (fun w => (lcs (A ++ w.take i) (B ++ w.drop i) : Int)) := by
  induction n generalizing A B i with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun s _ => ?_, ?_, ?_⟩
    · cases i with
      | zero =>
        simp only [List.take_zero, List.drop_zero, List.append_nil]
        have h1 : lcs A (B ++ 0 :: s) ≤ lcs A (B ++ 1 :: s) + 1 := by
          rw [lcs_comm A, lcs_comm A]; exact lcs_change_one B s A 0 1
        have h2 : lcs A (B ++ 1 :: s) ≤ lcs A (B ++ 0 :: s) + 1 := by
          rw [lcs_comm A, lcs_comm A]; exact lcs_change_one B s A 1 0
        omega
      | succ i =>
        simp only [List.take_succ_cons, List.drop_succ_cons]
        have h1 := lcs_change_one A (s.take i) (B ++ s.drop i) 0 1
        have h2 := lcs_change_one A (s.take i) (B ++ s.drop i) 1 0
        omega
    · cases i with
      | zero =>
        have h := ih A (B ++ [0]) 0
        simpa only [List.take_zero, List.drop_zero, List.append_nil, List.append_assoc, List.singleton_append] using h
      | succ i =>
        have h := ih (A ++ [0]) B i
        simpa only [List.take_succ_cons, List.drop_succ_cons, List.append_assoc, List.singleton_append] using h
    · cases i with
      | zero =>
        have h := ih A (B ++ [1]) 0
        simpa only [List.take_zero, List.drop_zero, List.append_nil, List.append_assoc, List.singleton_append] using h
      | succ i =>
        have h := ih (A ++ [1]) B i
        simpa only [List.take_succ_cons, List.drop_succ_cons, List.append_assoc, List.singleton_append] using h

private theorem sumStrI_split_join (i j : Nat) (f : List (Fin 2) → Int) :
    sumStrI (i + j) f = sumStrI i (fun a => sumStrI j (fun b => f (a ++ b))) := by
  induction i generalizing f with
  | zero => simp [sumStrI]
  | succ i ih =>
    simp only [Nat.add_right_comm i 1 j, sumStrI, ih, List.cons_append]

private theorem sumStrI_lcs_split (i j : Nat) :
    sumStrI (i + j) (fun w => (lcs (w.take i) (w.drop i) : Int)) = (rectTotal i j : Int) := by
  rw [sumStrI_split_join i j]
  have gen : ∀ (k : Nat) (g : List (Fin 2) → Int) (h : List (Fin 2) → Nat),
      (∀ a, a.length = k → sumStrI j (fun b => g (a ++ b)) = (sumStr 2 j (fun b => h (a ++ b)) : Int)) →
      sumStrI k (fun a => sumStrI j (fun b => g (a ++ b))) =
        (sumStr 2 k (fun a => sumStr 2 j (fun b => h (a ++ b))) : Int) := by
    intro k
    induction k with
    | zero => intro g h H; simpa [sumStrI, sumStr] using H [] rfl
    | succ k ihk =>
      intro g h H
      simp only [sumStrI, sumStr, sumFin_two, List.cons_append]
      have h0 := ihk (fun a => g (0 :: a)) (fun a => h (0 :: a)) fun a ha => by
        simpa [List.cons_append] using H (0 :: a) (by simp [ha])
      have h1 := ihk (fun a => g (1 :: a)) (fun a => h (1 :: a)) fun a ha => by
        simpa [List.cons_append] using H (1 :: a) (by simp [ha])
      rw [h0, h1]
      omega
  unfold rectTotal
  rw [gen i (fun w => (lcs (w.take i) (w.drop i) : Int)) (fun w => lcs (w.take i) (w.drop i))]
  · congr 1
    refine sumStr_congr_len fun a ha => sumStr_congr_len fun b _ => ?_
    rw [← ha, List.take_left, List.drop_left]
  · intro a ha
    rw [← sumStrI_ofNat]

/-- `lcs` 4th-moment over `(X, Y) ∈ {0,1}^n × {0,1}^n` for split `i + j = n`. -/
private theorem lcs_split_pow4 (i j : Nat) :
    16 * sumStrI (i + j) (fun X => sumStrI (i + j) fun Y =>
      ((2 ^ (i + j) : Int) * (lcs (X.take i) (Y.take j) : Int) - (rectTotal i j : Int)) ^ 4) ≤
      3 * ((i + j : Nat) : Int) ^ 2 * (2 ^ (6 * (i + j)) : Int) := by
  let n := i + j
  let g : List (Fin 2) → Int := fun w =>
    ((2 ^ n : Int) * (lcs (w.take i) (w.drop i) : Int) - (rectTotal i j : Int)) ^ 4
  have hsum_f : sumStrI n (fun w => (lcs (w.take i) (w.drop i) : Int)) = (rectTotal i j : Int) :=
    sumStrI_lcs_split i j
  have h4 := sum_pow4_bound n 1 (fun w => (lcs (w.take i) (w.drop i) : Int)) (by omega)
    (by simpa using lip_lcs_split [] [] i n)
  rw [hsum_f] at h4
  have h1pow : (1 : Int) ^ 4 = 1 := rfl
  rw [h1pow, Int.mul_one] at h4
  have hre : sumStrI n (fun X => sumStrI n fun Y =>
      ((2 ^ n : Int) * (lcs (X.take i) (Y.take j) : Int) - (rectTotal i j : Int)) ^ 4) =
      (2 ^ n : Int) * sumStrI n g := by
    have hsplit : ∀ (X : List (Fin 2)), X.length = n →
        sumStrI n (fun Y => ((2 ^ n : Int) * (lcs (X.take i) (Y.take j) : Int) - (rectTotal i j : Int)) ^ 4) =
          (2 ^ i : Int) * sumStrI j fun B =>
            ((2 ^ n : Int) * (lcs (X.take i) B : Int) - (rectTotal i j : Int)) ^ 4 := by
      intro X _
      have hcomm : sumStrI (i + j) (fun Y =>
          ((2 ^ n : Int) * (lcs (X.take i) (Y.take j) : Int) - (rectTotal i j : Int)) ^ 4) =
          sumStrI (j + i) (fun Y =>
          ((2 ^ n : Int) * (lcs (X.take i) (Y.take j) : Int) - (rectTotal i j : Int)) ^ 4) := by
        rw [Nat.add_comm i j]
      rw [show n = i + j from rfl, hcomm, sumStrI_split_join j i]
      have hin : ∀ B : List (Fin 2), B.length = j →
          sumStrI i (fun B' => ((2 ^ n : Int) * (lcs (X.take i) ((B ++ B').take j) : Int) -
            (rectTotal i j : Int)) ^ 4) =
            (2 ^ i : Int) * ((2 ^ n : Int) * (lcs (X.take i) B : Int) - (rectTotal i j : Int)) ^ 4 := by
        intro B hB
        rw [← sumStrI_const i]
        refine sumStrI_congr_len i fun B' _ => ?_
        rw [← hB, List.take_left]
      rw [sumStrI_congr_len j hin, sumStrI_mul_left]
    rw [sumStrI_congr_len n hsplit, sumStrI_mul_left]
    have hXi : sumStrI n (fun X => sumStrI j fun B =>
        ((2 ^ n : Int) * (lcs (X.take i) B : Int) - (rectTotal i j : Int)) ^ 4) =
        (2 ^ j : Int) * sumStrI i (fun A => sumStrI j fun B =>
          ((2 ^ n : Int) * (lcs A B : Int) - (rectTotal i j : Int)) ^ 4) := by
      rw [show n = i + j from rfl, sumStrI_split_join i j]
      have hX : ∀ A : List (Fin 2), A.length = i →
          sumStrI j (fun A' => sumStrI j fun B =>
            ((2 ^ n : Int) * (lcs ((A ++ A').take i) B : Int) - (rectTotal i j : Int)) ^ 4) =
            (2 ^ j : Int) * sumStrI j fun B =>
              ((2 ^ n : Int) * (lcs A B : Int) - (rectTotal i j : Int)) ^ 4 := by
        intro A hA
        rw [← sumStrI_const j]
        refine sumStrI_congr_len j fun A' _ => ?_
        refine sumStrI_congr_len j fun B _ => ?_
        rw [← hA, List.take_left]
      rw [sumStrI_congr_len i hX, sumStrI_mul_left]
    have hg : sumStrI n g = sumStrI i (fun A => sumStrI j fun B =>
        ((2 ^ n : Int) * (lcs A B : Int) - (rectTotal i j : Int)) ^ 4) := by
      rw [show n = i + j from rfl, sumStrI_split_join i j]
      refine sumStrI_congr_len i fun A hA => sumStrI_congr_len j fun B _ => ?_
      dsimp only [g]
      rw [← hA, List.take_left, List.drop_left]
      simp only [n, hA]
    rw [hXi, ← hg]
    have hpow : ((2 ^ i : Nat) : Int) * ((2 ^ j : Nat) : Int) = ((2 ^ n : Nat) : Int) := by
      rw [← Int.natCast_mul, ← Nat.pow_add]
    calc ((2 ^ i : Nat) : Int) * (((2 ^ j : Nat) : Int) * sumStrI n g)
        = (((2 ^ i : Nat) : Int) * ((2 ^ j : Nat) : Int)) * sumStrI n g := by grind
      _ = ((2 ^ n : Nat) : Int) * sumStrI n g := by rw [hpow]
  rw [hre]
  have hmul := Int.mul_le_mul_of_nonneg_left h4 (pow2_nonneg_int n)
  have hp6 : ((2 ^ n : Nat) : Int) * ((2 ^ (5 * n) : Nat) : Int) = ((2 ^ (6 * n) : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Nat.pow_add, show n + 5 * n = 6 * n by omega]
  calc 16 * (((2 ^ n : Nat) : Int) * sumStrI n g)
      = ((2 ^ n : Nat) : Int) * (16 * sumStrI n g) := by grind
    _ ≤ ((2 ^ n : Nat) : Int) * (3 * (n : Int) ^ 2 * ((2 ^ (5 * n) : Nat) : Int)) := hmul
    _ = 3 * (n : Int) ^ 2 * (((2 ^ n : Nat) : Int) * ((2 ^ (5 * n) : Nat) : Int)) := by grind
    _ = 3 * (n : Int) ^ 2 * ((2 ^ (6 * n) : Nat) : Int) := by rw [hp6]

/-- Cauchy–Schwarz on `sumStr 2 m` over `Nat`: `(∑ g)^2 ≤ 2^m * ∑ g^2`. -/
theorem sumStr_sq_le (m : Nat) (g : List (Fin 2) → Nat) :
    sumStr 2 m g ^ 2 ≤ 2 ^ m * sumStr 2 m fun w => g w ^ 2 := by
  induction m generalizing g with
  | zero => simp [sumStr]
  | succ m ih =>
    simp only [sumStr, sumFin_two]
    have h0 := ih fun s => g (0 :: s)
    have h1 := ih fun s => g (1 :: s)
    let a := sumStr 2 m fun s => g (0 :: s)
    let b := sumStr 2 m fun s => g (1 :: s)
    have hab := nat_add_sq_le a b
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    calc (a + b) ^ 2
        ≤ 2 * (a ^ 2 + b ^ 2) := hab
      _ ≤ 2 * (2 ^ m * sumStr 2 m (fun s => g (0 :: s) ^ 2) +
            2 ^ m * sumStr 2 m (fun s => g (1 :: s) ^ 2)) :=
          Nat.mul_le_mul_left 2 (Nat.add_le_add h0 h1)
      _ = 2 * (2 ^ m * (sumStr 2 m (fun s => g (0 :: s) ^ 2) +
            sumStr 2 m (fun s => g (1 :: s) ^ 2))) := by
          simp only [Nat.mul_add]
      _ = 2 ^ (m + 1) * (sumStr 2 m (fun s => g (0 :: s) ^ 2) +
            sumStr 2 m (fun s => g (1 :: s) ^ 2)) := by
          rw [hpow, Nat.mul_assoc]

/-- Second-power Cauchy–Schwarz gives `(∑ g)^4 ≤ 2^(3m) * ∑ g^4`. -/
theorem sumStr_pow4_le (m : Nat) (g : List (Fin 2) → Nat) :
    sumStr 2 m g ^ 4 ≤ 2 ^ (3 * m) * sumStr 2 m fun w => g w ^ 4 := by
  have h1 := sumStr_sq_le m g
  have h1sq : (sumStr 2 m g ^ 2) ^ 2 ≤ (2 ^ m * sumStr 2 m fun w => g w ^ 2) ^ 2 :=
    Nat.pow_le_pow_left h1 2
  have h2 := sumStr_sq_le m (fun w => g w ^ 2)
  have h2m : (2 ^ m) ^ 2 * (sumStr 2 m fun w => g w ^ 2) ^ 2 ≤
      (2 ^ m) ^ 2 * (2 ^ m * sumStr 2 m fun w => (g w ^ 2) ^ 2) :=
    Nat.mul_le_mul_left _ h2
  have e4 : ∀ x : Nat, (x ^ 2) ^ 2 = x ^ 4 := fun x => by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have e3m : (2 ^ m) ^ 2 * 2 ^ m = 2 ^ (3 * m) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, show m * 2 + m = 3 * m by omega]
  rw [e4] at h1sq
  simp only [e4] at h2m
  rw [Nat.mul_pow] at h1sq
  have htr := Nat.le_trans h1sq h2m
  rw [← Nat.mul_assoc, e3m] at htr
  exact htr

/-- Cauchy–Schwarz twice on pairs `(X, Y) ∈ {0,1}^n × {0,1}^n`: `(∑ h)^4 ≤ 2^(6n) * ∑ h^4`. -/
theorem sumStr_pair_pow4_le (n : Nat) (h : List (Fin 2) → List (Fin 2) → Nat) :
    (sumStr 2 n fun X => sumStr 2 n fun Y => h X Y) ^ 4 ≤
      2 ^ (6 * n) * (sumStr 2 n fun X => sumStr 2 n fun Y => h X Y ^ 4) := by
  have h1 := sumStr_pow4_le (2 * n) fun w => h (w.take n) (w.drop n)
  have e1 : (sumStr 2 (2 * n) fun w => h (w.take n) (w.drop n)) =
      sumStr 2 n fun X => sumStr 2 n fun Y => h X Y := by
    rw [show 2 * n = n + n by omega, sumStr_append n n]
    refine sumStr_congr_len fun X hX => sumStr_congr_len fun Y _ => ?_
    rw [← hX, List.take_left, List.drop_left]
  have e2 : (sumStr 2 (2 * n) fun w => h (w.take n) (w.drop n) ^ 4) =
      sumStr 2 n fun X => sumStr 2 n fun Y => h X Y ^ 4 := by
    rw [show 2 * n = n + n by omega, sumStr_append n n]
    refine sumStr_congr_len fun X hX => sumStr_congr_len fun Y _ => ?_
    rw [← hX, List.take_left, List.drop_left]
  rw [e1, e2, show 3 * (2 * n) = 6 * n by omega] at h1
  exact h1

/-- Total of `diagMax n` over all pairs of binary strings of length `n`. -/
def diagTotal (n : Nat) : Nat :=
  sumStr 2 n fun X => sumStr 2 n fun Y => diagMax n fun i j => lcs (X.take i) (Y.take j)

/-- `diagTotal n` matches the `m`-letter sum from `RowCert.lower` when `m ≥ n`. -/
theorem sumStr_diagMax_eq {n m : Nat} (hm : n ≤ m) :
    (sumStr 2 m fun X => sumStr 2 m fun Y => diagMax n fun i j => lcs (X.take i) (Y.take j)) =
      2 ^ (2 * (m - n)) * diagTotal n := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have htake : ∀ (X X' Y Y' : List (Fin 2)), X.length = n → Y.length = n →
      diagMax n (fun i j => lcs ((X ++ X').take i) ((Y ++ Y').take j)) =
        diagMax n (fun i j => lcs (X.take i) (Y.take j)) := by
    intro X X' Y Y' hX hY
    apply Nat.le_antisymm
    · refine diagMax_le fun i j hij => ?_
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      exact le_diagMax (f := fun i j => lcs (X.take i) (Y.take j)) hij
    · refine diagMax_le fun i j hij => ?_
      have := le_diagMax (f := fun i j => lcs ((X ++ X').take i) ((Y ++ Y').take j)) hij
      rwa [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at this
  rw [sumStr_append n k]
  have h1 : ∀ X : List (Fin 2), X.length = n →
      (sumStr 2 k fun X' => sumStr 2 (n + k) fun Y => diagMax n fun i j => lcs ((X ++ X').take i) (Y.take j)) =
        2 ^ (2 * k) * (sumStr 2 n fun Y => diagMax n fun i j => lcs (X.take i) (Y.take j)) := by
    intro X hX
    have h2 : ∀ X', (sumStr 2 (n + k) fun Y => diagMax n fun i j => lcs ((X ++ X').take i) (Y.take j)) =
        2 ^ k * (sumStr 2 n fun Y => diagMax n fun i j => lcs (X.take i) (Y.take j)) := by
      intro X'
      rw [sumStr_append n k]
      have h3 : ∀ Y : List (Fin 2), Y.length = n →
          (sumStr 2 k fun Y' => diagMax n fun i j => lcs ((X ++ X').take i) ((Y ++ Y').take j)) =
            2 ^ k * diagMax n fun i j => lcs (X.take i) (Y.take j) := by
        intro Y hY
        rw [← sumStr_const 2 k]
        exact sumStr_congr_len fun Y' _ => htake X X' Y Y' hX hY
      rw [sumStr_congr_len h3, sumStr_mul_left]
    have hc := sumStr_congr_len (k := 2) (n := k) (f := fun X' => sumStr 2 (n + k) fun Y =>
        diagMax n fun i j => lcs ((X ++ X').take i) (Y.take j))
      (g := fun _ => 2 ^ k * (sumStr 2 n fun Y => diagMax n fun i j => lcs (X.take i) (Y.take j)))
      (fun X' _ => h2 X')
    rw [hc, sumStr_const 2 k, show 2 * k = k + k by omega, Nat.pow_add, Nat.mul_assoc]
  rw [sumStr_congr_len h1, sumStr_mul_left]
  rfl

private theorem sumStrI_sumStr_pair (n : Nat) (f : List (Fin 2) → List (Fin 2) → Nat) :
    sumStrI n (fun X => sumStrI n fun Y => (f X Y : Int)) =
      ((sumStr 2 n fun X => sumStr 2 n fun Y => f X Y) : Int) := by
  have h1 : ∀ X, sumStrI n (fun Y => (f X Y : Int)) = (sumStr 2 n fun Y => f X Y : Int) :=
    fun X => sumStrI_ofNat n (f X)
  have h2 : (fun X => sumStrI n fun Y => (f X Y : Int)) = (fun X => (sumStr 2 n fun Y => f X Y : Int)) :=
    funext h1
  rw [h2, sumStrI_ofNat]

private theorem sumStrI_pair_le (n : Nat) {f g : List (Fin 2) → List (Fin 2) → Int}
    (h : ∀ X Y, X.length = n → Y.length = n → f X Y ≤ g X Y) :
    sumStrI n (fun X => sumStrI n fun Y => f X Y) ≤ sumStrI n (fun X => sumStrI n fun Y => g X Y) :=
  sumStrI_le n fun X hX => sumStrI_le n fun Y hY => h X Y hX hY

private theorem sumStrI_pair_add (n : Nat) (f g : List (Fin 2) → List (Fin 2) → Int) :
    sumStrI n (fun X => sumStrI n fun Y => f X Y + g X Y) =
      sumStrI n (fun X => sumStrI n fun Y => f X Y) +
      sumStrI n (fun X => sumStrI n fun Y => g X Y) := by
  have h1 : (fun X => sumStrI n fun Y => f X Y + g X Y) =
      (fun X => sumStrI n (f X) + sumStrI n (g X)) := funext fun X => sumStrI_add n (f X) (g X)
  rw [h1, sumStrI_add]

/-- **Purely rational fourth-moment bound on `diagTotal n - E[L_n]/2`**:
`(2 * diagTotal n - total 2 n)^4 ≤ 3 * n^3 * 2^(8n)` whenever `total 2 n ≤ 2 * diagTotal n`. -/
theorem diagTotal_fourth_bound (n : Nat) (hle : total 2 n ≤ 2 * diagTotal n) :
    (2 * diagTotal n - total 2 n) ^ 4 ≤ 3 * n ^ 3 * 2 ^ (8 * n) := by
  cases n with
  | zero =>
    have h1 : diagTotal 0 = 0 := by simp [diagTotal, sumStr, diagMax, dmaxAux]
    have h2 : total 2 0 = 0 := by simp [total, sumStr]
    rw [h1, h2]; simp
  | succ n' =>
    let n := n' + 1
    let μ := total 2 n
    let gap (X Y : List (Fin 2)) : Nat :=
      (2 ^ (2 * n + 1) * diagMax n fun i j => lcs (X.take i) (Y.take j)) - μ
    have hsum_gap : 2 ^ (2 * n) * (2 * diagTotal n - μ) ≤
        sumStr 2 n fun X => sumStr 2 n fun Y => gap X Y := by
      have key : sumStr 2 n (fun X => sumStr 2 n fun Y =>
          (2 ^ (2 * n + 1) * diagMax n fun i j => lcs (X.take i) (Y.take j))) ≤
          sumStr 2 n (fun X => sumStr 2 n fun Y => gap X Y + μ) := by
        refine sumStr_le n fun X => sumStr_le n fun Y => ?_
        dsimp only [gap]; omega
      have hlhs : (sumStr 2 n fun X => sumStr 2 n fun Y =>
          2 ^ (2 * n + 1) * diagMax n fun i j => lcs (X.take i) (Y.take j)) =
          2 ^ (2 * n) * (2 * diagTotal n) := by
        have hY : (fun X : List (Fin 2) => sumStr 2 n fun Y =>
            2 ^ (2 * n + 1) * diagMax n fun i j => lcs (X.take i) (Y.take j)) =
            (fun X : List (Fin 2) => 2 ^ (2 * n + 1) * sumStr 2 n fun Y =>
              diagMax n fun i j => lcs (X.take i) (Y.take j)) := by
          funext X; exact sumStr_mul_left n (2 ^ (2 * n + 1)) _
        rw [hY, sumStr_mul_left]
        unfold diagTotal
        rw [Nat.pow_succ]; ac_rfl
      have hrhs : (sumStr 2 n fun X => sumStr 2 n fun Y => gap X Y + μ) =
          (sumStr 2 n fun X => sumStr 2 n fun Y => gap X Y) + 2 ^ (2 * n) * μ := by
        have hY : (fun X : List (Fin 2) => sumStr 2 n fun Y => gap X Y + μ) =
            (fun X : List (Fin 2) => (sumStr 2 n fun Y => gap X Y) + 2 ^ n * μ) := by
          funext X; rw [sumStr_add, sumStr_const]
        have hp2 : 2 ^ n * (2 ^ n * μ) = 2 ^ (2 * n) * μ := by
          rw [← Nat.mul_assoc, ← Nat.pow_add, show n + n = 2 * n by omega]
        rw [hY, sumStr_add, sumStr_const, hp2]
      rw [hlhs, hrhs] at key
      rw [Nat.mul_sub_left_distrib]
      omega
    let term (i : Nat) (X Y : List (Fin 2)) : Int :=
      ((2 ^ (4 * n + 4) : Nat) : Int) *
        (((2 ^ n : Nat) : Int) * (lcs (X.take i) (Y.take (n - i)) : Int) - (rectTotal i (n - i) : Int)) ^ 4
    have hterm_nn : ∀ i X Y, 0 ≤ term i X Y := fun i X Y =>
      Int.mul_nonneg (pow2_nonneg_int _) (pow_four_nonneg_int _)
    have hsum_range_nn : ∀ m X Y, 0 ≤ ((List.range m).map (fun k => term (k + 1) X Y)).sum := by
      intro m X Y
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
        exact Int.add_nonneg ih (hterm_nn _ _ _)
    have hpt : ∀ X Y : List (Fin 2), ((gap X Y : Int) ^ 4) ≤
        ((List.range (n - 1)).map (fun k => term (k + 1) X Y)).sum := by
      intro X Y
      by_cases hg : gap X Y = 0
      · simp only [hg, Int.natCast_zero]
        have hz : ((0 : Int) ^ 4) = 0 := rfl
        rw [hz]; exact hsum_range_nn (n - 1) X Y
      · have hpos : μ < 2 ^ (2 * n + 1) * diagMax n fun i j => lcs (X.take i) (Y.take j) := by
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
            rw [hmax, Nat.mul_zero] at hpos
            omega
          · omega
        have hi_lt : i < n := by
          by_cases hin : i = n
          · subst hin
            simp only [Nat.sub_self, List.take_zero, lcs_nil_right, Nat.le_zero] at hmax
            rw [hmax, Nat.mul_zero] at hpos
            omega
          · have : i ≤ n := by omega
            omega
        have hgap_le : (gap X Y : Int) ≤
            ((2 ^ (n + 1) : Nat) : Int) *
              (((2 ^ n : Nat) : Int) * (lcs (X.take i) (Y.take (n - i)) : Int) - (rectTotal i (n - i) : Int)) := by
          have hrect := two_mul_rectTotal_le i (n - i)
          rw [show i + (n - i) = n by omega] at hrect
          have hgap_nat : gap X Y ≤ 2 ^ (2 * n + 1) * lcs (X.take i) (Y.take (n - i)) - μ := by
            dsimp only [gap]
            have := Nat.mul_le_mul_left (2 ^ (2 * n + 1)) hmax
            omega
          have hp_eq : ((2 ^ (n + 1) : Nat) : Int) * ((2 ^ n : Nat) : Int) = ((2 ^ (2 * n + 1) : Nat) : Int) := by
            rw [← Int.natCast_mul, ← Nat.pow_add, show n + 1 + n = 2 * n + 1 by omega]
          have hp_eq2 : ((2 ^ (n + 1) : Nat) : Int) * (rectTotal i (n - i) : Int) ≤ (μ : Int) := by
            have : 2 * 2 ^ n * rectTotal i (n - i) ≤ μ := hrect
            have e2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
            rw [e2]; exact Int.ofNat_le.mpr this
          have hcast : (gap X Y : Int) ≤ ((2 ^ (2 * n + 1) : Nat) : Int) * (lcs (X.take i) (Y.take (n - i)) : Int) - (μ : Int) := by
            have := Int.ofNat_le.mpr hgap_nat
            omega
          calc (gap X Y : Int)
              ≤ ((2 ^ (2 * n + 1) : Nat) : Int) * (lcs (X.take i) (Y.take (n - i)) : Int) - (μ : Int) := hcast
            _ ≤ ((2 ^ (2 * n + 1) : Nat) : Int) * (lcs (X.take i) (Y.take (n - i)) : Int) -
                  ((2 ^ (n + 1) : Nat) : Int) * (rectTotal i (n - i) : Int) := by omega
            _ = ((2 ^ (n + 1) : Nat) : Int) *
                  (((2 ^ n : Nat) : Int) * (lcs (X.take i) (Y.take (n - i)) : Int) - (rectTotal i (n - i) : Int)) := by
                rw [← hp_eq]; grind
        have hgap4 : (gap X Y : Int) ^ 4 ≤ term i X Y := by
          have h1 := sq_le_sq_of_nonneg (Int.natCast_nonneg _) hgap_le
          have h2 := sq_le_sq_of_nonneg (pow_two_nonneg_int _) h1
          have e4 : ∀ z : Int, (z ^ 2) ^ 2 = z ^ 4 := fun z => by
            rw [pow4_eq_int, pow2_eq_int, pow2_eq_int]
          have e2p : ((2 ^ (n + 1) : Nat) : Int) ^ 4 = ((2 ^ (4 * n + 4) : Nat) : Int) := by
            have : (2 ^ (n + 1)) ^ 4 = 2 ^ (4 * n + 4) := by
              rw [← Nat.pow_mul, show (n + 1) * 4 = 4 * n + 4 by omega]
            rw [← Int.natCast_pow, this]
          rw [e4, e4] at h2
          have emul : (((2 ^ (n + 1) : Nat) : Int) *
              (((2 ^ n : Nat) : Int) * (lcs (X.take i) (Y.take (n - i)) : Int) - (rectTotal i (n - i) : Int))) ^ 4 =
              term i X Y := by
            dsimp only [term]
            rw [← e2p, pow4_eq_int, pow4_eq_int, pow4_eq_int]; grind
          rw [emul] at h2
          exact h2
        have hmem : term i X Y ≤ ((List.range (n - 1)).map (fun k => term (k + 1) X Y)).sum := by
          have hk : i - 1 < n - 1 := by omega
          have heq : (i - 1) + 1 = i := by omega
          have gen_mem : ∀ m k, k < m → term (k + 1) X Y ≤ ((List.range m).map (fun r => term (r + 1) X Y)).sum := by
            intro m
            induction m with
            | zero => intro k hk; omega
            | succ m ihm =>
              intro k hk
              rw [List.range_succ, List.map_append, List.sum_append]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
              · have := ihm k hk'
                have hnn := hterm_nn (m + 1) X Y
                omega
              · have hnn := hsum_range_nn k X Y
                omega
          rw [← heq]
          exact gen_mem (n - 1) (i - 1) hk
        omega
    have hsum_gap4 : (sumStrI n fun X => sumStrI n fun Y => (gap X Y : Int) ^ 4) ≤
        3 * ((n - 1 : Nat) : Int) * (n : Int) ^ 2 * ((2 ^ (10 * n) : Nat) : Int) := by
      have h1 := sumStrI_pair_le n (f := fun X Y => (gap X Y : Int) ^ 4)
        (g := fun X Y => ((List.range (n - 1)).map (fun k => term (k + 1) X Y)).sum)
        fun X Y _ _ => hpt X Y
      have hswap : ∀ m : Nat,
          sumStrI n (fun X => sumStrI n fun Y => ((List.range m).map (fun k => term (k + 1) X Y)).sum) =
          ((List.range m).map (fun k => sumStrI n fun X => sumStrI n fun Y => term (k + 1) X Y)).sum := by
        intro m
        induction m with
        | zero =>
          simp only [List.range_zero, List.map_nil, List.sum_nil]
          have z1 : ∀ X : List (Fin 2), sumStrI n (fun _ => (0 : Int)) = 0 := fun _ => by rw [sumStrI_const]; omega
          rw [sumStrI_congr_len n (fun X _ => z1 X), sumStrI_const]; omega
        | succ m ihm =>
          simp only [List.range_succ, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
          rw [sumStrI_pair_add, ihm]
      rw [hswap] at h1
      have hterm_bd : ∀ k, k < n - 1 →
          (sumStrI n fun X => sumStrI n fun Y => term (k + 1) X Y) ≤
            3 * (n : Int) ^ 2 * ((2 ^ (10 * n) : Nat) : Int) := by
        intro k hk
        have hre : (sumStrI n fun X => sumStrI n fun Y => term (k + 1) X Y) =
            ((2 ^ (4 * n + 4) : Nat) : Int) * sumStrI n fun X => sumStrI n fun Y =>
              (((2 ^ n : Nat) : Int) * (lcs (X.take (k + 1)) (Y.take (n - (k + 1))) : Int) -
                (rectTotal (k + 1) (n - (k + 1)) : Int)) ^ 4 := by
          have hY : (fun X => sumStrI n fun Y => term (k + 1) X Y) =
              (fun X => ((2 ^ (4 * n + 4) : Nat) : Int) * sumStrI n fun Y =>
                (((2 ^ n : Nat) : Int) * (lcs (X.take (k + 1)) (Y.take (n - (k + 1))) : Int) -
                  (rectTotal (k + 1) (n - (k + 1)) : Int)) ^ 4) := by
            funext X; exact sumStrI_mul_left n _ _
          rw [hY, sumStrI_mul_left]
        rw [hre]
        have hsplit := lcs_split_pow4 (k + 1) (n - (k + 1))
        have hkn : k + 1 + (n - (k + 1)) = n := by omega
        rw [hkn] at hsplit
        have e16 : ((2 ^ (4 * n + 4) : Nat) : Int) = ((2 ^ (4 * n) : Nat) : Int) * 16 := by
          rw [Nat.pow_add]; push_cast; omega
        have e10 : ((2 ^ (4 * n) : Nat) : Int) * ((2 ^ (6 * n) : Nat) : Int) = ((2 ^ (10 * n) : Nat) : Int) := by
          rw [← Int.natCast_mul, ← Nat.pow_add, show 4 * n + 6 * n = 10 * n by omega]
        have hmul := Int.mul_le_mul_of_nonneg_left hsplit (pow2_nonneg_int (4 * n))
        calc ((2 ^ (4 * n + 4) : Nat) : Int) * sumStrI n (fun X => sumStrI n fun Y =>
              (((2 ^ n : Nat) : Int) * (lcs (X.take (k + 1)) (Y.take (n - (k + 1))) : Int) -
                (rectTotal (k + 1) (n - (k + 1)) : Int)) ^ 4)
            = ((2 ^ (4 * n) : Nat) : Int) * (16 * sumStrI n (fun X => sumStrI n fun Y =>
                (((2 ^ n : Nat) : Int) * (lcs (X.take (k + 1)) (Y.take (n - (k + 1))) : Int) -
                  (rectTotal (k + 1) (n - (k + 1)) : Int)) ^ 4)) := by rw [e16]; grind
          _ ≤ ((2 ^ (4 * n) : Nat) : Int) * (3 * (n : Int) ^ 2 * ((2 ^ (6 * n) : Nat) : Int)) := hmul
          _ = 3 * (n : Int) ^ 2 * (((2 ^ (4 * n) : Nat) : Int) * ((2 ^ (6 * n) : Nat) : Int)) := by grind
          _ = 3 * (n : Int) ^ 2 * ((2 ^ (10 * n) : Nat) : Int) := by rw [e10]
      have hlist_bd : ∀ m, m ≤ n - 1 →
          ((List.range m).map (fun k => sumStrI n fun X => sumStrI n fun Y => term (k + 1) X Y)).sum ≤
            (m : Int) * (3 * (n : Int) ^ 2 * ((2 ^ (10 * n) : Nat) : Int)) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          rw [List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
          have h1' := ihm (by omega)
          have h2' := hterm_bd m (by omega)
          have hQ10 : 0 ≤ ((2 ^ (10 * n) : Nat) : Int) := pow2_nonneg_int _
          generalize ((2 ^ (10 * n) : Nat) : Int) = Q10 at h1' h2' ⊢
          push_cast; grind
      have hbd := hlist_bd (n - 1) (Nat.le_refl _)
      have heq_mul : ((n - 1 : Nat) : Int) * (3 * (n : Int) ^ 2 * ((2 ^ (10 * n) : Nat) : Int)) =
          3 * ((n - 1 : Nat) : Int) * (n : Int) ^ 2 * ((2 ^ (10 * n) : Nat) : Int) := by grind
      rw [← heq_mul]
      exact Int.le_trans h1 hbd
    have hcs := sumStr_pair_pow4_le n gap
    have hpow_cs : (2 ^ (2 * n) * (2 * diagTotal n - μ)) ^ 4 ≤
        (sumStr 2 n fun X => sumStr 2 n fun Y => gap X Y) ^ 4 :=
      Nat.pow_le_pow_left hsum_gap 4
    have hsum_nat : (sumStr 2 n fun X => sumStr 2 n fun Y => gap X Y ^ 4) ≤
        3 * (n - 1) * n ^ 2 * 2 ^ (10 * n) := by
      have hc : ((sumStr 2 n fun X => sumStr 2 n fun Y => gap X Y ^ 4) : Int) =
          sumStrI n fun X => sumStrI n fun Y => (gap X Y : Int) ^ 4 := by
        rw [← sumStrI_sumStr_pair n (fun X Y => gap X Y ^ 4)]
        refine sumStrI_congr_len n fun X _ => sumStrI_congr_len n fun Y _ => ?_
        push_cast; rfl
      have hle_int : ((sumStr 2 n fun X => sumStr 2 n fun Y => gap X Y ^ 4) : Int) ≤
          ((3 * (n - 1) * n ^ 2 * 2 ^ (10 * n) : Nat) : Int) := by
        rw [hc]; push_cast; exact hsum_gap4
      exact Int.ofNat_le.mp hle_int
    have hchain := Nat.le_trans hpow_cs (Nat.le_trans hcs (Nat.mul_le_mul_left _ hsum_nat))
    rw [Nat.mul_pow, ← Nat.pow_mul, show 2 * n * 4 = 8 * n by omega] at hchain
    have hrhs : 2 ^ (6 * n) * (3 * (n - 1) * n ^ 2 * 2 ^ (10 * n)) ≤
        2 ^ (8 * n) * (3 * n ^ 3 * 2 ^ (8 * n)) := by
      have hp : 2 ^ (6 * n) * 2 ^ (10 * n) = 2 ^ (8 * n) * 2 ^ (8 * n) := by
        rw [← Nat.pow_add, ← Nat.pow_add, show 6 * n + 10 * n = 8 * n + 8 * n by omega]
      have hn1 : (n - 1) * n ^ 2 ≤ n ^ 3 := by
        rw [show n ^ 3 = n * n ^ 2 by rw [Nat.pow_succ, Nat.mul_comm]]
        exact Nat.mul_le_mul_right _ (by omega)
      calc 2 ^ (6 * n) * (3 * (n - 1) * n ^ 2 * 2 ^ (10 * n))
          = (3 * ((n - 1) * n ^ 2)) * (2 ^ (6 * n) * 2 ^ (10 * n)) := by ac_rfl
        _ ≤ (3 * n ^ 3) * (2 ^ (8 * n) * 2 ^ (8 * n)) := by
            rw [hp]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hn1)
        _ = 2 ^ (8 * n) * (3 * n ^ 3 * 2 ^ (8 * n)) := by ac_rfl
    have hfin := Nat.le_trans hchain hrhs
    exact Nat.le_of_mul_le_mul_left hfin (Nat.pow_pos (by omega : 0 < 2))

/-! ### Superadditivity amplification and the rational rate theorem -/

private theorem total_mul_ge (n k : Nat) :
    k * 2 ^ (2 * k * n) * total 2 n ≤ 2 ^ (2 * n) * total 2 (k * n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsup := total_superadditive 2 (k * n) n
    rw [show k * n + n = (k + 1) * n by rw [Nat.succ_mul]] at hsup
    have hp1 : 2 ^ (2 * (k + 1) * n) = 2 ^ (2 * k * n) * 2 ^ (2 * n) := by
      rw [← Nat.pow_add]
      congr 1
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
    have hp2 : 2 ^ (2 * (k * n)) = 2 ^ (2 * k * n) := by rw [Nat.mul_assoc]
    have h1 := Nat.mul_le_mul_left (2 ^ (2 * n)) ih
    have h2 := Nat.mul_le_mul_left (2 ^ (2 * n)) hsup
    rw [Nat.mul_add] at h2
    have hcomb : k * 2 ^ (2 * (k + 1) * n) * total 2 n + 2 ^ (2 * n) * (2 ^ (2 * k * n) * total 2 n) ≤
        2 ^ (2 * n) * total 2 ((k + 1) * n) := by
      rw [hp1]
      calc k * (2 ^ (2 * k * n) * 2 ^ (2 * n)) * total 2 n + 2 ^ (2 * n) * (2 ^ (2 * k * n) * total 2 n)
          = 2 ^ (2 * n) * (k * 2 ^ (2 * k * n) * total 2 n) + 2 ^ (2 * n) * (2 ^ (2 * k * n) * total 2 n) := by ac_rfl
        _ ≤ 2 ^ (2 * n) * (2 ^ (2 * n) * total 2 (k * n)) + 2 ^ (2 * n) * (2 ^ (2 * k * n) * total 2 n) := by
            exact Nat.add_le_add_right h1 _
        _ = 2 ^ (2 * n) * (2 ^ (2 * n) * total 2 (k * n)) + 2 ^ (2 * n) * (2 ^ (2 * (k * n)) * total 2 n) := by
            rw [hp2]
        _ ≤ 2 ^ (2 * n) * total 2 ((k + 1) * n) := h2
    have hlhs : (k + 1) * 2 ^ (2 * (k + 1) * n) * total 2 n =
        k * 2 ^ (2 * (k + 1) * n) * total 2 n + 2 ^ (2 * n) * (2 ^ (2 * k * n) * total 2 n) := by
      rw [hp1, Nat.succ_mul, Nat.add_mul]
      ac_rfl
    rw [hlhs]
    exact hcomb

private theorem total_mono_add (a r : Nat) : 2 ^ (2 * r) * total 2 a ≤ total 2 (a + r) := by
  have h := total_superadditive 2 a r
  omega

private theorem pow4_mono_lt {a b : Nat} (h : a ^ 4 ≤ b ^ 4) : a ≤ b := by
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

/-- Generic asymptotic lower bound: any diagonal total bound of the form
`2 ^ (2 * n) * (R * n) ≤ S * diagTotal n + 2 ^ (2 * n) * C` lifts via the 4th-moment bridge
to `p * 2 ^ (2 * m) * m ≤ q * total 2 m` (`E[L_m] / m ≥ p / q`) for every rational `p / q < 2 * R / S`. -/
theorem asymptotic_total_lower_of_diag_bound {S R C : Nat} (hS : 0 < S)
    (hdiag_fn : ∀ n, 2 ^ (2 * n) * (R * n) ≤ S * diagTotal n + 2 ^ (2 * n) * C)
    {p q : Nat} (hq : 0 < q) (hlt : p * S < 2 * R * q) :
    ∃ N, ∀ m, N ≤ m → p * 2 ^ (2 * m) * m ≤ q * total 2 m := by
  let P' := 2 * p * S + 1
  let Q' := 2 * q * S
  have hQ' : 0 < Q' := Nat.mul_pos (Nat.mul_pos (by omega) hq) hS
  have hgap : P' * S < 2 * R * Q' := by
    dsimp only [P', Q']
    have : p * S + 1 ≤ 2 * R * q := hlt
    have hmul := Nat.mul_le_mul_right (2 * S) this
    grind
  let A := 2 * C * Q' + 1
  let B := 3 * S ^ 4 * Q' ^ 4
  let half := A + 8 * B + 1
  let n := 2 * half
  have hn_pos : 0 < n := by omega
  have hdiag : 2 ^ (2 * n) * (R * n) ≤ S * diagTotal n + 2 ^ (2 * n) * C := hdiag_fn n
  have hn_good : P' * 2 ^ (2 * n) * n ≤ Q' * total 2 n := by
    have h2diag : 2 * R * 2 ^ (2 * n) * n ≤ S * (2 * diagTotal n) + 2 * C * 2 ^ (2 * n) := by
      have := Nat.mul_le_mul_left 2 hdiag
      grind
    have hbridge : Q' * S * (2 * diagTotal n) ≤ Q' * S * total 2 n + half * 2 ^ (2 * n) := by
      cases Nat.le_total (2 * diagTotal n) (total 2 n) with
      | inl hle =>
        have := Nat.mul_le_mul_left (Q' * S) hle
        omega
      | inr hge =>
        have h4 := diagTotal_fourth_bound n hge
        have hdiff4 : (Q' * S * (2 * diagTotal n - total 2 n)) ^ 4 ≤ B * n ^ 3 * 2 ^ (8 * n) := by
          rw [Nat.mul_pow, Nat.mul_pow]
          have hB : Q' ^ 4 * S ^ 4 * 3 = B := by dsimp only [B]; ac_rfl
          calc Q' ^ 4 * S ^ 4 * (2 * diagTotal n - total 2 n) ^ 4
              ≤ Q' ^ 4 * S ^ 4 * (3 * n ^ 3 * 2 ^ (8 * n)) := Nat.mul_le_mul_left _ h4
            _ = (Q' ^ 4 * S ^ 4 * 3) * n ^ 3 * 2 ^ (8 * n) := by ac_rfl
            _ = B * n ^ 3 * 2 ^ (8 * n) := by rw [hB]
        have hpow_cmp : B * n ^ 3 * 2 ^ (8 * n) ≤ (half * 2 ^ (2 * n)) ^ 4 := by
          have hp4 : (half * 2 ^ (2 * n)) ^ 4 = half ^ 4 * 2 ^ (8 * n) := by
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
        have h1le := pow4_mono_lt (Nat.le_trans hdiff4 hpow_cmp)
        rw [Nat.mul_sub_left_distrib] at h1le
        have hQS := Nat.mul_le_mul_left (Q' * S) hge
        omega
    have hQ'2 := Nat.mul_le_mul_left Q' h2diag
    rw [Nat.mul_add] at hQ'2
    have hcomb : Q' * (2 * R * 2 ^ (2 * n) * n) ≤
        Q' * S * total 2 n + half * 2 ^ (2 * n) + Q' * (2 * C * 2 ^ (2 * n)) := by
      have eQS : Q' * (S * (2 * diagTotal n)) = Q' * S * (2 * diagTotal n) := by ac_rfl
      omega
    have hA_le : 2 * C * Q' + half ≤ n := by dsimp only [n, half, A]; omega
    have hgap1 : P' * S + 1 ≤ 2 * R * Q' := hgap
    have hleft : P' * S * 2 ^ (2 * n) * n + 2 ^ (2 * n) * n ≤ Q' * (2 * R * 2 ^ (2 * n) * n) := by
      have hmul := Nat.mul_le_mul_right (2 ^ (2 * n) * n) hgap1
      rw [Nat.add_mul, Nat.one_mul] at hmul
      calc P' * S * 2 ^ (2 * n) * n + 2 ^ (2 * n) * n
          = (P' * S) * (2 ^ (2 * n) * n) + 2 ^ (2 * n) * n := by ac_rfl
        _ ≤ (2 * R * Q') * (2 ^ (2 * n) * n) := hmul
        _ = Q' * (2 * R * 2 ^ (2 * n) * n) := by ac_rfl
    have hright : half * 2 ^ (2 * n) + Q' * (2 * C * 2 ^ (2 * n)) ≤ 2 ^ (2 * n) * n := by
      calc half * 2 ^ (2 * n) + Q' * (2 * C * 2 ^ (2 * n))
          = (2 * C * Q' + half) * 2 ^ (2 * n) := by grind
        _ ≤ n * 2 ^ (2 * n) := Nat.mul_le_mul_right _ hA_le
        _ = 2 ^ (2 * n) * n := by ac_rfl
    have hS_cancel : S * (P' * 2 ^ (2 * n) * n) ≤ S * (Q' * total 2 n) := by
      have e1 : P' * S * 2 ^ (2 * n) * n = S * (P' * 2 ^ (2 * n) * n) := by ac_rfl
      have e2 : Q' * S * total 2 n = S * (Q' * total 2 n) := by ac_rfl
      omega
    exact Nat.le_of_mul_le_mul_left hS_cancel hS
  refine ⟨(2 * S * p + 1) * n, fun m hm => ?_⟩
  let k := m / n
  let r := m % n
  have hmr : m = k * n + r := by
    have := Nat.div_add_mod m n
    rw [Nat.mul_comm] at this
    exact this.symm
  have hr_lt : r < n := Nat.mod_lt m hn_pos
  have hk_ge : 2 * S * p + 1 ≤ k := by
    have : (2 * S * p + 1) * n ≤ m := hm
    have := Nat.div_le_div_right (c := n) this
    rwa [Nat.mul_div_cancel _ hn_pos] at this
  have hmul_tot := total_mul_ge n k
  have hmono_tot := total_mono_add (k * n) r
  have hp_m : 2 ^ (2 * m) = 2 ^ (2 * k * n) * 2 ^ (2 * r) := by
    rw [hmr, Nat.mul_add, Nat.pow_add, Nat.mul_assoc]
  have htotal_m : k * 2 ^ (2 * m) * total 2 n ≤ 2 ^ (2 * n) * total 2 m := by
    calc k * 2 ^ (2 * m) * total 2 n
        = 2 ^ (2 * r) * (k * 2 ^ (2 * k * n) * total 2 n) := by rw [hp_m]; ac_rfl
      _ ≤ 2 ^ (2 * r) * (2 ^ (2 * n) * total 2 (k * n)) := Nat.mul_le_mul_left _ hmul_tot
      _ = 2 ^ (2 * n) * (2 ^ (2 * r) * total 2 (k * n)) := by ac_rfl
      _ ≤ 2 ^ (2 * n) * total 2 (k * n + r) := Nat.mul_le_mul_left _ hmono_tot
      _ = 2 ^ (2 * n) * total 2 m := by rw [← hmr]
  have h1 : Q' * (k * 2 ^ (2 * m) * total 2 n) ≤ Q' * (2 ^ (2 * n) * total 2 m) :=
    Nat.mul_le_mul_left Q' htotal_m
  have h2 : k * 2 ^ (2 * m) * (P' * 2 ^ (2 * n) * n) ≤ k * 2 ^ (2 * m) * (Q' * total 2 n) :=
    Nat.mul_le_mul_left _ hn_good
  have h3 : 2 ^ (2 * n) * (k * P' * 2 ^ (2 * m) * n) ≤ 2 ^ (2 * n) * (Q' * total 2 m) := by
    calc 2 ^ (2 * n) * (k * P' * 2 ^ (2 * m) * n)
        = k * 2 ^ (2 * m) * (P' * 2 ^ (2 * n) * n) := by ac_rfl
      _ ≤ k * 2 ^ (2 * m) * (Q' * total 2 n) := h2
      _ = Q' * (k * 2 ^ (2 * m) * total 2 n) := by ac_rfl
      _ ≤ Q' * (2 ^ (2 * n) * total 2 m) := h1
      _ = 2 ^ (2 * n) * (Q' * total 2 m) := by ac_rfl
  have h4 := Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by omega : 0 < 2))
  have hkn_cmp : 2 * S * p * m ≤ k * P' * n := by
    have hp_r : 2 * S * p * r ≤ k * n := by
      calc 2 * S * p * r ≤ (2 * S * p) * n := Nat.mul_le_mul_left _ (Nat.le_of_lt hr_lt)
        _ ≤ k * n := Nat.mul_le_mul_right _ (by omega)
    dsimp only [P']
    rw [hmr, Nat.mul_add]
    calc 2 * S * p * (k * n) + 2 * S * p * r
        ≤ 2 * S * p * (k * n) + k * n := Nat.add_le_add_left hp_r _
      _ = k * (2 * p * S + 1) * n := by grind
  have h5 : 2 * S * (p * 2 ^ (2 * m) * m) ≤ 2 * S * (q * total 2 m) := by
    calc 2 * S * (p * 2 ^ (2 * m) * m)
        = (2 * S * p * m) * 2 ^ (2 * m) := by ac_rfl
      _ ≤ (k * P' * n) * 2 ^ (2 * m) := Nat.mul_le_mul_right _ hkn_cmp
      _ = k * P' * 2 ^ (2 * m) * n := by ac_rfl
      _ ≤ Q' * total 2 m := h4
      _ = 2 * S * (q * total 2 m) := by dsimp only [Q']; ac_rfl
  exact Nat.le_of_mul_le_mul_left h5 (by omega)

/-- From `RowCert`, for every rational `p / q < 2 * R / S` (`0 < q`), there exists `N` such that
for all `m ≥ N`, `p * 2^(2 * m) * m ≤ q * total 2 m`, i.e., `E[L_m] / m ≥ p / q`.
This closes the gap between `RowCert.lower` and `E[L_m]/m` completely inside Lean 4 core. -/
theorem RowCert.asymptotic_total_lower {cap S R K : Nat}
    {mem : Fin 2 → List (Fin 2) → List (Fin 2) → Prop}
    {u : Fin 2 → List (Fin 2) → List (Fin 2) → Nat}
    (h : RowCert cap S R K mem u) (b : Nat)
    (hstart : ∀ x t, t.length = b → mem x t (List.replicate b 0))
    (hb : 0 < b) (hS : 0 < S) {p q : Nat} (hq : 0 < q) (hlt : p * S < 2 * R * q) :
    ∃ N, ∀ m, N ≤ m → p * 2 ^ (2 * m) * m ≤ q * total 2 m := by
  refine asymptotic_total_lower_of_diag_bound (C := K) hS (fun n => ?_) hq hlt
  have hlow := h.lower b hstart n (n + b) (Nat.le_refl _) hb
  rw [sumStr_diagMax_eq (by omega : n ≤ n + b), show n + b - n = b by omega] at hlow
  have hp : 2 ^ (2 * (n + b)) = 2 ^ (2 * b) * 2 ^ (2 * n) := by
    rw [← Nat.pow_add, show 2 * (n + b) = 2 * b + 2 * n by omega]
  rw [hp] at hlow
  have h1 : 2 ^ (2 * b) * (2 ^ (2 * n) * (R * n)) ≤
      2 ^ (2 * b) * (S * diagTotal n + 2 ^ (2 * n) * K) := by
    rw [Nat.mul_add]
    calc 2 ^ (2 * b) * (2 ^ (2 * n) * (R * n))
        = 2 ^ (2 * b) * 2 ^ (2 * n) * (R * n) := by ac_rfl
      _ ≤ S * (2 ^ (2 * b) * diagTotal n) + 2 ^ (2 * b) * 2 ^ (2 * n) * K := hlow
      _ = 2 ^ (2 * b) * (S * diagTotal n) + 2 ^ (2 * b) * (2 ^ (2 * n) * K) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by omega : 0 < 2))

end Stats.Sequences
