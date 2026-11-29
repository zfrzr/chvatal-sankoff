import Stats.Sequences.LowerBound.SufSum
import Stats.Sequences.Expected

/-!
# Lower bounds on the expected LCS length from a finite certificate

A certificate is a potential `u s t d` on states: windows `s`, `t` of length `ℓ` and an
offset `d ≤ 2 * B`, where `d - B` is the number of letters still to come for the first
string minus the number still to come for the second. Keeping `|d - B| ≤ B` (a band) is
what lets the induction run on two strings of the same length.

`total_lower` turns a certificate into
`k ^ (2 * (ℓ + n)) * (2 * R * n) ≤ S * total k (ℓ + n) + k ^ (2 * (ℓ + n)) * K` for all `n`,
that is, expected LCS length of two uniform strings of length `ℓ + n` at least
`(2 * R / S) * n - K / S`.
-/

namespace Stats.Sequences

/-- A certificate for the rate `2 * R / S`. For every state one of three moves must pay for
itself: match equal first letters, drop the first letter of `s`, or drop the first letter
of `t`. -/
structure Cert (k ℓ B S R K : Nat) (u : List (Fin k) → List (Fin k) → Nat → Nat) : Prop where
  pos : 0 < ℓ
  step : ∀ (c c' : Fin k) (s' t' : List (Fin k)) (d : Nat),
    s'.length + 1 = ℓ → t'.length + 1 = ℓ → d ≤ 2 * B →
      (c = c' ∧ k * k * (u (c :: s') (c' :: t') d + 2 * R) ≤
          k * k * S + sumFin k fun x => sumFin k fun y => u (s' ++ [x]) (t' ++ [y]) d) ∨
      (1 ≤ d ∧ k * (u (c :: s') (c' :: t') d + R) ≤
          sumFin k fun x => u (s' ++ [x]) (c' :: t') (d - 1)) ∨
      (d + 1 ≤ 2 * B ∧ k * (u (c :: s') (c' :: t') d + R) ≤
          sumFin k fun y => u (c :: s') (t' ++ [y]) (d + 1))
  bound : ∀ (s t : List (Fin k)) (d : Nat),
    s.length = ℓ → t.length = ℓ → d ≤ 2 * B → R * B + u s t d ≤ K

variable {k ℓ B S R K : Nat} {u : List (Fin k) → List (Fin k) → Nat → Nat}

private theorem sumFin_affine_le {P C S D : Nat} {f g : Fin k → Nat}
    (h : ∀ x, P * (C + f x) ≤ S * g x + D) :
    P * (k * C + sumFin k f) ≤ S * sumFin k g + k * D := by
  have := sumFin_le h
  simpa only [sumFin_add, sumFin_mul_left, sumFin_const] using this

private theorem arith_match (k P S K R n u U G F : Nat) (e : F = k * (k * P) + G)
    (hsum : P * (k * (k * (R * n)) + U) ≤ S * G + k * (k * (P * K)))
    (hM : k * k * (u + 2 * R) ≤ k * k * S + U) :
    k * (k * P) * (R * (n + 2) + u) ≤ S * F + k * (k * P) * K := by
  subst e
  have h := Nat.mul_le_mul_left P hM
  grind

private theorem arith_drop (k P S K R n u U G F : Nat) (e : G ≤ F)
    (hsum : P * (k * (R * n) + U) ≤ S * G + k * (P * K))
    (hD : k * (u + R) ≤ U) :
    k * P * (R * (n + 1) + u) ≤ S * F + k * P * K := by
  have h := Nat.mul_le_mul_left P hD
  have h' := Nat.mul_le_mul_left S e
  grind

/-- The induction: with `a` and `b` letters still to come and `|a - b| ≤ B`. -/
theorem sufSum_lower (h : Cert k ℓ B S R K u) :
    ∀ (m a b : Nat) (s t : List (Fin k)), a + b = m → b ≤ a + B → a ≤ b + B →
      s.length = ℓ → t.length = ℓ →
      k ^ m * (R * m + u s t (a + B - b)) ≤ S * sufSum k a b s t + k ^ m * K := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro a b s t hm hb ha hs ht
    by_cases h0 : a = 0 ∨ b = 0
    · -- one string has no letters left: the band forces `m ≤ B`
      have hmB : m ≤ B := by omega
      have hK := h.bound s t (a + B - b) hs ht (by omega)
      have hR := Nat.mul_le_mul_left R hmB
      exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_left _ _)
    · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      subst hm
      have hℓ := h.pos
      match s, t, hs, ht with
      | [], _, hs, _ => simp at hs; omega
      | _ :: _, [], _, ht => simp at ht; omega
      | c :: s', c' :: t', hs, ht =>
        have hs' : s'.length + 1 = ℓ := by simpa using hs
        have ht' : t'.length + 1 = ℓ := by simpa using ht
        have hlen : ∀ (w : List (Fin k)) (x : Fin k), w.length + 1 = ℓ → (w ++ [x]).length = ℓ := by
          intro w x hw; simpa using hw
        have hd : a + 1 + B - (b + 1) = a + B - b := by omega
        rw [hd]
        rcases h.step c c' s' t' (a + B - b) hs' ht' (by omega) with ⟨rfl, hM⟩ | ⟨hd1, hL⟩ | ⟨hd2, hRt⟩
        · -- match
          have hsum := sumFin_affine_le (k := k) fun x => sumFin_affine_le (k := k) fun y =>
            ih (a + b) (by omega) a b (s' ++ [x]) (t' ++ [y]) rfl (by omega) (by omega)
              (hlen s' x hs') (hlen t' y ht')
          have hp : k ^ (a + 1 + (b + 1)) = k * (k * k ^ (a + b)) := by
            rw [show a + 1 + (b + 1) = a + b + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
            ac_rfl
          rw [hp, show a + 1 + (b + 1) = a + b + 2 by omega]
          exact arith_match k _ S K R (a + b) _ _ _ _ (sufSum_match c s' t' a b) hsum hM
        · -- drop the first letter of `s`
          have hsum := sumFin_affine_le (k := k) fun x =>
            ih (a + (b + 1)) (by omega) a (b + 1) (s' ++ [x]) (c' :: t') rfl (by omega) (by omega)
              (hlen s' x hs') ht
          have hdd : a + B - b - 1 = a + B - (b + 1) := by omega
          rw [hdd] at hL
          have hp : k ^ (a + 1 + (b + 1)) = k * k ^ (a + (b + 1)) := by
            rw [show a + 1 + (b + 1) = a + (b + 1) + 1 by omega, Nat.pow_succ]
            ac_rfl
          rw [hp, show a + 1 + (b + 1) = a + (b + 1) + 1 by omega]
          exact arith_drop k _ S K R (a + (b + 1)) _ _ _ _
            (sufSum_dropLeft c s' (c' :: t') a (b + 1)) hsum hL
        · -- drop the first letter of `t`
          have hsum := sumFin_affine_le (k := k) fun y =>
            ih (a + 1 + b) (by omega) (a + 1) b (c :: s') (t' ++ [y]) rfl (by omega) (by omega)
              hs (hlen t' y ht')
          have hdd : a + B - b + 1 = a + 1 + B - b := by omega
          rw [hdd] at hRt
          have hp : k ^ (a + 1 + (b + 1)) = k * k ^ (a + 1 + b) := by
            rw [show a + 1 + (b + 1) = a + 1 + b + 1 by omega, Nat.pow_succ]
            ac_rfl
          rw [hp, show a + 1 + (b + 1) = a + 1 + b + 1 by omega]
          exact arith_drop k _ S K R (a + 1 + b) _ _ _ _
            (sufSum_dropRight c' (c :: s') t' (a + 1) b) hsum hRt

/-- `total` as a sum over the first `ℓ` letters of each string. -/
theorem total_eq_sum_sufSum (k ℓ n : Nat) :
    total k (ℓ + n) = sumStr k ℓ fun s => sumStr k ℓ fun t => sufSum k n n s t := by
  unfold total sufSum
  simp only [sumStr_append]
  congr 1
  funext s
  exact sumStr_comm n ℓ _

/-- Lower bound on the LCS total of two strings of the same length `ℓ + n`. -/
theorem total_lower (h : Cert k ℓ B S R K u) (n : Nat) :
    k ^ (2 * (ℓ + n)) * (2 * R * n) ≤ S * total k (ℓ + n) + k ^ (2 * (ℓ + n)) * K := by
  have hst : ∀ s : List (Fin k), s.length = ℓ → ∀ t : List (Fin k), t.length = ℓ →
      k ^ (n + n) * (R * (n + n)) ≤ S * sufSum k n n s t + k ^ (n + n) * K := by
    intro s hs t ht
    have := sufSum_lower h (n + n) n n s t rfl (by omega) (by omega) hs ht
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) this
  have hsum : (sumStr k ℓ fun _ => sumStr k ℓ fun _ => k ^ (n + n) * (R * (n + n))) ≤
      sumStr k ℓ fun s => sumStr k ℓ fun t => S * sufSum k n n s t + k ^ (n + n) * K :=
    sumStr_le_of_length ℓ fun s hs => sumStr_le_of_length ℓ fun t ht => hst s hs t ht
  simp only [sumStr_add, sumStr_mul_left, sumStr_const] at hsum
  rw [total_eq_sum_sufSum]
  have hp : k ^ (2 * (ℓ + n)) = k ^ ℓ * (k ^ ℓ * k ^ (n + n)) := by
    rw [show 2 * (ℓ + n) = ℓ + (ℓ + (n + n)) by omega, Nat.pow_add, Nat.pow_add]
  rw [hp]
  grind

end Stats.Sequences
