import Stats.Sequences.LowerBound.Certificate

/-!
# A decidable check for certificates

`levelOK … d` checks every state with offset `d`. `cert_of_levels` turns the checks for all
`d ≤ 2 * B` into a `Cert`. Each level is evaluated by the kernel separately.
-/

namespace Stats.Sequences

variable {k : Nat}

/-- `p` holds for every string of length `n` on the alphabet `Fin k`. -/
def allStr (k : Nat) : Nat → (List (Fin k) → Bool) → Bool
  | 0, p => p []
  | n + 1, p => (List.finRange k).all fun c => allStr k n fun s => p (c :: s)

theorem allStr_spec {n : Nat} {p : List (Fin k) → Bool} (h : allStr k n p = true) :
    ∀ s : List (Fin k), s.length = n → p s = true := by
  induction n generalizing p with
  | zero =>
    intro s hs
    match s, hs with
    | [], _ => exact h
  | succ n ih =>
    intro s hs
    match s, hs with
    | c :: s', hs =>
      have hc := List.all_eq_true.mp h c (List.mem_finRange c)
      exact ih hc s' (by simpa using hs)

/-- Boolean form of `Cert.step` and `Cert.bound` at one state. -/
def stepOK (k B S R K : Nat) (u : List (Fin k) → List (Fin k) → Nat → Nat)
    (s t : List (Fin k)) (d : Nat) : Bool :=
  match s, t with
  | c :: s', c' :: t' =>
    decide (R * B + u (c :: s') (c' :: t') d ≤ K) &&
    ((decide (c = c') &&
        decide (k * k * (u (c :: s') (c' :: t') d + 2 * R) ≤
          k * k * S + sumFin k fun x => sumFin k fun y => u (s' ++ [x]) (t' ++ [y]) d)) ||
      ((decide (1 ≤ d) &&
        decide (k * (u (c :: s') (c' :: t') d + R) ≤
          sumFin k fun x => u (s' ++ [x]) (c' :: t') (d - 1))) ||
      (decide (d + 1 ≤ 2 * B) &&
        decide (k * (u (c :: s') (c' :: t') d + R) ≤
          sumFin k fun y => u (c :: s') (t' ++ [y]) (d + 1)))))
  | _, _ => false

/-- Every state with offset `d` passes `stepOK`. -/
def levelOK (k ℓ B S R K : Nat) (u : List (Fin k) → List (Fin k) → Nat → Nat) (d : Nat) : Bool :=
  allStr k ℓ fun s => allStr k ℓ fun t => stepOK k B S R K u s t d

variable {ℓ B S R K : Nat} {u : List (Fin k) → List (Fin k) → Nat → Nat}

theorem cert_of_levels (hℓ : 0 < ℓ)
    (h : ∀ d, d < 2 * B + 1 → levelOK k ℓ B S R K u d = true) : Cert k ℓ B S R K u := by
  have hstate : ∀ (s t : List (Fin k)) (d : Nat), s.length = ℓ → t.length = ℓ → d ≤ 2 * B →
      stepOK k B S R K u s t d = true := fun s t d hs ht hd =>
    allStr_spec (allStr_spec (h d (by omega)) s hs) t ht
  refine ⟨hℓ, ?_, ?_⟩
  · intro c c' s' t' d hs ht hd
    have := hstate (c :: s') (c' :: t') d (by simpa using hs) (by simpa using ht) hd
    simp only [stepOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.2
  · intro s t d hs ht hd
    have := hstate s t d hs ht hd
    match s, t, hs, ht with
    | [], _, hs, _ => simp at hs; omega
    | _ :: _, [], _, ht => simp at ht; omega
    | c :: s', c' :: t', _, _ =>
      simp only [stepOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
      exact this.1

theorem forall_lt_zero {p : Nat → Prop} : ∀ d, d < 0 → p d :=
  fun d h => absurd h (Nat.not_lt_zero d)

theorem forall_lt_succ {p : Nat → Prop} {n : Nat} (h : ∀ d, d < n → p d) (hn : p n) :
    ∀ d, d < n + 1 → p d := by
  intro d hd
  rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h' | rfl
  · exact h d h'
  · exact hn

end Stats.Sequences
