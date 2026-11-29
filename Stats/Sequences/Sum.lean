/-!
# Sums over all strings of a given length

`sumStr k n f` is the sum of `f s` over all `k ^ n` strings `s : List (Fin k)` of length `n`.
-/

namespace Stats.Sequences

/-- Sum of `f` over the alphabet `Fin k`. -/
def sumFin (k : Nat) (f : Fin k → Nat) : Nat := ((List.finRange k).map f).sum

/-- Sum of `f` over all strings of length `n` on the alphabet `Fin k`. -/
def sumStr (k : Nat) : (n : Nat) → (List (Fin k) → Nat) → Nat
  | 0, f => f []
  | n + 1, f => sumFin k fun c => sumStr k n fun s => f (c :: s)

private theorem sum_map_le {β : Type} (l : List β) {f g : β → Nat} (h : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x) ih

private theorem sum_map_add {β : Type} (l : List β) (f g : β → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_map_mul_left {β : Type} (l : List β) (c : Nat) (f : β → Nat) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem sum_map_const {β : Type} (l : List β) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]
    omega

private theorem sum_map_sum_comm {β γ : Type} (l : List β) (m : List γ) (g : β → γ → Nat) :
    (l.map fun x => (m.map fun y => g x y).sum).sum =
      (m.map fun y => (l.map fun x => g x y).sum).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, sum_map_const, Nat.mul_zero]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, sum_map_add]

variable {k : Nat}

theorem sumFin_comm (g : Fin k → Fin k → Nat) :
    sumFin k (fun x => sumFin k fun y => g x y) = sumFin k fun y => sumFin k fun x => g x y :=
  sum_map_sum_comm _ _ g

theorem sumFin_two (f : Fin 2 → Nat) : sumFin 2 f = f 0 + f 1 := by
  simp [sumFin, show List.finRange 2 = [0, 1] from rfl]

theorem sumFin_const (k c : Nat) : sumFin k (fun _ => c) = k * c := by
  simp only [sumFin, sum_map_const, List.length_finRange]

theorem sumFin_add (f g : Fin k → Nat) :
    sumFin k (fun c => f c + g c) = sumFin k f + sumFin k g :=
  sum_map_add _ f g

theorem sumFin_mul_left (c : Nat) (f : Fin k → Nat) :
    sumFin k (fun x => c * f x) = c * sumFin k f :=
  sum_map_mul_left _ c f

theorem sumFin_le {f g : Fin k → Nat} (h : ∀ c, f c ≤ g c) : sumFin k f ≤ sumFin k g :=
  sum_map_le _ h

theorem sumStr_const (k n c : Nat) : sumStr k n (fun _ => c) = k ^ n * c := by
  induction n with
  | zero => simp [sumStr]
  | succ n ih =>
    simp only [sumStr, ih, sumFin_const, Nat.pow_succ]
    ac_rfl

theorem sumStr_add (n : Nat) (f g : List (Fin k) → Nat) :
    sumStr k n (fun s => f s + g s) = sumStr k n f + sumStr k n g := by
  induction n generalizing f g with
  | zero => simp [sumStr]
  | succ n ih => simp only [sumStr, ih, sumFin_add]

theorem sumStr_mul_left (n c : Nat) (f : List (Fin k) → Nat) :
    sumStr k n (fun s => c * f s) = c * sumStr k n f := by
  induction n generalizing f with
  | zero => simp [sumStr]
  | succ n ih => simp only [sumStr, ih, sumFin_mul_left]

theorem sumStr_le (n : Nat) {f g : List (Fin k) → Nat} (h : ∀ s, f s ≤ g s) :
    sumStr k n f ≤ sumStr k n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih => exact sumFin_le fun c => ih fun s => h (c :: s)

/-- Monotonicity that only needs the bound on strings of the right length. -/
theorem sumStr_le_of_length (n : Nat) {f g : List (Fin k) → Nat}
    (h : ∀ s, s.length = n → f s ≤ g s) : sumStr k n f ≤ sumStr k n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih => exact sumFin_le fun c => ih fun s hs => h (c :: s) (by simp [hs])

theorem sumStr_sumFin_comm (n : Nat) (g : List (Fin k) → Fin k → Nat) :
    sumStr k n (fun X => sumFin k fun c => g X c) = sumFin k fun c => sumStr k n fun X => g X c := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    simp only [sumStr, ih]
    exact sumFin_comm _

/-- Sums over two independent strings can be taken in either order. -/
theorem sumStr_comm (m n : Nat) (g : List (Fin k) → List (Fin k) → Nat) :
    sumStr k m (fun X => sumStr k n fun Y => g X Y) =
      sumStr k n fun Y => sumStr k m fun X => g X Y := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => simp only [sumStr, sumStr_sumFin_comm, ih]

/-- A string of length `m + n` is a string of length `m` followed by one of length `n`. -/
theorem sumStr_append (m n : Nat) (f : List (Fin k) → Nat) :
    sumStr k (m + n) f = sumStr k m fun a => sumStr k n fun b => f (a ++ b) := by
  induction m generalizing f with
  | zero => simp [sumStr]
  | succ m ih => simp only [Nat.add_right_comm m 1 n, sumStr, ih, List.cons_append]

end Stats.Sequences
