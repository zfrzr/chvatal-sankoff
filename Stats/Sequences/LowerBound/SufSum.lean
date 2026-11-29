import Stats.Sequences.LCS.Basic
import Stats.Sequences.Sum

/-!
# LCS totals with fixed prefixes

`sufSum k a b s t` is the sum of `lcs (s ++ X) (t ++ Y)` over all strings `X` of length `a`
and `Y` of length `b`. Dividing by `k ^ (a + b)` gives the expected LCS length when the
prefixes `s`, `t` are fixed and the suffixes are uniform.

Three recurrences bound it from below: match equal first letters, drop the first letter of
`s`, or drop the first letter of `t`. In each case the prefix is refilled from the suffix,
so its length is preserved.
-/

namespace Stats.Sequences

variable {k : Nat}

/-- Sum of `lcs (s ++ X) (t ++ Y)` over `X` of length `a` and `Y` of length `b`. -/
def sufSum (k a b : Nat) (s t : List (Fin k)) : Nat :=
  sumStr k a fun X => sumStr k b fun Y => lcs (s ++ X) (t ++ Y)

/-- Equal first letters: match them. -/
theorem sufSum_match (c : Fin k) (s' t' : List (Fin k)) (a b : Nat) :
    sufSum k (a + 1) (b + 1) (c :: s') (c :: t') =
      k * (k * k ^ (a + b)) +
        sumFin k fun x => sumFin k fun y => sufSum k a b (s' ++ [x]) (t' ++ [y]) := by
  have key : ∀ (x y : Fin k) (X Y : List (Fin k)),
      lcs ((c :: s') ++ x :: X) ((c :: t') ++ y :: Y) =
        lcs ((s' ++ [x]) ++ X) ((t' ++ [y]) ++ Y) + 1 := by
    intro x y X Y
    simp [lcs_cons_cons]
  have hpow : k * (k ^ a * (k * (k ^ b * 1))) = k * (k * k ^ (a + b)) := by
    rw [Nat.pow_add, Nat.mul_one]
    ac_rfl
  unfold sufSum
  simp only [sumStr, key, sumStr_add, sumStr_const, sumFin_add, sumFin_const,
    sumStr_sumFin_comm, hpow]
  omega

/-- Dropping the first letter of the first string can only lower the LCS. -/
theorem sufSum_dropLeft (c : Fin k) (s' t : List (Fin k)) (a b : Nat) :
    (sumFin k fun x => sufSum k a b (s' ++ [x]) t) ≤ sufSum k (a + 1) b (c :: s') t := by
  unfold sufSum
  simp only [sumStr]
  refine sumFin_le fun x => sumStr_le a fun X => sumStr_le b fun Y => ?_
  refine lcs_mono_left ?_ _
  simp

/-- Dropping the first letter of the second string can only lower the LCS. -/
theorem sufSum_dropRight (c' : Fin k) (s t' : List (Fin k)) (a b : Nat) :
    (sumFin k fun y => sufSum k a b s (t' ++ [y])) ≤ sufSum k a (b + 1) s (c' :: t') := by
  unfold sufSum
  simp only [sumStr, sumStr_sumFin_comm]
  refine sumFin_le fun y => sumStr_le a fun X => sumStr_le b fun Y => ?_
  refine lcs_mono_right _ ?_
  simp

end Stats.Sequences
