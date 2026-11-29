import Stats.Sequences.LCS.Basic
import Stats.Sequences.Sum

/-!
# Expected LCS length of two uniform random strings

`total k n` is the sum of `lcs a b` over all pairs of strings of length `n` on `Fin k`.
The expected LCS length of two independent uniform strings is `total k n / k ^ (2 * n)`.
-/

namespace Stats.Sequences

/-- Sum of `lcs a b` over all pairs of length-`n` strings on the alphabet `Fin k`. -/
def total (k n : Nat) : Nat := sumStr k n fun a => sumStr k n fun b => lcs a b

/-- Superadditivity of the expected LCS length, `E (m + n) ≥ E m + E n`,
cleared of denominators. -/
theorem total_superadditive (k m n : Nat) :
    k ^ (2 * n) * total k m + k ^ (2 * m) * total k n ≤ total k (m + n) := by
  have key : sumStr k m (fun a => sumStr k n fun a' => sumStr k m fun b => sumStr k n fun b' =>
      lcs a b + lcs a' b') ≤ total k (m + n) := by
    unfold total
    rw [sumStr_append]
    apply sumStr_le; intro a
    apply sumStr_le; intro a'
    rw [sumStr_append]
    apply sumStr_le; intro b
    apply sumStr_le; intro b'
    exact lcs_append_append_ge a a' b b'
  refine Nat.le_trans (Nat.le_of_eq ?_) key
  unfold total
  simp only [sumStr_add, sumStr_const, sumStr_mul_left, Nat.two_mul, Nat.pow_add, Nat.mul_assoc]

end Stats.Sequences
