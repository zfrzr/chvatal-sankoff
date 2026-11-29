import Stats.Sequences.LowerBound.Check

/-!
# Certificate tables and a fast checker for the binary alphabet

A potential is stored as one binary trie per offset `d`; the path into the trie is the
window `s` followed by the window `t`.

`allStr2` and `stepOK2` are the binary cases of `allStr` and `stepOK` with the sums over the
alphabet written out. The kernel evaluates them about twice as fast. `levelOK_of_fast`
transfers a fast check to the generic one. The check of one offset is split by a prefix of
`s` into chunks (`ChunkProp`), so that each kernel evaluation stays small.
-/

namespace Stats.Sequences

/-- A binary trie with natural-number leaves. -/
inductive Trie where
  | leaf (v : Nat)
  | node (z o : Trie)

/-- Follow a path of bits; a leaf answers for every remaining path. Written with recursors
directly, which the kernel reduces faster than compiled structural recursion. -/
noncomputable def Trie.get (t : Trie) : List (Fin 2) → Nat :=
  Trie.rec (motive := fun _ => List (Fin 2) → Nat)
    (fun v _ => v)
    (fun _ _ gz go path => List.casesOn (motive := fun _ => Nat) path 0
      (fun c cs => Nat.casesOn (motive := fun _ => Nat) c.val (gz cs) (fun _ => go cs))) t

/-- The potential read from tries, one per offset, stored in rows of eight. -/
noncomputable def potential (ts : List (List Trie)) (s t : List (Fin 2)) (d : Nat) : Nat :=
  ((ts.getD (d / 8) []).getD (d % 8) (.leaf 0)).get (s ++ t)

/-- `allStr 2` with the two letters written out. -/
def allStr2 : Nat → (List (Fin 2) → Bool) → Bool
  | 0, p => p []
  | n + 1, p => allStr2 n (fun s => p (0 :: s)) && allStr2 n (fun s => p (1 :: s))

theorem allStr2_eq (n : Nat) (p : List (Fin 2) → Bool) : allStr2 n p = allStr 2 n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [allStr2, allStr, ih, show List.finRange 2 = [0, 1] from rfl]

/-- `stepOK 2` with the sums over the two letters written out. -/
def stepOK2 (B S R K : Nat) (u : List (Fin 2) → List (Fin 2) → Nat → Nat)
    (s t : List (Fin 2)) (d : Nat) : Bool :=
  match s, t with
  | c :: s', c' :: t' =>
    decide (R * B + u (c :: s') (c' :: t') d ≤ K) &&
    ((decide (c = c') &&
        decide (2 * 2 * (u (c :: s') (c' :: t') d + 2 * R) ≤
          2 * 2 * S + ((u (s' ++ [0]) (t' ++ [0]) d + u (s' ++ [0]) (t' ++ [1]) d) +
            (u (s' ++ [1]) (t' ++ [0]) d + u (s' ++ [1]) (t' ++ [1]) d)))) ||
      ((decide (1 ≤ d) &&
        decide (2 * (u (c :: s') (c' :: t') d + R) ≤
          u (s' ++ [0]) (c' :: t') (d - 1) + u (s' ++ [1]) (c' :: t') (d - 1))) ||
      (decide (d + 1 ≤ 2 * B) &&
        decide (2 * (u (c :: s') (c' :: t') d + R) ≤
          u (c :: s') (t' ++ [0]) (d + 1) + u (c :: s') (t' ++ [1]) (d + 1)))))
  | _, _ => false

theorem stepOK2_eq (B S R K : Nat) (u : List (Fin 2) → List (Fin 2) → Nat → Nat)
    (s t : List (Fin 2)) (d : Nat) : stepOK2 B S R K u s t d = stepOK 2 B S R K u s t d := by
  cases s <;> cases t <;> simp only [stepOK2, stepOK, sumFin_two]

theorem levelOK_of_fast {ℓ B S R K : Nat} {u : List (Fin 2) → List (Fin 2) → Nat → Nat}
    {d : Nat}
    (h : allStr2 ℓ (fun s => allStr2 ℓ fun t => stepOK2 B S R K u s t d) = true) :
    levelOK 2 ℓ B S R K u d = true := by
  simpa only [levelOK, allStr2_eq, stepOK2_eq] using h

/-- `q` holds for every string that starts with `pre` and continues with `r` more letters. -/
def ChunkProp (q : List (Fin 2) → Bool) (pre : List (Fin 2)) (r : Nat) : Prop :=
  allStr2 r (fun s => q (pre ++ s)) = true

theorem chunk_split {q : List (Fin 2) → Bool} {pre : List (Fin 2)} {r : Nat}
    (h0 : ChunkProp q (pre ++ [0]) r) (h1 : ChunkProp q (pre ++ [1]) r) :
    ChunkProp q pre (r + 1) := by
  unfold ChunkProp at *
  simp only [allStr2, Bool.and_eq_true]
  exact ⟨by simpa [List.append_assoc] using h0, by simpa [List.append_assoc] using h1⟩

theorem chunk_nil {q : List (Fin 2) → Bool} {n : Nat} (h : ChunkProp q [] n) :
    allStr2 n q = true := by
  simpa [ChunkProp] using h

end Stats.Sequences
