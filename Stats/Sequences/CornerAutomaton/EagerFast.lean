import Stats.Sequences.CornerAutomaton.Eager
import Stats.Sequences.CornerAutomaton.Fast

/-!
# Fast kernel checker for eager-contraction corner certificates

Extends `CornerAutomaton/Fast.lean` to verify eager-contraction certificates (`EagerCornerCert`)
by pure Lean 4 kernel reduction (`decide +kernel`, no `native_decide`, no Mathlib).

Reuses `Fast.lean`'s packed-leaf binary `Trie`, `lookCanon`, `lookCanonF`, `rawRow`, `rawCarry`,
`canon3`, `ChunkA`, `memCorner`, `uCorner`, and `start_of_cornerCheckF`.

For each stored balanced canonical state `(dv, dh, x, y)` (entry `4 * u + mv` with `mv = 1`
for `DOWN` and `mv = 2` for `RIGHT`), `stepEagerCorner` checks:
- `u ≤ K`,
- for `b ∈ {0, 1}`, if the popped step is `0` (`L b = 0`) then the single child lies in `T`;
  if the popped step is `1`, then `L b = leadZerosNat w newArm + 1` and all `2 ^ (L b)` forced
  leaves lie in `T`, with leaf sum accumulated by `evalForcedRight` / `evalForcedDown`,
- the exact integer inequality (4.6) holds:
  `2 ^ (w + 1) * u + (2 + L 0 + L 1) * 2 ^ w * R ≤ 2 ^ (w + 1) * rew * S + 2 ^ (w - L 0) * s0 + 2 ^ (w - L 1) * s1`.
-/

namespace Stats.Sequences

/-! ### Exact symmetry preservation for forced chains and `EagerCornerStep` -/

private theorem leadZeros_eq_of_eq {d1 d2 : List (Fin 2)} (h : d1 = d2) :
    leadZeros d1 = leadZeros d2 := congrArg leadZeros h

private theorem forcedRightAll_comp
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    (hm : ∀ x y dv dh, mem (x.map flipLetter) (y.map flipLetter) dv dh ↔ mem x y dv dh) :
    ∀ r x y dv dh,
      forcedRightAll mem r (x.map flipLetter) (y.map flipLetter) dv dh ↔
        forcedRightAll mem r x y dv dh
  | 0, x, y, dv, dh => hm x y dv dh
  | r + 1, x, y, dv, dh => by
    cases y with
    | nil => cases dh <;> simp [forcedRightAll]
    | cons y0 y' =>
      cases dh with
      | nil => simp [forcedRightAll]
      | cons dh0 dh' =>
        have hsnoc : ∀ (l : List (Fin 2)) (b : Fin 2),
            l.map flipLetter ++ [b] = (l ++ [flipLetter b]).map flipLetter := fun l b => by
          simp [show flipLetter (flipLetter b) = b by revert b; decide]
        have hinv : ∀ b : Fin 2, flipLetter (flipLetter b) = b := fun b => by revert b; decide
        simp only [List.map_cons, forcedRightAll]
        constructor
        · intro h b
          have hb := h (flipLetter b)
          rw [hsnoc, hinv,
              cornerRowArm_comp b x dv, cornerRowCarry_comp b x dv] at hb
          exact (forcedRightAll_comp hm r _ _ _ _).mp hb
        · intro h b
          have hb := (forcedRightAll_comp hm r _ _ _ _).mpr (h (flipLetter b))
          rw [hsnoc,
              show cornerRowArm b (x.map flipLetter) dv = cornerRowArm (flipLetter b) x dv by
                simpa [hinv] using cornerRowArm_comp (flipLetter b) x dv,
              show cornerRowCarry b (x.map flipLetter) dv = cornerRowCarry (flipLetter b) x dv by
                simpa [hinv] using cornerRowCarry_comp (flipLetter b) x dv]
          exact hb

private theorem forcedRightSum_comp
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hu : ∀ x y dv dh, u (x.map flipLetter) (y.map flipLetter) dv dh = u x y dv dh) :
    ∀ r x y dv dh,
      forcedRightSum u r (x.map flipLetter) (y.map flipLetter) dv dh =
        forcedRightSum u r x y dv dh
  | 0, x, y, dv, dh => hu x y dv dh
  | r + 1, x, y, dv, dh => by
    cases y with
    | nil => cases dh <;> simp [forcedRightSum]
    | cons y0 y' =>
      cases dh with
      | nil => simp [forcedRightSum]
      | cons dh0 dh' =>
        have hsnoc : ∀ (l : List (Fin 2)) (b : Fin 2),
            l.map flipLetter ++ [b] = (l ++ [flipLetter b]).map flipLetter := fun l b => by
          simp [show flipLetter (flipLetter b) = b by revert b; decide]
        have f0 : flipLetter 0 = 1 := rfl
        have f1 : flipLetter 1 = 0 := rfl
        simp only [List.map_cons, forcedRightSum]
        rw [hsnoc y' 0, hsnoc y' 1, f0, f1,
            show cornerRowArm 0 (x.map flipLetter) dv = cornerRowArm 1 x dv by
              simpa [f1] using cornerRowArm_comp 1 x dv,
            show cornerRowCarry 0 (x.map flipLetter) dv = cornerRowCarry 1 x dv by
              simpa [f1] using cornerRowCarry_comp 1 x dv,
            show cornerRowArm 1 (x.map flipLetter) dv = cornerRowArm 0 x dv by
              simpa [f0] using cornerRowArm_comp 0 x dv,
            show cornerRowCarry 1 (x.map flipLetter) dv = cornerRowCarry 0 x dv by
              simpa [f0] using cornerRowCarry_comp 0 x dv,
            forcedRightSum_comp hu r, forcedRightSum_comp hu r, Nat.add_comm]

private theorem forcedDownAll_comp
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    (hm : ∀ x y dv dh, mem (x.map flipLetter) (y.map flipLetter) dv dh ↔ mem x y dv dh) :
    ∀ r x y dv dh,
      forcedDownAll mem r (x.map flipLetter) (y.map flipLetter) dv dh ↔
        forcedDownAll mem r x y dv dh
  | 0, x, y, dv, dh => hm x y dv dh
  | r + 1, x, y, dv, dh => by
    cases x with
    | nil => cases dv <;> simp [forcedDownAll]
    | cons x0 x' =>
      cases dv with
      | nil => simp [forcedDownAll]
      | cons dv0 dv' =>
        have hsnoc : ∀ (l : List (Fin 2)) (b : Fin 2),
            l.map flipLetter ++ [b] = (l ++ [flipLetter b]).map flipLetter := fun l b => by
          simp [show flipLetter (flipLetter b) = b by revert b; decide]
        have hinv : ∀ b : Fin 2, flipLetter (flipLetter b) = b := fun b => by revert b; decide
        simp only [List.map_cons, forcedDownAll]
        constructor
        · intro h b
          have hb := h (flipLetter b)
          rw [hsnoc, hinv,
              cornerRowArm_comp b y dh, cornerRowCarry_comp b y dh] at hb
          exact (forcedDownAll_comp hm r _ _ _ _).mp hb
        · intro h b
          have hb := (forcedDownAll_comp hm r _ _ _ _).mpr (h (flipLetter b))
          rw [hsnoc,
              show cornerRowArm b (y.map flipLetter) dh = cornerRowArm (flipLetter b) y dh by
                simpa [hinv] using cornerRowArm_comp (flipLetter b) y dh,
              show cornerRowCarry b (y.map flipLetter) dh = cornerRowCarry (flipLetter b) y dh by
                simpa [hinv] using cornerRowCarry_comp (flipLetter b) y dh]
          exact hb

private theorem forcedDownSum_comp
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hu : ∀ x y dv dh, u (x.map flipLetter) (y.map flipLetter) dv dh = u x y dv dh) :
    ∀ r x y dv dh,
      forcedDownSum u r (x.map flipLetter) (y.map flipLetter) dv dh =
        forcedDownSum u r x y dv dh
  | 0, x, y, dv, dh => hu x y dv dh
  | r + 1, x, y, dv, dh => by
    cases x with
    | nil => cases dv <;> simp [forcedDownSum]
    | cons x0 x' =>
      cases dv with
      | nil => simp [forcedDownSum]
      | cons dv0 dv' =>
        have hsnoc : ∀ (l : List (Fin 2)) (b : Fin 2),
            l.map flipLetter ++ [b] = (l ++ [flipLetter b]).map flipLetter := fun l b => by
          simp [show flipLetter (flipLetter b) = b by revert b; decide]
        have f0 : flipLetter 0 = 1 := rfl
        have f1 : flipLetter 1 = 0 := rfl
        simp only [List.map_cons, forcedDownSum]
        rw [hsnoc x' 0, hsnoc x' 1, f0, f1,
            show cornerRowArm 0 (y.map flipLetter) dh = cornerRowArm 1 y dh by
              simpa [f1] using cornerRowArm_comp 1 y dh,
            show cornerRowCarry 0 (y.map flipLetter) dh = cornerRowCarry 1 y dh by
              simpa [f1] using cornerRowCarry_comp 1 y dh,
            show cornerRowArm 1 (y.map flipLetter) dh = cornerRowArm 0 y dh by
              simpa [f0] using cornerRowArm_comp 0 y dh,
            show cornerRowCarry 1 (y.map flipLetter) dh = cornerRowCarry 0 y dh by
              simpa [f0] using cornerRowCarry_comp 0 y dh,
            forcedDownSum_comp hu r, forcedDownSum_comp hu r, Nat.add_comm]

private theorem forcedRightAll_swap
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    (hm : ∀ x y dv dh, mem y x dh dv ↔ mem x y dv dh) :
    ∀ r x y dv dh, forcedDownAll mem r y x dh dv ↔ forcedRightAll mem r x y dv dh
  | 0, x, y, dv, dh => hm x y dv dh
  | r + 1, x, y, dv, dh => by
    cases y with
    | nil => cases dh <;> simp [forcedDownAll, forcedRightAll]
    | cons y0 y' =>
      cases dh with
      | nil => simp [forcedDownAll, forcedRightAll]
      | cons dh0 dh' =>
        simp only [forcedDownAll, forcedRightAll]
        exact ⟨fun h b => (forcedRightAll_swap hm r _ _ _ _).mp (h b),
               fun h b => (forcedRightAll_swap hm r _ _ _ _).mpr (h b)⟩

private theorem forcedRightSum_swap
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hu : ∀ x y dv dh, u y x dh dv = u x y dv dh) :
    ∀ r x y dv dh, forcedDownSum u r y x dh dv = forcedRightSum u r x y dv dh
  | 0, x, y, dv, dh => hu x y dv dh
  | r + 1, x, y, dv, dh => by
    cases y with
    | nil => cases dh <;> simp [forcedDownSum, forcedRightSum]
    | cons y0 y' =>
      cases dh with
      | nil => simp [forcedDownSum, forcedRightSum]
      | cons dh0 dh' =>
        simp only [forcedDownSum, forcedRightSum]
        rw [forcedRightSum_swap hu r, forcedRightSum_swap hu r]

private theorem forcedRightAll_zeroLead1s
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    (hm : ∀ x y dv dh, mem (zeroLead1s x dv) (zeroLead1s y dh) dv dh ↔ mem x y dv dh) :
    ∀ r x y dv dh,
      forcedRightAll mem r (zeroLead1s x dv) (zeroLead1s y dh) dv dh ↔
        forcedRightAll mem r x y dv dh
  | 0, x, y, dv, dh => hm x y dv dh
  | r + 1, x, y, dv, dh => by
    cases y with
    | nil => cases dh <;> simp [zeroLead1s, forcedRightAll]
    | cons y0 y' =>
      cases dh with
      | nil => simp [zeroLead1s, forcedRightAll]
      | cons dh0 dh' =>
        have hstep : ∀ b : Fin 2,
            forcedRightAll mem r (zeroLead1s x dv)
              ((if dh0 = 1 then zeroLead1s y' dh' else y') ++ [b])
              (cornerRowArm b (zeroLead1s x dv) dv)
              (dh' ++ [cornerRowCarry b (zeroLead1s x dv) dv]) ↔
            forcedRightAll mem r x (y' ++ [b]) (cornerRowArm b x dv) (dh' ++ [cornerRowCarry b x dv]) := by
          intro b
          rw [cornerRowArm_zeroLead1s, cornerRowCarry_zeroLead1s]
          rw [← forcedRightAll_zeroLead1s hm r (zeroLead1s x dv),
              ← forcedRightAll_zeroLead1s hm r x]
          rw [zeroLead1s_cornerRowArm]
          have hys : zeroLead1s ((if dh0 = 1 then zeroLead1s y' dh' else y') ++ [b])
                (dh' ++ [cornerRowCarry b x dv]) =
              zeroLead1s (y' ++ [b]) (dh' ++ [cornerRowCarry b x dv]) := by
            split
            · exact zeroLead1s_snoc_preserve y' dh' b _
            · rfl
          rw [hys]
        by_cases h1 : dh0 = 1
        · simp only [zeroLead1s, h1, ↓reduceIte, forcedRightAll]
          exact ⟨fun h b => by have hb := hstep b; simp only [h1, ↓reduceIte] at hb; exact hb.mp (h b),
                 fun h b => by have hb := hstep b; simp only [h1, ↓reduceIte] at hb; exact hb.mpr (h b)⟩
        · simp only [zeroLead1s, h1, ↓reduceIte, forcedRightAll]
          exact ⟨fun h b => by have hb := hstep b; simp only [h1, ↓reduceIte] at hb; exact hb.mp (h b),
                 fun h b => by have hb := hstep b; simp only [h1, ↓reduceIte] at hb; exact hb.mpr (h b)⟩

private theorem forcedRightSum_zeroLead1s
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hu : ∀ x y dv dh, u (zeroLead1s x dv) (zeroLead1s y dh) dv dh = u x y dv dh) :
    ∀ r x y dv dh,
      forcedRightSum u r (zeroLead1s x dv) (zeroLead1s y dh) dv dh =
        forcedRightSum u r x y dv dh
  | 0, x, y, dv, dh => hu x y dv dh
  | r + 1, x, y, dv, dh => by
    cases y with
    | nil => cases dh <;> simp [zeroLead1s, forcedRightSum]
    | cons y0 y' =>
      cases dh with
      | nil => simp [zeroLead1s, forcedRightSum]
      | cons dh0 dh' =>
        have hstep : ∀ b : Fin 2,
            forcedRightSum u r (zeroLead1s x dv)
              ((if dh0 = 1 then zeroLead1s y' dh' else y') ++ [b])
              (cornerRowArm b (zeroLead1s x dv) dv)
              (dh' ++ [cornerRowCarry b (zeroLead1s x dv) dv]) =
            forcedRightSum u r x (y' ++ [b]) (cornerRowArm b x dv) (dh' ++ [cornerRowCarry b x dv]) := by
          intro b
          rw [cornerRowArm_zeroLead1s, cornerRowCarry_zeroLead1s]
          rw [← forcedRightSum_zeroLead1s hu r (zeroLead1s x dv),
              ← forcedRightSum_zeroLead1s hu r x]
          rw [zeroLead1s_cornerRowArm]
          have hys : zeroLead1s ((if dh0 = 1 then zeroLead1s y' dh' else y') ++ [b])
                (dh' ++ [cornerRowCarry b x dv]) =
              zeroLead1s (y' ++ [b]) (dh' ++ [cornerRowCarry b x dv]) := by
            split
            · exact zeroLead1s_snoc_preserve y' dh' b _
            · rfl
          rw [hys]
        by_cases h1 : dh0 = 1
        · have hs0 := hstep 0; have hs1 := hstep 1
          simp only [h1, ↓reduceIte] at hs0 hs1
          simp only [zeroLead1s, h1, ↓reduceIte, forcedRightSum, hs0, hs1]
        · have hs0 := hstep 0; have hs1 := hstep 1
          simp only [h1, ↓reduceIte] at hs0 hs1
          simp only [zeroLead1s, h1, ↓reduceIte, forcedRightSum, hs0, hs1]

private theorem forcedDownAll_zeroLead1s
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    (hm : ∀ x y dv dh, mem (zeroLead1s x dv) (zeroLead1s y dh) dv dh ↔ mem x y dv dh) :
    ∀ r x y dv dh,
      forcedDownAll mem r (zeroLead1s x dv) (zeroLead1s y dh) dv dh ↔
        forcedDownAll mem r x y dv dh
  | 0, x, y, dv, dh => hm x y dv dh
  | r + 1, x, y, dv, dh => by
    cases x with
    | nil => cases dv <;> simp [zeroLead1s, forcedDownAll]
    | cons x0 x' =>
      cases dv with
      | nil => simp [zeroLead1s, forcedDownAll]
      | cons dv0 dv' =>
        have hstep : ∀ b : Fin 2,
            forcedDownAll mem r
              ((if dv0 = 1 then zeroLead1s x' dv' else x') ++ [b])
              (zeroLead1s y dh)
              (dv' ++ [cornerRowCarry b (zeroLead1s y dh) dh])
              (cornerRowArm b (zeroLead1s y dh) dh) ↔
            forcedDownAll mem r (x' ++ [b]) y (dv' ++ [cornerRowCarry b y dh]) (cornerRowArm b y dh) := by
          intro b
          rw [cornerRowArm_zeroLead1s, cornerRowCarry_zeroLead1s]
          rw [← forcedDownAll_zeroLead1s hm r _ (zeroLead1s y dh),
              ← forcedDownAll_zeroLead1s hm r _ y]
          rw [zeroLead1s_cornerRowArm]
          have hxs : zeroLead1s ((if dv0 = 1 then zeroLead1s x' dv' else x') ++ [b])
                (dv' ++ [cornerRowCarry b y dh]) =
              zeroLead1s (x' ++ [b]) (dv' ++ [cornerRowCarry b y dh]) := by
            split
            · exact zeroLead1s_snoc_preserve x' dv' b _
            · rfl
          rw [hxs]
        by_cases h1 : dv0 = 1
        · simp only [zeroLead1s, h1, ↓reduceIte, forcedDownAll]
          exact ⟨fun h b => by have hb := hstep b; simp only [h1, ↓reduceIte] at hb; exact hb.mp (h b),
                 fun h b => by have hb := hstep b; simp only [h1, ↓reduceIte] at hb; exact hb.mpr (h b)⟩
        · simp only [zeroLead1s, h1, ↓reduceIte, forcedDownAll]
          exact ⟨fun h b => by have hb := hstep b; simp only [h1, ↓reduceIte] at hb; exact hb.mp (h b),
                 fun h b => by have hb := hstep b; simp only [h1, ↓reduceIte] at hb; exact hb.mpr (h b)⟩

private theorem forcedDownSum_zeroLead1s
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hu : ∀ x y dv dh, u (zeroLead1s x dv) (zeroLead1s y dh) dv dh = u x y dv dh) :
    ∀ r x y dv dh,
      forcedDownSum u r (zeroLead1s x dv) (zeroLead1s y dh) dv dh =
        forcedDownSum u r x y dv dh
  | 0, x, y, dv, dh => hu x y dv dh
  | r + 1, x, y, dv, dh => by
    cases x with
    | nil => cases dv <;> simp [zeroLead1s, forcedDownSum]
    | cons x0 x' =>
      cases dv with
      | nil => simp [zeroLead1s, forcedDownSum]
      | cons dv0 dv' =>
        have hstep : ∀ b : Fin 2,
            forcedDownSum u r
              ((if dv0 = 1 then zeroLead1s x' dv' else x') ++ [b])
              (zeroLead1s y dh)
              (dv' ++ [cornerRowCarry b (zeroLead1s y dh) dh])
              (cornerRowArm b (zeroLead1s y dh) dh) =
            forcedDownSum u r (x' ++ [b]) y (dv' ++ [cornerRowCarry b y dh]) (cornerRowArm b y dh) := by
          intro b
          rw [cornerRowArm_zeroLead1s, cornerRowCarry_zeroLead1s]
          rw [← forcedDownSum_zeroLead1s hu r _ (zeroLead1s y dh),
              ← forcedDownSum_zeroLead1s hu r _ y]
          rw [zeroLead1s_cornerRowArm]
          have hxs : zeroLead1s ((if dv0 = 1 then zeroLead1s x' dv' else x') ++ [b])
                (dv' ++ [cornerRowCarry b y dh]) =
              zeroLead1s (x' ++ [b]) (dv' ++ [cornerRowCarry b y dh]) := by
            split
            · exact zeroLead1s_snoc_preserve x' dv' b _
            · rfl
          rw [hxs]
        by_cases h1 : dv0 = 1
        · have hs0 := hstep 0; have hs1 := hstep 1
          simp only [h1, ↓reduceIte] at hs0 hs1
          simp only [zeroLead1s, h1, ↓reduceIte, forcedDownSum, hs0, hs1]
        · have hs0 := hstep 0; have hs1 := hstep 1
          simp only [h1, ↓reduceIte] at hs0 hs1
          simp only [zeroLead1s, h1, ↓reduceIte, forcedDownSum, hs0, hs1]

/-- Bit-flip symmetry preserves `EagerCornerStep`. -/
theorem eagerCornerStep_comp {w S R : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hm : ∀ x y dv dh, mem (x.map flipLetter) (y.map flipLetter) dv dh ↔ mem x y dv dh)
    (hu : ∀ x y dv dh, u (x.map flipLetter) (y.map flipLetter) dv dh = u x y dv dh)
    {x y dv dh : List (Fin 2)} (h : EagerCornerStep w S R mem u x y dv dh) :
    EagerCornerStep w S R mem u (x.map flipLetter) (y.map flipLetter) dv dh := by
  have hsnoc : ∀ (l : List (Fin 2)) (b : Fin 2),
      l.map flipLetter ++ [b] = (l ++ [flipLetter b]).map flipLetter := fun l b => by
    simp [show flipLetter (flipLetter b) = b by revert b; decide]
  have hinv : ∀ b : Fin 2, flipLetter (flipLetter b) = b := fun b => by revert b; decide
  have f0 : flipLetter 0 = 1 := rfl
  have f1 : flipLetter 1 = 0 := rfl
  rcases h with ⟨x0, x', dv0, dv', rfl, rfl, hall, hineq⟩ | ⟨y0, y', dh0, dh', rfl, rfl, hall, hineq⟩
  · refine Or.inl ⟨flipLetter x0, x'.map flipLetter, dv0, dv', rfl, rfl, ?_, ?_⟩
    · intro b
      dsimp only []
      rw [hsnoc,
          show cornerRowArm b (y.map flipLetter) dh = cornerRowArm (flipLetter b) y dh by
            simpa [hinv] using cornerRowArm_comp (flipLetter b) y dh,
          show cornerRowCarry b (y.map flipLetter) dh = cornerRowCarry (flipLetter b) y dh by
            simpa [hinv] using cornerRowCarry_comp (flipLetter b) y dh,
          forcedRightAll_comp hm]
      exact hall (flipLetter b)
    · dsimp only [] at hineq ⊢
      rw [hu, hsnoc x' 0, hsnoc x' 1, f0, f1,
          show cornerRowArm 0 (y.map flipLetter) dh = cornerRowArm 1 y dh by
            simpa [f1] using cornerRowArm_comp 1 y dh,
          show cornerRowCarry 0 (y.map flipLetter) dh = cornerRowCarry 1 y dh by
            simpa [f1] using cornerRowCarry_comp 1 y dh,
          show cornerRowArm 1 (y.map flipLetter) dh = cornerRowArm 0 y dh by
            simpa [f0] using cornerRowArm_comp 0 y dh,
          show cornerRowCarry 1 (y.map flipLetter) dh = cornerRowCarry 0 y dh by
            simpa [f0] using cornerRowCarry_comp 0 y dh,
          forcedRightSum_comp hu, forcedRightSum_comp hu]
      have hcomm : 2 + (if dv0 = 0 then 0 else leadZeros (cornerRowArm 1 y dh) + 1) +
            (if dv0 = 0 then 0 else leadZeros (cornerRowArm 0 y dh) + 1) =
          2 + (if dv0 = 0 then 0 else leadZeros (cornerRowArm 0 y dh) + 1) +
            (if dv0 = 0 then 0 else leadZeros (cornerRowArm 1 y dh) + 1) := by omega
      rw [hcomm]; omega
  · refine Or.inr ⟨flipLetter y0, y'.map flipLetter, dh0, dh', rfl, rfl, ?_, ?_⟩
    · intro b
      dsimp only []
      rw [hsnoc,
          show cornerRowArm b (x.map flipLetter) dv = cornerRowArm (flipLetter b) x dv by
            simpa [hinv] using cornerRowArm_comp (flipLetter b) x dv,
          show cornerRowCarry b (x.map flipLetter) dv = cornerRowCarry (flipLetter b) x dv by
            simpa [hinv] using cornerRowCarry_comp (flipLetter b) x dv,
          forcedDownAll_comp hm]
      exact hall (flipLetter b)
    · dsimp only [] at hineq ⊢
      rw [hu, hsnoc y' 0, hsnoc y' 1, f0, f1,
          show cornerRowArm 0 (x.map flipLetter) dv = cornerRowArm 1 x dv by
            simpa [f1] using cornerRowArm_comp 1 x dv,
          show cornerRowCarry 0 (x.map flipLetter) dv = cornerRowCarry 1 x dv by
            simpa [f1] using cornerRowCarry_comp 1 x dv,
          show cornerRowArm 1 (x.map flipLetter) dv = cornerRowArm 0 x dv by
            simpa [f0] using cornerRowArm_comp 0 x dv,
          show cornerRowCarry 1 (x.map flipLetter) dv = cornerRowCarry 0 x dv by
            simpa [f0] using cornerRowCarry_comp 0 x dv,
          forcedDownSum_comp hu, forcedDownSum_comp hu]
      have hcomm : 2 + (if dh0 = 0 then 0 else leadZeros (cornerRowArm 1 x dv) + 1) +
            (if dh0 = 0 then 0 else leadZeros (cornerRowArm 0 x dv) + 1) =
          2 + (if dh0 = 0 then 0 else leadZeros (cornerRowArm 0 x dv) + 1) +
            (if dh0 = 0 then 0 else leadZeros (cornerRowArm 1 x dv) + 1) := by omega
      rw [hcomm]; omega

/-- Leg-swap symmetry preserves `EagerCornerStep`. -/
theorem eagerCornerStep_swap {w S R : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hm : ∀ x y dv dh, mem y x dh dv ↔ mem x y dv dh)
    (hu : ∀ x y dv dh, u y x dh dv = u x y dv dh)
    {x y dv dh : List (Fin 2)} (h : EagerCornerStep w S R mem u x y dv dh) :
    EagerCornerStep w S R mem u y x dh dv := by
  rcases h with ⟨x0, x', dv0, dv', rfl, rfl, hall, hineq⟩ | ⟨y0, y', dh0, dh', rfl, rfl, hall, hineq⟩
  · refine Or.inr ⟨x0, x', dv0, dv', rfl, rfl, ?_, ?_⟩
    · intro b
      dsimp only []
      rw [forcedRightAll_swap hm]
      exact hall b
    · dsimp only [] at hineq ⊢
      rw [hu (x0 :: x') y, forcedRightSum_swap hu, forcedRightSum_swap hu]
      exact hineq
  · refine Or.inl ⟨y0, y', dh0, dh', rfl, rfl, ?_, ?_⟩
    · intro b
      dsimp only []
      rw [← forcedRightAll_swap hm]
      exact hall b
    · dsimp only [] at hineq ⊢
      rw [hu x (y0 :: y'), ← forcedRightSum_swap hu, ← forcedRightSum_swap hu]
      exact hineq

/-- Two-sided `Lead1s` invariance preserves `EagerCornerStep`. -/
theorem eagerCornerStep_of_zeroLead1s {w S R : Nat}
    {mem : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Prop}
    {u : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat}
    (hm : ∀ x y dv dh, mem (zeroLead1s x dv) (zeroLead1s y dh) dv dh ↔ mem x y dv dh)
    (hu : ∀ x y dv dh, u (zeroLead1s x dv) (zeroLead1s y dh) dv dh = u x y dv dh)
    {x y dv dh : List (Fin 2)}
    (h : EagerCornerStep w S R mem u (zeroLead1s x dv) (zeroLead1s y dh) dv dh) :
    EagerCornerStep w S R mem u x y dv dh := by
  rcases h with ⟨x0, x', dv0, dv', hx, hdv, hall, hineq⟩ | ⟨y0, y', dh0, dh', hy, hdh, hall, hineq⟩
  · subst hdv
    cases x with
    | nil => simp [zeroLead1s] at hx
    | cons ax xtail =>
      have hxt : x' = if dv0 = 1 then zeroLead1s xtail dv' else xtail := by
        simp only [zeroLead1s] at hx
        by_cases h1 : dv0 = 1
        · simp only [h1, ↓reduceIte] at hx ⊢; cases hx; rfl
        · simp only [h1, ↓reduceIte] at hx ⊢; cases hx; rfl
      have hsub_x : ∀ b c : Fin 2,
          zeroLead1s (x' ++ [b]) (dv' ++ [c]) = zeroLead1s (xtail ++ [b]) (dv' ++ [c]) := by
        intro b c; rw [hxt]; split
        · exact zeroLead1s_snoc_preserve xtail dv' b c
        · rfl
      have hsub_y : ∀ b : Fin 2,
          zeroLead1s (zeroLead1s y dh) (cornerRowArm b (zeroLead1s y dh) dh) =
            zeroLead1s y (cornerRowArm b y dh) := by
        intro b; rw [cornerRowArm_zeroLead1s, zeroLead1s_cornerRowArm]
      have hcarry : ∀ b : Fin 2, cornerRowCarry b (zeroLead1s y dh) dh = cornerRowCarry b y dh :=
        fun b => cornerRowCarry_zeroLead1s b y dh
      have harm : ∀ b : Fin 2, cornerRowArm b (zeroLead1s y dh) dh = cornerRowArm b y dh :=
        fun b => cornerRowArm_zeroLead1s b y dh
      refine Or.inl ⟨ax, xtail, dv0, dv', rfl, rfl, ?_, ?_⟩
      · intro b
        dsimp only []
        have hb := hall b
        dsimp only [] at hb
        rw [← forcedRightAll_zeroLead1s hm] at hb ⊢
        rw [hsub_x, hsub_y, hcarry, harm] at hb
        exact hb
      · dsimp only [] at hineq ⊢
        rw [hu] at hineq
        have hsum_eq : ∀ b : Fin 2,
            forcedRightSum u (if dv0 = 0 then 0 else leadZeros (cornerRowArm b (zeroLead1s y dh) dh) + 1)
              (x' ++ [b]) (zeroLead1s y dh) (dv' ++ [cornerRowCarry b (zeroLead1s y dh) dh])
              (cornerRowArm b (zeroLead1s y dh) dh) =
            forcedRightSum u (if dv0 = 0 then 0 else leadZeros (cornerRowArm b y dh) + 1)
              (xtail ++ [b]) y (dv' ++ [cornerRowCarry b y dh]) (cornerRowArm b y dh) := by
          intro b
          rw [← forcedRightSum_zeroLead1s hu, ← forcedRightSum_zeroLead1s hu _ (xtail ++ [b])]
          rw [hsub_x, hsub_y, hcarry, harm]
        rw [hsum_eq 0, hsum_eq 1, harm 0, harm 1] at hineq
        exact hineq
  · subst hdh
    cases y with
    | nil => simp [zeroLead1s] at hy
    | cons ay ytail =>
      have hyt : y' = if dh0 = 1 then zeroLead1s ytail dh' else ytail := by
        simp only [zeroLead1s] at hy
        by_cases h1 : dh0 = 1
        · simp only [h1, ↓reduceIte] at hy ⊢; cases hy; rfl
        · simp only [h1, ↓reduceIte] at hy ⊢; cases hy; rfl
      have hsub_y : ∀ b c : Fin 2,
          zeroLead1s (y' ++ [b]) (dh' ++ [c]) = zeroLead1s (ytail ++ [b]) (dh' ++ [c]) := by
        intro b c; rw [hyt]; split
        · exact zeroLead1s_snoc_preserve ytail dh' b c
        · rfl
      have hsub_x : ∀ b : Fin 2,
          zeroLead1s (zeroLead1s x dv) (cornerRowArm b (zeroLead1s x dv) dv) =
            zeroLead1s x (cornerRowArm b x dv) := by
        intro b; rw [cornerRowArm_zeroLead1s, zeroLead1s_cornerRowArm]
      have hcarry : ∀ b : Fin 2, cornerRowCarry b (zeroLead1s x dv) dv = cornerRowCarry b x dv :=
        fun b => cornerRowCarry_zeroLead1s b x dv
      have harm : ∀ b : Fin 2, cornerRowArm b (zeroLead1s x dv) dv = cornerRowArm b x dv :=
        fun b => cornerRowArm_zeroLead1s b x dv
      refine Or.inr ⟨ay, ytail, dh0, dh', rfl, rfl, ?_, ?_⟩
      · intro b
        dsimp only []
        have hb := hall b
        dsimp only [] at hb
        rw [← forcedDownAll_zeroLead1s hm] at hb ⊢
        rw [hsub_x, hsub_y, hcarry, harm] at hb
        exact hb
      · dsimp only [] at hineq ⊢
        rw [hu] at hineq
        have hsum_eq : ∀ b : Fin 2,
            forcedDownSum u (if dh0 = 0 then 0 else leadZeros (cornerRowArm b (zeroLead1s x dv) dv) + 1)
              (zeroLead1s x dv) (y' ++ [b]) (cornerRowArm b (zeroLead1s x dv) dv)
              (dh' ++ [cornerRowCarry b (zeroLead1s x dv) dv]) =
            forcedDownSum u (if dh0 = 0 then 0 else leadZeros (cornerRowArm b x dv) + 1)
              x (ytail ++ [b]) (cornerRowArm b x dv) (dh' ++ [cornerRowCarry b x dv]) := by
          intro b
          rw [← forcedDownSum_zeroLead1s hu, ← forcedDownSum_zeroLead1s hu _ x]
          rw [hsub_x, hsub_y, hcarry, harm]
        rw [hsum_eq 0, hsum_eq 1, harm 0, harm 1] at hineq
        exact hineq

/-! ### Bit-vector leading zeros and forced-chain evaluators -/

/-- Number of trailing `0`-bits (leading `0`s of the list) in a `fuel`-bit `Nat`. -/
def leadZerosNat : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, d => Nat.rec (motive := fun _ => Nat) (Nat.succ (leadZerosNat f (Nat.div d 2)))
      (fun _ _ => 0) (Nat.mod d 2)

theorem leadZerosNat_enc : ∀ (d : List (Fin 2)), leadZerosNat d.length (enc d) = leadZeros d
  | [] => rfl
  | a :: rest => by
    simp only [List.length_cons, leadZerosNat, leadZeros, enc_cons]
    have ha := a.isLt
    have hmod : (a.val + 2 * enc rest) % 2 = a.val := by omega
    have hdiv : (a.val + 2 * enc rest) / 2 = enc rest := by omega
    change Nat.rec (motive := fun _ => Nat) (Nat.succ (leadZerosNat rest.length ((a.val + 2 * enc rest) / 2)))
      (fun _ _ => 0) ((a.val + 2 * enc rest) % 2) = _
    rw [hmod, hdiv]
    by_cases h0 : a = 0
    · subst h0
      simp only [Fin.val_zero, ↓reduceIte]
      change (leadZerosNat rest.length (enc rest)).succ = 1 + leadZeros rest
      rw [leadZerosNat_enc rest]; omega
    · have h1 : a = 1 := by omega
      subst h1
      simp only [Fin.val_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      rfl

/-- Evaluate `r` forced `RIGHT` moves in bit-vectors. Returns `0` if any leaf is absent from `T`,
or `1 + forcedRightSum` if all `2 ^ r` leaves are present. Evaluated by the kernel. -/
noncomputable def evalForcedRight (w3 bk wb M L P mask H : Nat) (T : Trie) :
    Nat → Nat → Nat → Nat → Nat → Nat
  | 0, x, y, dv, dh =>
    Nat.rec (motive := fun _ => Nat) 0 (fun a _ => Nat.succ (Nat.shiftRight (Nat.succ a) 2))
      (lookCanonF w3 bk wb M L P mask T x y dv dh)
  | r + 1, x, y, dv, dh =>
    litApply (fun xv => litApply (fun yv => litApply (fun dvv => litApply (fun dhv =>
      let y' := Nat.div yv 2
      let dh' := Nat.div dhv 2
      let mx := Nat.sub mask xv
      let a := evalForcedRight w3 bk wb M L P mask H T r xv y'
        (rawRow mask xv dvv) (Nat.add dh' (Nat.mul H (rawCarry P mask xv dvv)))
      Nat.rec (motive := fun _ => Nat) 0 (fun ap _ =>
        let b := evalForcedRight w3 bk wb M L P mask H T r xv (Nat.add y' H)
          (rawRow mask mx dvv) (Nat.add dh' (Nat.mul H (rawCarry P mask mx dvv)))
        Nat.rec (motive := fun _ => Nat) 0 (fun bp _ => Nat.add ap (Nat.succ bp)) b) a)
      dh) dv) y) x

/-- Evaluate `r` forced `DOWN` moves in bit-vectors. Returns `0` if any leaf is absent from `T`,
or `1 + forcedDownSum` if all `2 ^ r` leaves are present. Evaluated by the kernel. -/
noncomputable def evalForcedDown (w3 bk wb M L P mask H : Nat) (T : Trie) :
    Nat → Nat → Nat → Nat → Nat → Nat
  | 0, x, y, dv, dh =>
    Nat.rec (motive := fun _ => Nat) 0 (fun a _ => Nat.succ (Nat.shiftRight (Nat.succ a) 2))
      (lookCanonF w3 bk wb M L P mask T x y dv dh)
  | r + 1, x, y, dv, dh =>
    litApply (fun xv => litApply (fun yv => litApply (fun dvv => litApply (fun dhv =>
      let x' := Nat.div xv 2
      let dv' := Nat.div dvv 2
      let my := Nat.sub mask yv
      let a := evalForcedDown w3 bk wb M L P mask H T r x' yv
        (Nat.add dv' (Nat.mul H (rawCarry P mask yv dhv))) (rawRow mask yv dhv)
      Nat.rec (motive := fun _ => Nat) 0 (fun ap _ =>
        let b := evalForcedDown w3 bk wb M L P mask H T r (Nat.add x' H) yv
          (Nat.add dv' (Nat.mul H (rawCarry P mask my dhv))) (rawRow mask my dhv)
        Nat.rec (motive := fun _ => Nat) 0 (fun bp _ => Nat.add ap (Nat.succ bp)) b) a)
      dh) dv) y) x

private theorem enc_snoc_ef (l : List (Fin 2)) (b : Fin 2) :
    enc (l ++ [b]) = enc l + 2 ^ l.length * b.val := by
  rw [enc_append]; simp

private theorem evalForcedRight_spec {w w3 bk wb M L P mask H : Nat} {T : Trie}
    (hw : 1 ≤ w) (hP : P = 2 ^ w) (hmask : mask = P - 1) (hH : H = 2 ^ (w - 1)) :
    ∀ r x y dv dh,
      x.length = w → y.length = w → dv.length = w → dh.length = w →
      evalForcedRight w3 bk wb M L P mask H T r (enc x) (enc y) (enc dv) (enc dh) ≠ 0 →
      forcedRightAll (memCorner w w3 bk wb M L P mask T) r x y dv dh ∧
      evalForcedRight w3 bk wb M L P mask H T r (enc x) (enc y) (enc dv) (enc dh) =
        forcedRightSum (uCorner w3 bk wb M L P mask T) r x y dv dh + 1
  | 0, x, y, dv, dh, hx, hy, hdv, hdh, hne => by
    unfold evalForcedRight at hne ⊢
    rw [lookCanonF_eq] at hne ⊢
    cases hlk : lookCanon w3 bk wb M L P mask T (enc x) (enc y) (enc dv) (enc dh) with
    | zero => rw [hlk] at hne; exact absurd rfl hne
    | succ a =>
      refine ⟨⟨hx, hy, hdv, hdh, by rw [hlk]; exact Nat.succ_ne_zero a⟩, ?_⟩
      simp only [forcedRightSum, uCorner, hlk]
      change (Nat.shiftRight (a + 1) 2) + 1 = (a + 1) / 4 + 1
      have shr : Nat.shiftRight (a + 1) 2 = (a + 1) / 4 := Nat.shiftRight_eq_div_pow (a + 1) 2
      rw [shr]
  | r + 1, x, y, dv, dh, hx, hy, hdv, hdh, hne => by
    cases y with
    | nil => simp at hy; omega
    | cons y0 y' =>
      cases dh with
      | nil => simp at hdh; omega
      | cons dh0 dh' =>
        have hy' : y'.length = w - 1 := by simp at hy; omega
        have hdh' : dh'.length = w - 1 := by simp at hdh; omega
        have hx_dv : x.length = dv.length := by omega
        have hyd : ∀ b : Fin 2, (y' ++ [b]).length = w := fun b => by simp; omega
        have hdhd : ∀ b : Fin 2, (dh' ++ [cornerRowCarry b x dv]).length = w := fun b => by simp; omega
        have hndv : ∀ b : Fin 2, (cornerRowArm b x dv).length = w := fun b => by
          rw [cornerRowArm_length b hx_dv, hx]
        have ey_div : enc (y0 :: y') / 2 = enc y' := by
          have := y0.isLt; show (y0.val + 2 * enc y') / 2 = enc y'; omega
        have edh_div : enc (dh0 :: dh') / 2 = enc dh' := by
          have := dh0.isLt; show (dh0.val + 2 * enc dh') / 2 = enc dh'; omega
        have h_y0 : enc (y' ++ [0]) = enc y' := by rw [enc_snoc_ef]; simp
        have h_y1 : enc (y' ++ [1]) = enc y' + H := by rw [enc_snoc_ef, hy', ← hH]; simp
        have h_ndv0 : rawRow mask (enc x) (enc dv) = enc (cornerRowArm 0 x dv) := by
          rw [hmask, hP, ← hx, ← enc_cornerRowArm_zero x dv hx_dv]
        have h_ndv1 : rawRow mask (mask - enc x) (enc dv) = enc (cornerRowArm 1 x dv) := by
          rw [hmask, hP, ← hx, ← enc_cornerRowArm_one x dv hx_dv]
        have h_c0 : rawCarry P mask (enc x) (enc dv) = (cornerRowCarry 0 x dv).val := by
          rw [hmask, hP, ← hx, ← cornerRowCarry_zero x dv hx_dv, cornerRowCarry_val 0 hx_dv]
        have h_c1 : rawCarry P mask (mask - enc x) (enc dv) = (cornerRowCarry 1 x dv).val := by
          rw [hmask, hP, ← hx, ← cornerRowCarry_one x dv hx_dv, cornerRowCarry_val 1 hx_dv]
        have h_dh0 : enc (dh' ++ [cornerRowCarry 0 x dv]) = enc dh' + H * (cornerRowCarry 0 x dv).val := by
          rw [enc_snoc_ef, hdh', ← hH]
        have h_dh1 : enc (dh' ++ [cornerRowCarry 1 x dv]) = enc dh' + H * (cornerRowCarry 1 x dv).val := by
          rw [enc_snoc_ef, hdh', ← hH]
        unfold evalForcedRight at hne ⊢
        rw [litApply_eq, litApply_eq, litApply_eq, litApply_eq] at hne ⊢
        change Nat.rec (motive := fun _ => Nat) 0 (fun ap _ =>
          Nat.rec (motive := fun _ => Nat) 0 (fun bp _ => Nat.add ap (Nat.succ bp))
            (evalForcedRight w3 bk wb M L P mask H T r (enc x) (enc (y0 :: y') / 2 + H)
              (rawRow mask (mask - enc x) (enc dv))
              (enc (dh0 :: dh') / 2 + H * rawCarry P mask (mask - enc x) (enc dv))))
          (evalForcedRight w3 bk wb M L P mask H T r (enc x) (enc (y0 :: y') / 2)
            (rawRow mask (enc x) (enc dv))
            (enc (dh0 :: dh') / 2 + H * rawCarry P mask (enc x) (enc dv))) ≠ 0 at hne
        rw [ey_div, edh_div, ← h_y1, ← h_y0, h_ndv0, h_ndv1, h_c0, h_c1, ← h_dh0, ← h_dh1] at hne
        cases ha : evalForcedRight w3 bk wb M L P mask H T r (enc x) (enc (y' ++ [0]))
            (enc (cornerRowArm 0 x dv)) (enc (dh' ++ [cornerRowCarry 0 x dv])) with
        | zero => rw [ha] at hne; exact absurd rfl hne
        | succ ap =>
          rw [ha] at hne
          cases hb : evalForcedRight w3 bk wb M L P mask H T r (enc x) (enc (y' ++ [1]))
              (enc (cornerRowArm 1 x dv)) (enc (dh' ++ [cornerRowCarry 1 x dv])) with
          | zero => rw [hb] at hne; exact absurd rfl hne
          | succ bp =>
            have ih0 := evalForcedRight_spec hw hP hmask hH r x (y' ++ [0]) (cornerRowArm 0 x dv)
              (dh' ++ [cornerRowCarry 0 x dv]) hx (hyd 0) (hndv 0) (hdhd 0) (by rw [ha]; exact Nat.succ_ne_zero ap)
            have ih1 := evalForcedRight_spec hw hP hmask hH r x (y' ++ [1]) (cornerRowArm 1 x dv)
              (dh' ++ [cornerRowCarry 1 x dv]) hx (hyd 1) (hndv 1) (hdhd 1) (by rw [hb]; exact Nat.succ_ne_zero bp)
            refine ⟨fun b => ?_, ?_⟩
            · rcases (by revert b; decide : b = 0 ∨ b = 1) with rfl | rfl
              · exact ih0.1
              · exact ih1.1
            · change Nat.rec (motive := fun _ => Nat) 0 (fun ap' _ =>
                Nat.rec (motive := fun _ => Nat) 0 (fun bp' _ => Nat.add ap' (Nat.succ bp'))
                  (evalForcedRight w3 bk wb M L P mask H T r (enc x) (enc (y0 :: y') / 2 + H)
                    (rawRow mask (mask - enc x) (enc dv))
                    (enc (dh0 :: dh') / 2 + H * rawCarry P mask (mask - enc x) (enc dv))))
                (evalForcedRight w3 bk wb M L P mask H T r (enc x) (enc (y0 :: y') / 2)
                  (rawRow mask (enc x) (enc dv))
                  (enc (dh0 :: dh') / 2 + H * rawCarry P mask (enc x) (enc dv))) = _
              rw [ey_div, edh_div, ← h_y1, ← h_y0, h_ndv0, h_ndv1, h_c0, h_c1, ← h_dh0, ← h_dh1, ha, hb]
              simp only [forcedRightSum]
              rw [ha] at ih0; rw [hb] at ih1
              change ap + (bp + 1) = _
              omega

private theorem evalForcedDown_spec {w w3 bk wb M L P mask H : Nat} {T : Trie}
    (hw : 1 ≤ w) (hP : P = 2 ^ w) (hmask : mask = P - 1) (hH : H = 2 ^ (w - 1)) :
    ∀ r x y dv dh,
      x.length = w → y.length = w → dv.length = w → dh.length = w →
      evalForcedDown w3 bk wb M L P mask H T r (enc x) (enc y) (enc dv) (enc dh) ≠ 0 →
      forcedDownAll (memCorner w w3 bk wb M L P mask T) r x y dv dh ∧
      evalForcedDown w3 bk wb M L P mask H T r (enc x) (enc y) (enc dv) (enc dh) =
        forcedDownSum (uCorner w3 bk wb M L P mask T) r x y dv dh + 1
  | 0, x, y, dv, dh, hx, hy, hdv, hdh, hne => by
    unfold evalForcedDown at hne ⊢
    rw [lookCanonF_eq] at hne ⊢
    cases hlk : lookCanon w3 bk wb M L P mask T (enc x) (enc y) (enc dv) (enc dh) with
    | zero => rw [hlk] at hne; exact absurd rfl hne
    | succ a =>
      refine ⟨⟨hx, hy, hdv, hdh, by rw [hlk]; exact Nat.succ_ne_zero a⟩, ?_⟩
      simp only [forcedDownSum, uCorner, hlk]
      change (Nat.shiftRight (a + 1) 2) + 1 = (a + 1) / 4 + 1
      have shr : Nat.shiftRight (a + 1) 2 = (a + 1) / 4 := Nat.shiftRight_eq_div_pow (a + 1) 2
      rw [shr]
  | r + 1, x, y, dv, dh, hx, hy, hdv, hdh, hne => by
    cases x with
    | nil => simp at hx; omega
    | cons x0 x' =>
      cases dv with
      | nil => simp at hdv; omega
      | cons dv0 dv' =>
        have hx' : x'.length = w - 1 := by simp at hx; omega
        have hdv' : dv'.length = w - 1 := by simp at hdv; omega
        have hy_dh : y.length = dh.length := by omega
        have hxd : ∀ b : Fin 2, (x' ++ [b]).length = w := fun b => by simp; omega
        have hdvd : ∀ b : Fin 2, (dv' ++ [cornerRowCarry b y dh]).length = w := fun b => by simp; omega
        have hndh : ∀ b : Fin 2, (cornerRowArm b y dh).length = w := fun b => by
          rw [cornerRowArm_length b hy_dh, hy]
        have ex_div : enc (x0 :: x') / 2 = enc x' := by
          have := x0.isLt; show (x0.val + 2 * enc x') / 2 = enc x'; omega
        have edv_div : enc (dv0 :: dv') / 2 = enc dv' := by
          have := dv0.isLt; show (dv0.val + 2 * enc dv') / 2 = enc dv'; omega
        have h_x0 : enc (x' ++ [0]) = enc x' := by rw [enc_snoc_ef]; simp
        have h_x1 : enc (x' ++ [1]) = enc x' + H := by rw [enc_snoc_ef, hx', ← hH]; simp
        have h_ndh0 : rawRow mask (enc y) (enc dh) = enc (cornerRowArm 0 y dh) := by
          rw [hmask, hP, ← hy, ← enc_cornerRowArm_zero y dh hy_dh]
        have h_ndh1 : rawRow mask (mask - enc y) (enc dh) = enc (cornerRowArm 1 y dh) := by
          rw [hmask, hP, ← hy, ← enc_cornerRowArm_one y dh hy_dh]
        have h_c0 : rawCarry P mask (enc y) (enc dh) = (cornerRowCarry 0 y dh).val := by
          rw [hmask, hP, ← hy, ← cornerRowCarry_zero y dh hy_dh, cornerRowCarry_val 0 hy_dh]
        have h_c1 : rawCarry P mask (mask - enc y) (enc dh) = (cornerRowCarry 1 y dh).val := by
          rw [hmask, hP, ← hy, ← cornerRowCarry_one y dh hy_dh, cornerRowCarry_val 1 hy_dh]
        have h_dv0 : enc (dv' ++ [cornerRowCarry 0 y dh]) = enc dv' + H * (cornerRowCarry 0 y dh).val := by
          rw [enc_snoc_ef, hdv', ← hH]
        have h_dv1 : enc (dv' ++ [cornerRowCarry 1 y dh]) = enc dv' + H * (cornerRowCarry 1 y dh).val := by
          rw [enc_snoc_ef, hdv', ← hH]
        unfold evalForcedDown at hne ⊢
        rw [litApply_eq, litApply_eq, litApply_eq, litApply_eq] at hne ⊢
        change Nat.rec (motive := fun _ => Nat) 0 (fun ap _ =>
          Nat.rec (motive := fun _ => Nat) 0 (fun bp _ => Nat.add ap (Nat.succ bp))
            (evalForcedDown w3 bk wb M L P mask H T r (enc (x0 :: x') / 2 + H) (enc y)
              (enc (dv0 :: dv') / 2 + H * rawCarry P mask (mask - enc y) (enc dh))
              (rawRow mask (mask - enc y) (enc dh))))
          (evalForcedDown w3 bk wb M L P mask H T r (enc (x0 :: x') / 2) (enc y)
            (enc (dv0 :: dv') / 2 + H * rawCarry P mask (enc y) (enc dh))
            (rawRow mask (enc y) (enc dh))) ≠ 0 at hne
        rw [ex_div, edv_div, ← h_x1, ← h_x0, h_ndh0, h_ndh1, h_c0, h_c1, ← h_dv0, ← h_dv1] at hne
        cases ha : evalForcedDown w3 bk wb M L P mask H T r (enc (x' ++ [0])) (enc y)
            (enc (dv' ++ [cornerRowCarry 0 y dh])) (enc (cornerRowArm 0 y dh)) with
        | zero => rw [ha] at hne; exact absurd rfl hne
        | succ ap =>
          rw [ha] at hne
          cases hb : evalForcedDown w3 bk wb M L P mask H T r (enc (x' ++ [1])) (enc y)
              (enc (dv' ++ [cornerRowCarry 1 y dh])) (enc (cornerRowArm 1 y dh)) with
          | zero => rw [hb] at hne; exact absurd rfl hne
          | succ bp =>
            have ih0 := evalForcedDown_spec hw hP hmask hH r (x' ++ [0]) y
              (dv' ++ [cornerRowCarry 0 y dh]) (cornerRowArm 0 y dh) (hxd 0) hy (hdvd 0) (hndh 0)
              (by rw [ha]; exact Nat.succ_ne_zero ap)
            have ih1 := evalForcedDown_spec hw hP hmask hH r (x' ++ [1]) y
              (dv' ++ [cornerRowCarry 1 y dh]) (cornerRowArm 1 y dh) (hxd 1) hy (hdvd 1) (hndh 1)
              (by rw [hb]; exact Nat.succ_ne_zero bp)
            refine ⟨fun b => ?_, ?_⟩
            · rcases (by revert b; decide : b = 0 ∨ b = 1) with rfl | rfl
              · exact ih0.1
              · exact ih1.1
            · change Nat.rec (motive := fun _ => Nat) 0 (fun ap' _ =>
                Nat.rec (motive := fun _ => Nat) 0 (fun bp' _ => Nat.add ap' (Nat.succ bp'))
                  (evalForcedDown w3 bk wb M L P mask H T r (enc (x0 :: x') / 2 + H) (enc y)
                    (enc (dv0 :: dv') / 2 + H * rawCarry P mask (mask - enc y) (enc dh))
                    (rawRow mask (mask - enc y) (enc dh))))
                (evalForcedDown w3 bk wb M L P mask H T r (enc (x0 :: x') / 2) (enc y)
                  (enc (dv0 :: dv') / 2 + H * rawCarry P mask (enc y) (enc dh))
                  (rawRow mask (enc y) (enc dh))) = _
              rw [ex_div, edv_div, ← h_x1, ← h_x0, h_ndh0, h_ndh1, h_c0, h_c1, ← h_dv0, ← h_dv1, ha, hb]
              simp only [forcedDownSum]
              rw [ha] at ih0; rw [hb] at ih1
              change ap + (bp + 1) = _
              omega

/-! ### Eager step check (`stepEagerCorner`) and certificate extraction -/

/-- Exact integer check of (4.6) from encoded leaf sums `s0, s1` (`0` = missing leaf, `a + 1` = sum `a`). -/
noncomputable def eagerFin (w P P2w S R rew L0 L1 val s0 s1 : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun a0 _ =>
    Nat.rec (motive := fun _ => Nat) 1 (fun a1 _ =>
      Nat.sub
        (Nat.add (Nat.mul P2w (Nat.shiftRight val 2))
          (Nat.mul (Nat.mul (Nat.add (Nat.add 2 L0) L1) P) R))
        (Nat.add (Nat.add (Nat.mul (Nat.mul P2w rew) S)
          (Nat.mul (Nat.pow 2 (Nat.sub w L0)) a0))
          (Nat.mul (Nat.pow 2 (Nat.sub w L1)) a1)))
      s1) s0

private theorem eagerFin_spec {w P P2w S R rew L0 L1 val s0 s1 : Nat}
    (hP : P = 2 ^ w) (hP2w : P2w = 2 ^ (w + 1))
    (h : eagerFin w P P2w S R rew L0 L1 val s0 s1 = 0) :
    s0 ≠ 0 ∧ s1 ≠ 0 ∧
    2 ^ (w + 1) * (val / 4) + (2 + L0 + L1) * 2 ^ w * R ≤
      2 ^ (w + 1) * rew * S + 2 ^ (w - L0) * (s0 - 1) + 2 ^ (w - L1) * (s1 - 1) := by
  unfold eagerFin at h
  cases s0 with
  | zero => exact absurd h Nat.one_ne_zero
  | succ a0 =>
    cases s1 with
    | zero => exact absurd h Nat.one_ne_zero
    | succ a1 =>
      have shr : Nat.shiftRight val 2 = val / 4 := Nat.shiftRight_eq_div_pow val 2
      have h' : (P2w * (val / 4) + (2 + L0 + L1) * P * R) -
          (P2w * rew * S + 2 ^ (w - L0) * a0 + 2 ^ (w - L1) * a1) = 0 := by
        rw [← shr]; exact h
      rw [hP, hP2w] at h'
      exact ⟨Nat.succ_ne_zero a0, Nat.succ_ne_zero a1, Nat.sub_eq_zero_iff_le.mp h'⟩

/-- Check of eager `DOWN` macro-move (`mv = 1`). Evaluated by the kernel. -/
noncomputable def eagerDownMv (w w3 bk S R wb M L P P2w mask H : Nat) (T : Trie)
    (dv dh x y val : Nat) : Nat :=
  litApply (fun dvv => litApply (fun dhv => litApply (fun xv => litApply (fun yv =>
    let rew := Nat.mod dvv 2
    let dv' := Nat.div dvv 2
    let x' := Nat.div xv 2
    let my := Nat.sub mask yv
    let ndh0 := rawRow mask yv dhv
    let ndh1 := rawRow mask my dhv
    let ndv0 := Nat.add dv' (Nat.mul H (rawCarry P mask yv dhv))
    let ndv1 := Nat.add dv' (Nat.mul H (rawCarry P mask my dhv))
    let L0 := Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => Nat.succ (leadZerosNat w ndh0)) rew
    let L1 := Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => Nat.succ (leadZerosNat w ndh1)) rew
    litApply (fun l0 => litApply (fun l1 =>
      let s0 := evalForcedRight w3 bk wb M L P mask H T l0 x' yv ndv0 ndh0
      let s1 := evalForcedRight w3 bk wb M L P mask H T l1 (Nat.add x' H) yv ndv1 ndh1
      eagerFin w P P2w S R rew l0 l1 val s0 s1) L1) L0)
    y) x) dh) dv

/-- Check of eager `RIGHT` macro-move (`mv = 2`). Evaluated by the kernel. -/
noncomputable def eagerRightMv (w w3 bk S R wb M L P P2w mask H : Nat) (T : Trie)
    (dv dh x y val : Nat) : Nat :=
  litApply (fun dvv => litApply (fun dhv => litApply (fun xv => litApply (fun yv =>
    let rew := Nat.mod dhv 2
    let dh' := Nat.div dhv 2
    let y' := Nat.div yv 2
    let mx := Nat.sub mask xv
    let ndv0 := rawRow mask xv dvv
    let ndv1 := rawRow mask mx dvv
    let ndh0 := Nat.add dh' (Nat.mul H (rawCarry P mask xv dvv))
    let ndh1 := Nat.add dh' (Nat.mul H (rawCarry P mask mx dvv))
    let L0 := Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => Nat.succ (leadZerosNat w ndv0)) rew
    let L1 := Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => Nat.succ (leadZerosNat w ndv1)) rew
    litApply (fun l0 => litApply (fun l1 =>
      let s0 := evalForcedDown w3 bk wb M L P mask H T l0 xv y' ndv0 ndh0
      let s1 := evalForcedDown w3 bk wb M L P mask H T l1 xv (Nat.add y' H) ndv1 ndh1
      eagerFin w P P2w S R rew l0 l1 val s0 s1) L1) L0)
    y) x) dh) dv

/-- Fast check of a single stored balanced state in `ChunkA`. Evaluated by the kernel. -/
noncomputable def stepEagerCorner (w w3 bk S R K wb M L P P2 P2w mask H : Nat) (T : Trie)
    (keyA tlo _par i val : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) val (fun m _ =>
    Nat.add (Nat.sub (Nat.shiftRight val 2) K)
      (Nat.rec (motive := fun _ => Nat)
        (eagerDownMv w w3 bk S R wb M L P P2w mask H T
          (Nat.mod keyA P) (Nat.mod (Nat.div keyA P) P) (Nat.div keyA P2)
          (Nat.add tlo (Nat.mul L i)) val)
        (fun m _ =>
          Nat.rec (motive := fun _ => Nat)
            (eagerRightMv w w3 bk S R wb M L P P2w mask H T
              (Nat.mod keyA P) (Nat.mod (Nat.div keyA P) P) (Nat.div keyA P2)
              (Nat.add tlo (Nat.mul L i)) val)
            (fun _ _ => 1) m) m))
    (Nat.mod val 4)

theorem stepEagerCorner_zero (w w3 bk S R K wb M L P P2 P2w mask H : Nat) (T : Trie)
    (keyA tlo par i : Nat) :
    stepEagerCorner w w3 bk S R K wb M L P P2 P2w mask H T keyA tlo par i 0 = 0 := rfl

private theorem eager_rec3 {val bd a c m : Nat}
    (h : Nat.rec (motive := fun _ => Nat) val (fun m _ => Nat.add bd
      (Nat.rec (motive := fun _ => Nat) a (fun m _ =>
        Nat.rec (motive := fun _ => Nat) c (fun _ _ => 1) m) m)) m = 0) (hv : val ≠ 0) :
    bd = 0 ∧ ((m = 1 ∧ a = 0) ∨ (m = 2 ∧ c = 0)) := by
  rcases m with _ | _ | _ | _
  · exact absurd h hv
  · obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.mp (h : bd + a = 0)
    exact ⟨h0, Or.inl ⟨rfl, h1⟩⟩
  · obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.mp (h : bd + c = 0)
    exact ⟨h0, Or.inr ⟨rfl, h1⟩⟩
  · exact absurd (Nat.add_eq_zero_iff.mp (h : bd + 1 = 0)).2 Nat.one_ne_zero

private theorem eagerStep_of_stored {w w3 bk S R K wb M L P P2 P2w mask H : Nat} {T : Trie}
    (hw : 1 ≤ w) (hP : P = 2 ^ w) (hP2 : P2 = P * P) (hP2w : P2w = 2 ^ (w + 1))
    (hmask : mask = P - 1) (hH : H = 2 ^ (w - 1))
    {x y dv dh : List (Fin 2)}
    (hx : x.length = w) (hy : y.length = w) (hdv : dv.length = w) (hdh : dh.length = w)
    (hcanon : canon3 P mask (enc x) (enc y) (enc dv) (enc dh) = (enc dv, enc dh, enc x * P + enc y))
    (hpos : lookT w3 bk wb M L T (enc dv + P * (enc dh + P * enc x)) (enc y) ≠ 0)
    (hstep : stepEagerCorner w w3 bk S R K wb M L P P2 P2w mask H T
      (enc dv + P * (enc dh + P * enc x)) (enc y % L) (enc y / L % 2) (enc y / L)
      (lookT w3 bk wb M L T (enc dv + P * (enc dh + P * enc x)) (enc y)) = 0) :
    uCorner w3 bk wb M L P mask T x y dv dh ≤ K ∧
    EagerCornerStep w S R (memCorner w w3 bk wb M L P mask T) (uCorner w3 bk wb M L P mask T) x y dv dh := by
  have hPpos : 0 < P := hP ▸ Nat.pow_pos (by omega)
  have hdv_lt : enc dv < P := hP ▸ hdv ▸ enc_lt dv
  have hdh_lt : enc dh < P := hP ▸ hdh ▸ enc_lt dh
  have hx_lt : enc x < P := hP ▸ hx ▸ enc_lt x
  have hy_lt : enc y < P := hP ▸ hy ▸ enc_lt y
  let keyA := enc dv + P * (enc dh + P * enc x)
  let val := lookT w3 bk wb M L T keyA (enc y)
  have hlook_eq : lookCanon w3 bk wb M L P mask T (enc x) (enc y) (enc dv) (enc dh) = val := by
    unfold lookCanon
    rw [hcanon]
    change lookT w3 bk wb M L T (enc dv + P * (enc dh + P * ((enc x * P + enc y) / P)))
      ((enc x * P + enc y) % P) = val
    rw [Nat.mul_comm (enc x) P, Nat.mul_add_div hPpos, Nat.div_eq_of_lt hy_lt, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hy_lt]
  have hk_dv : keyA % P = enc dv := by
    show (enc dv + P * (enc dh + P * enc x)) % P = enc dv
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdv_lt]
  have hk_dh : (keyA / P) % P = enc dh := by
    have hd1 : keyA / P = enc dh + P * enc x := by
      show (enc dv + P * (enc dh + P * enc x)) / P = enc dh + P * enc x
      rw [Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hdv_lt, Nat.zero_add]
    rw [hd1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdh_lt]
  have hk_x : keyA / P2 = enc x := by
    have hd1 : keyA / P = enc dh + P * enc x := by
      show (enc dv + P * (enc dh + P * enc x)) / P = enc dh + P * enc x
      rw [Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hdv_lt, Nat.zero_add]
    rw [hP2, ← Nat.div_div_eq_div_mul, hd1, Nat.add_mul_div_left _ _ hPpos,
        Nat.div_eq_of_lt hdh_lt, Nat.zero_add]
  have hy_rec : enc y % L + L * (enc y / L) = enc y := Nat.mod_add_div (enc y) L
  obtain ⟨hK, hmv⟩ := eager_rec3 (m := Nat.mod val 4) hstep hpos
  have hK' : uCorner w3 bk wb M L P mask T x y dv dh ≤ K := by
    unfold uCorner
    rw [hlook_eq]
    have shr : Nat.shiftRight val 2 = val / 4 := Nat.shiftRight_eq_div_pow val 2
    rw [shr] at hK
    have : val / 4 - K = 0 := hK
    omega
  refine ⟨hK', ?_⟩
  rcases hmv with ⟨_, hdown⟩ | ⟨_, hright⟩
  · -- Eager DOWN macro-move
    cases x with
    | nil => simp at hx; omega
    | cons x0 x' =>
      cases dv with
      | nil => simp at hdv; omega
      | cons dv0 dv' =>
        have hx' : x'.length = w - 1 := by simp at hx; omega
        have hdv' : dv'.length = w - 1 := by simp at hdv; omega
        have hy_dh : y.length = dh.length := by omega
        have hxd : ∀ b : Fin 2, (x' ++ [b]).length = w := fun b => by simp; omega
        have hdvd : ∀ b : Fin 2, (dv' ++ [cornerRowCarry b y dh]).length = w := fun b => by simp; omega
        have hndh : ∀ b : Fin 2, (cornerRowArm b y dh).length = w := fun b => by
          rw [cornerRowArm_length b hy_dh, hy]
        have hx0_lt := x0.isLt
        have hdv0_lt := dv0.isLt
        have edv_mod : enc (dv0 :: dv') % 2 = dv0.val := by
          show (dv0.val + 2 * enc dv') % 2 = dv0.val; omega
        have edv_div : enc (dv0 :: dv') / 2 = enc dv' := by
          show (dv0.val + 2 * enc dv') / 2 = enc dv'; omega
        have ex_div : enc (x0 :: x') / 2 = enc x' := by
          show (x0.val + 2 * enc x') / 2 = enc x'; omega
        have h_x0 : enc (x' ++ [0]) = enc x' := by rw [enc_snoc_ef]; simp
        have h_x1 : enc (x' ++ [1]) = enc x' + H := by rw [enc_snoc_ef, hx', ← hH]; simp
        have h_ndh0 : rawRow mask (enc y) (enc dh) = enc (cornerRowArm 0 y dh) := by
          rw [hmask, hP, ← hy, ← enc_cornerRowArm_zero y dh hy_dh]
        have h_ndh1 : rawRow mask (mask - enc y) (enc dh) = enc (cornerRowArm 1 y dh) := by
          rw [hmask, hP, ← hy, ← enc_cornerRowArm_one y dh hy_dh]
        have h_c0 : rawCarry P mask (enc y) (enc dh) = (cornerRowCarry 0 y dh).val := by
          rw [hmask, hP, ← hy, ← cornerRowCarry_zero y dh hy_dh, cornerRowCarry_val 0 hy_dh]
        have h_c1 : rawCarry P mask (mask - enc y) (enc dh) = (cornerRowCarry 1 y dh).val := by
          rw [hmask, hP, ← hy, ← cornerRowCarry_one y dh hy_dh, cornerRowCarry_val 1 hy_dh]
        have h_dv0 : enc (dv' ++ [cornerRowCarry 0 y dh]) = enc dv' + H * (cornerRowCarry 0 y dh).val := by
          rw [enc_snoc_ef, hdv', ← hH]
        have h_dv1 : enc (dv' ++ [cornerRowCarry 1 y dh]) = enc dv' + H * (cornerRowCarry 1 y dh).val := by
          rw [enc_snoc_ef, hdv', ← hH]
        have hL_eq : ∀ b : Fin 2,
            Nat.rec (motive := fun _ => Nat) 0
              (fun _ _ => Nat.succ (leadZerosNat w (enc (cornerRowArm b y dh)))) dv0.val =
            (if dv0 = 0 then 0 else leadZeros (cornerRowArm b y dh) + 1) := by
          intro b
          have hlz : leadZerosNat w (enc (cornerRowArm b y dh)) = leadZeros (cornerRowArm b y dh) := by
            rw [← hndh b, leadZerosNat_enc]
          by_cases h0 : dv0 = 0
          · subst h0; simp only [Fin.val_zero, ↓reduceIte]; rfl
          · have h1 : dv0 = 1 := by omega
            subst h1; simp only [Fin.val_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, hlz]; rfl
        have hdown' : eagerDownMv w w3 bk S R wb M L P P2w mask H T
            (enc (dv0 :: dv')) (enc dh) (enc (x0 :: x')) (enc y) val = 0 := by
          have hk1 : Nat.mod keyA P = enc (dv0 :: dv') := hk_dv
          have hk2 : Nat.mod (Nat.div keyA P) P = enc dh := hk_dh
          have hk3 : Nat.div keyA P2 = enc (x0 :: x') := hk_x
          have hk4 : Nat.add (enc y % L) (Nat.mul L (enc y / L)) = enc y := hy_rec
          rw [hk1, hk2, hk3, hk4] at hdown; exact hdown
        unfold eagerDownMv at hdown'
        rw [litApply_eq, litApply_eq, litApply_eq, litApply_eq, litApply_eq, litApply_eq] at hdown'
        change eagerFin w P P2w S R (enc (dv0 :: dv') % 2)
          (Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => Nat.succ (leadZerosNat w (rawRow mask (enc y) (enc dh))))
            (enc (dv0 :: dv') % 2))
          (Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => Nat.succ (leadZerosNat w (rawRow mask (mask - enc y) (enc dh))))
            (enc (dv0 :: dv') % 2))
          val
          (evalForcedRight w3 bk wb M L P mask H T
            (Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => Nat.succ (leadZerosNat w (rawRow mask (enc y) (enc dh))))
              (enc (dv0 :: dv') % 2))
            (enc (x0 :: x') / 2) (enc y)
            (enc (dv0 :: dv') / 2 + H * rawCarry P mask (enc y) (enc dh))
            (rawRow mask (enc y) (enc dh)))
          (evalForcedRight w3 bk wb M L P mask H T
            (Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => Nat.succ (leadZerosNat w (rawRow mask (mask - enc y) (enc dh))))
              (enc (dv0 :: dv') % 2))
            (enc (x0 :: x') / 2 + H) (enc y)
            (enc (dv0 :: dv') / 2 + H * rawCarry P mask (mask - enc y) (enc dh))
            (rawRow mask (mask - enc y) (enc dh))) = 0 at hdown'
        rw [edv_mod, edv_div, ex_div, ← h_x1, ← h_x0, h_ndh0, h_ndh1, h_c0, h_c1, ← h_dv0, ← h_dv1,
            hL_eq 0, hL_eq 1] at hdown'
        obtain ⟨hs0, hs1, hineq⟩ := eagerFin_spec hP hP2w hdown'
        obtain ⟨ha0, he0⟩ := evalForcedRight_spec hw hP hmask hH _ (x' ++ [0]) y
          (dv' ++ [cornerRowCarry 0 y dh]) (cornerRowArm 0 y dh) (hxd 0) hy (hdvd 0) (hndh 0) hs0
        obtain ⟨ha1, he1⟩ := evalForcedRight_spec hw hP hmask hH _ (x' ++ [1]) y
          (dv' ++ [cornerRowCarry 1 y dh]) (cornerRowArm 1 y dh) (hxd 1) hy (hdvd 1) (hndh 1) hs1
        refine Or.inl ⟨x0, x', dv0, dv', rfl, rfl, ?_, ?_⟩
        · intro b; rcases (by revert b; decide : b = 0 ∨ b = 1) with rfl | rfl
          · exact ha0
          · exact ha1
        · unfold uCorner
          rw [hlook_eq]
          rw [he0, he1, Nat.add_sub_cancel, Nat.add_sub_cancel] at hineq
          exact hineq
  · -- Eager RIGHT macro-move
    cases y with
    | nil => simp at hy; omega
    | cons y0 y' =>
      cases dh with
      | nil => simp at hdh; omega
      | cons dh0 dh' =>
        have hy' : y'.length = w - 1 := by simp at hy; omega
        have hdh' : dh'.length = w - 1 := by simp at hdh; omega
        have hx_dv : x.length = dv.length := by omega
        have hyd : ∀ b : Fin 2, (y' ++ [b]).length = w := fun b => by simp; omega
        have hdhd : ∀ b : Fin 2, (dh' ++ [cornerRowCarry b x dv]).length = w := fun b => by simp; omega
        have hndv : ∀ b : Fin 2, (cornerRowArm b x dv).length = w := fun b => by
          rw [cornerRowArm_length b hx_dv, hx]
        have hy0_lt := y0.isLt
        have hdh0_lt := dh0.isLt
        have edh_mod : enc (dh0 :: dh') % 2 = dh0.val := by
          show (dh0.val + 2 * enc dh') % 2 = dh0.val; omega
        have edh_div : enc (dh0 :: dh') / 2 = enc dh' := by
          show (dh0.val + 2 * enc dh') / 2 = enc dh'; omega
        have ey_div : enc (y0 :: y') / 2 = enc y' := by
          show (y0.val + 2 * enc y') / 2 = enc y'; omega
        have h_y0 : enc (y' ++ [0]) = enc y' := by rw [enc_snoc_ef]; simp
        have h_y1 : enc (y' ++ [1]) = enc y' + H := by rw [enc_snoc_ef, hy', ← hH]; simp
        have h_ndv0 : rawRow mask (enc x) (enc dv) = enc (cornerRowArm 0 x dv) := by
          rw [hmask, hP, ← hx, ← enc_cornerRowArm_zero x dv hx_dv]
        have h_ndv1 : rawRow mask (mask - enc x) (enc dv) = enc (cornerRowArm 1 x dv) := by
          rw [hmask, hP, ← hx, ← enc_cornerRowArm_one x dv hx_dv]
        have h_c0 : rawCarry P mask (enc x) (enc dv) = (cornerRowCarry 0 x dv).val := by
          rw [hmask, hP, ← hx, ← cornerRowCarry_zero x dv hx_dv, cornerRowCarry_val 0 hx_dv]
        have h_c1 : rawCarry P mask (mask - enc x) (enc dv) = (cornerRowCarry 1 x dv).val := by
          rw [hmask, hP, ← hx, ← cornerRowCarry_one x dv hx_dv, cornerRowCarry_val 1 hx_dv]
        have h_dh0 : enc (dh' ++ [cornerRowCarry 0 x dv]) = enc dh' + H * (cornerRowCarry 0 x dv).val := by
          rw [enc_snoc_ef, hdh', ← hH]
        have h_dh1 : enc (dh' ++ [cornerRowCarry 1 x dv]) = enc dh' + H * (cornerRowCarry 1 x dv).val := by
          rw [enc_snoc_ef, hdh', ← hH]
        have hL_eq : ∀ b : Fin 2,
            Nat.rec (motive := fun _ => Nat) 0
              (fun _ _ => Nat.succ (leadZerosNat w (enc (cornerRowArm b x dv)))) dh0.val =
            (if dh0 = 0 then 0 else leadZeros (cornerRowArm b x dv) + 1) := by
          intro b
          have hlz : leadZerosNat w (enc (cornerRowArm b x dv)) = leadZeros (cornerRowArm b x dv) := by
            rw [← hndv b, leadZerosNat_enc]
          by_cases h0 : dh0 = 0
          · subst h0; simp only [Fin.val_zero, ↓reduceIte]; rfl
          · have h1 : dh0 = 1 := by omega
            subst h1; simp only [Fin.val_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, hlz]; rfl
        have hright' : eagerRightMv w w3 bk S R wb M L P P2w mask H T
            (enc dv) (enc (dh0 :: dh')) (enc x) (enc (y0 :: y')) val = 0 := by
          have hk1 : Nat.mod keyA P = enc dv := hk_dv
          have hk2 : Nat.mod (Nat.div keyA P) P = enc (dh0 :: dh') := hk_dh
          have hk3 : Nat.div keyA P2 = enc x := hk_x
          have hk4 : Nat.add (enc (y0 :: y') % L) (Nat.mul L (enc (y0 :: y') / L)) = enc (y0 :: y') := hy_rec
          rw [hk1, hk2, hk3, hk4] at hright; exact hright
        unfold eagerRightMv at hright'
        rw [litApply_eq, litApply_eq, litApply_eq, litApply_eq, litApply_eq, litApply_eq] at hright'
        change eagerFin w P P2w S R (enc (dh0 :: dh') % 2)
          (Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => Nat.succ (leadZerosNat w (rawRow mask (enc x) (enc dv))))
            (enc (dh0 :: dh') % 2))
          (Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => Nat.succ (leadZerosNat w (rawRow mask (mask - enc x) (enc dv))))
            (enc (dh0 :: dh') % 2))
          val
          (evalForcedDown w3 bk wb M L P mask H T
            (Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => Nat.succ (leadZerosNat w (rawRow mask (enc x) (enc dv))))
              (enc (dh0 :: dh') % 2))
            (enc x) (enc (y0 :: y') / 2)
            (rawRow mask (enc x) (enc dv))
            (enc (dh0 :: dh') / 2 + H * rawCarry P mask (enc x) (enc dv)))
          (evalForcedDown w3 bk wb M L P mask H T
            (Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => Nat.succ (leadZerosNat w (rawRow mask (mask - enc x) (enc dv))))
              (enc (dh0 :: dh') % 2))
            (enc x) (enc (y0 :: y') / 2 + H)
            (rawRow mask (mask - enc x) (enc dv))
            (enc (dh0 :: dh') / 2 + H * rawCarry P mask (mask - enc x) (enc dv))) = 0 at hright'
        rw [edh_mod, edh_div, ey_div, ← h_y1, ← h_y0, h_ndv0, h_ndv1, h_c0, h_c1, ← h_dh0, ← h_dh1,
            hL_eq 0, hL_eq 1] at hright'
        obtain ⟨hs0, hs1, hineq⟩ := eagerFin_spec hP hP2w hright'
        obtain ⟨ha0, he0⟩ := evalForcedDown_spec hw hP hmask hH _ x (y' ++ [0])
          (cornerRowArm 0 x dv) (dh' ++ [cornerRowCarry 0 x dv]) hx (hyd 0) (hndv 0) (hdhd 0) hs0
        obtain ⟨ha1, he1⟩ := evalForcedDown_spec hw hP hmask hH _ x (y' ++ [1])
          (cornerRowArm 1 x dv) (dh' ++ [cornerRowCarry 1 x dv]) hx (hyd 1) (hndv 1) (hdhd 1) hs1
        refine Or.inr ⟨y0, y', dh0, dh', rfl, rfl, ?_, ?_⟩
        · intro b; rcases (by revert b; decide : b = 0 ∨ b = 1) with rfl | rfl
          · exact ha0
          · exact ha1
        · unfold uCorner
          rw [hlook_eq]
          rw [he0, he1, Nat.add_sub_cancel, Nat.add_sub_cancel] at hineq
          exact hineq

/-- All stored canonical balanced states pass `stepEagerCorner`: the stored potential is a full
`EagerCornerCert` (covering all Klein-4 and `Lead1s` equivalent balanced states). -/
theorem eagerCornerCert_of_checkF {w w3 bk kk S R K wb M L P P2 P2w mask H : Nat} {T : Trie}
    (hw : 1 ≤ w) (hw3 : w3 = 3 * w) (hk : bk + kk = w)
    (hM : M = 2 ^ wb) (hL : L = 2 ^ bk) (hP : P = 2 ^ w) (hP2 : P2 = P * P)
    (hP2w : P2w = 2 ^ (w + 1)) (hmask : mask = P - 1) (hH : H = 2 ^ (w - 1))
    (h : ChunkA bk kk wb (stepEagerCorner w w3 bk S R K wb M L P P2 P2w mask H T) w3 T 0 1) :
    EagerCornerCert w S R K (memCorner w w3 bk wb M L P mask T) (uCorner w3 bk wb M L P mask T) := by
  have hPpos : 0 < P := hP ▸ Nat.pow_pos (by omega)
  have hLpos : 0 < L := hL ▸ Nat.pow_pos (by omega)
  have hpow3 : P * (P * P) = 2 ^ w3 := by
    rw [hP, hw3, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hmem_flip : ∀ x y dv dh,
      memCorner w w3 bk wb M L P mask T (x.map flipLetter) (y.map flipLetter) dv dh ↔
        memCorner w w3 bk wb M L P mask T x y dv dh := by
    intro x y dv dh
    unfold memCorner lookCanon
    constructor <;> rintro ⟨hx, hy, hdv, hdh, hne⟩
    · have hx' : x.length = w := by simpa using hx
      have hy' : y.length = w := by simpa using hy
      have hxlt : enc x < P := hP ▸ hx' ▸ enc_lt x
      have hylt : enc y < P := hP ▸ hy' ▸ enc_lt y
      have ex : enc (x.map flipLetter) = mask - enc x := by rw [enc_flip, hx', hmask, hP]
      have ey : enc (y.map flipLetter) = mask - enc y := by rw [enc_flip, hy', hmask, hP]
      rw [ex, ey, canon3_flip (by omega) (by omega)] at hne
      exact ⟨hx', hy', hdv, hdh, hne⟩
    · have hxlt : enc x < P := hP ▸ hx ▸ enc_lt x
      have hylt : enc y < P := hP ▸ hy ▸ enc_lt y
      have ex : enc (x.map flipLetter) = mask - enc x := by rw [enc_flip, hx, hmask, hP]
      have ey : enc (y.map flipLetter) = mask - enc y := by rw [enc_flip, hy, hmask, hP]
      refine ⟨by simpa using hx, by simpa using hy, hdv, hdh, ?_⟩
      rw [ex, ey, canon3_flip (by omega) (by omega)]
      exact hne
  have hu_flip : ∀ x y dv dh, x.length = w → y.length = w →
      uCorner w3 bk wb M L P mask T (x.map flipLetter) (y.map flipLetter) dv dh =
        uCorner w3 bk wb M L P mask T x y dv dh := by
    intro x y dv dh hx hy
    unfold uCorner lookCanon
    have hxlt : enc x < P := hP ▸ hx ▸ enc_lt x
    have hylt : enc y < P := hP ▸ hy ▸ enc_lt y
    have ex : enc (x.map flipLetter) = mask - enc x := by rw [enc_flip, hx, hmask, hP]
    have ey : enc (y.map flipLetter) = mask - enc y := by rw [enc_flip, hy, hmask, hP]
    rw [ex, ey, canon3_flip (by omega) (by omega)]
  have hmem_swap : ∀ x y dv dh,
      memCorner w w3 bk wb M L P mask T y x dh dv ↔
        memCorner w w3 bk wb M L P mask T x y dv dh := by
    intro x y dv dh
    unfold memCorner lookCanon
    rw [canon3_swap]
    exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨b, a, d, c, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨b, a, d, c, e⟩⟩
  have hu_swap : ∀ x y dv dh,
      uCorner w3 bk wb M L P mask T y x dh dv = uCorner w3 bk wb M L P mask T x y dv dh := by
    intro x y dv dh
    unfold uCorner lookCanon
    rw [canon3_swap]
  have hmem_l1 : ∀ x y dv dh,
      memCorner w w3 bk wb M L P mask T (zeroLead1s x dv) (zeroLead1s y dh) dv dh ↔
        memCorner w w3 bk wb M L P mask T x y dv dh := by
    intro x y dv dh
    unfold memCorner lookCanon
    constructor <;> rintro ⟨hx, hy, hdv, hdh, hne⟩
    · have hx' : x.length = w := by rwa [zeroLead1s_length] at hx
      have hy' : y.length = w := by rwa [zeroLead1s_length] at hy
      rw [hmask, hP, canon3_zeroLead1s x y dv dh hx' hy' hdv hdh] at hne
      exact ⟨hx', hy', hdv, hdh, by rwa [hmask, hP]⟩
    · refine ⟨by rwa [zeroLead1s_length], by rwa [zeroLead1s_length], hdv, hdh, ?_⟩
      rw [hmask, hP, canon3_zeroLead1s x y dv dh hx hy hdv hdh]
      rwa [hmask, hP] at hne
  have hu_l1 : ∀ x y dv dh, x.length = w → y.length = w → dv.length = w → dh.length = w →
      uCorner w3 bk wb M L P mask T (zeroLead1s x dv) (zeroLead1s y dh) dv dh =
        uCorner w3 bk wb M L P mask T x y dv dh := by
    intro x y dv dh hx hy hdv hdh
    unfold uCorner lookCanon
    rw [hmask, hP, canon3_zeroLead1s x y dv dh hx hy hdv hdh]
  have hcanon_ok : ∀ (a b da db : List (Fin 2)),
      a.length = w → b.length = w → da.length = w → db.length = w →
      canon3 P mask (enc a) (enc b) (enc da) (enc db) = (enc da, enc db, enc a * P + enc b) →
      lookCanon w3 bk wb M L P mask T (enc a) (enc b) (enc da) (enc db) ≠ 0 →
      uCorner w3 bk wb M L P mask T a b da db ≤ K ∧
      EagerCornerStep w S R (memCorner w w3 bk wb M L P mask T) (uCorner w3 bk wb M L P mask T) a b da db := by
    intro a b da db ha hb hda hdb hc hne
    have halt : enc a < P := hP ▸ ha ▸ enc_lt a
    have hblt : enc b < P := hP ▸ hb ▸ enc_lt b
    have hdalt : enc da < P := hP ▸ hda ▸ enc_lt da
    have hdblt : enc db < P := hP ▸ hdb ▸ enc_lt db
    have hkey_lt : enc da + P * (enc db + P * enc a) < 2 ^ w3 := by
      rw [← hpow3]
      have h1 : enc db + P * enc a < P * P := by
        have : P * enc a + P = P * (enc a + 1) := by rw [Nat.mul_add, Nat.mul_one]
        have : P * (enc a + 1) ≤ P * P := Nat.mul_le_mul_left P (by omega)
        omega
      have : P * (enc db + P * enc a) + P = P * (enc db + P * enc a + 1) := by
        simp only [Nat.mul_add, Nat.mul_one]
      have : P * (enc db + P * enc a + 1) ≤ P * (P * P) := Nat.mul_le_mul_left P (by omega)
      omega
    have hlo_lt : enc b % L < 2 ^ bk := hL ▸ Nat.mod_lt _ hLpos
    have hhi_lt : enc b / L < 2 ^ kk := by
      have hPL : P = L * 2 ^ kk := by rw [hP, ← hk, Nat.pow_add, hL]
      exact Nat.div_lt_of_lt_mul (hPL ▸ hblt)
    have hlook_eq : lookCanon w3 bk wb M L P mask T (enc a) (enc b) (enc da) (enc db) =
        lookT w3 bk wb M L T (enc da + P * (enc db + P * enc a)) (enc b) := by
      unfold lookCanon
      rw [hc]
      change lookT w3 bk wb M L T (enc da + P * (enc db + P * ((enc a * P + enc b) / P)))
        ((enc a * P + enc b) % P) = _
      rw [Nat.mul_comm (enc a) P, Nat.mul_add_div hPpos, Nat.div_eq_of_lt hblt, Nat.add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hblt]
    have hpos : lookT w3 bk wb M L T (enc da + P * (enc db + P * enc a)) (enc b) ≠ 0 := by
      rwa [← hlook_eq]
    have hchunk := h (enc da + P * (enc db + P * enc a)) hkey_lt (enc b % L) hlo_lt (enc b / L) hhi_lt
    simp only [Nat.zero_add, Nat.one_mul] at hchunk
    have hslot_eq : slotN wb (getLeaf bk (Trie.sub w3 T
        (enc da + P * (enc db + P * enc a))) (enc b % L)) (enc b / L) =
        lookT w3 bk wb M L T (enc da + P * (enc db + P * enc a)) (enc b) := by
      unfold lookT look3 slotN; rw [hM]; rfl
    rw [hslot_eq] at hchunk
    exact eagerStep_of_stored hw hP hP2 hP2w hmask hH ha hb hda hdb hc hpos hchunk
  let mem := memCorner w w3 bk wb M L P mask T
  let u := uCorner w3 bk wb M L P mask T
  let u' : List (Fin 2) → List (Fin 2) → List (Fin 2) → List (Fin 2) → Nat :=
    fun x y dv dh => if x.length = w ∧ y.length = w ∧ dv.length = w ∧ dh.length = w then u x y dv dh else 0
  have hu'_eq : ∀ x y dv dh, mem x y dv dh → u' x y dv dh = u x y dv dh := by
    intro x y dv dh ⟨hx, hy, hdv, hdh, _⟩
    simp [u', hx, hy, hdv, hdh]
  have hu'_flip : ∀ x y dv dh, u' (x.map flipLetter) (y.map flipLetter) dv dh = u' x y dv dh := by
    intro x y dv dh
    by_cases hlen : x.length = w ∧ y.length = w ∧ dv.length = w ∧ dh.length = w
    · obtain ⟨hx, hy, hdv, hdh⟩ := hlen
      simp only [u', List.length_map, hx, hy, hdv, hdh, and_self, ↓reduceIte]
      exact hu_flip x y dv dh hx hy
    · simp only [u', List.length_map, hlen, ↓reduceIte]
  have hu'_swap : ∀ x y dv dh, u' y x dh dv = u' x y dv dh := by
    intro x y dv dh
    by_cases hlen : x.length = w ∧ y.length = w ∧ dv.length = w ∧ dh.length = w
    · obtain ⟨hx, hy, hdv, hdh⟩ := hlen
      simp only [u', hx, hy, hdv, hdh, and_self, ↓reduceIte]
      exact hu_swap x y dv dh
    · have hlen' : ¬ (y.length = w ∧ x.length = w ∧ dh.length = w ∧ dv.length = w) :=
        fun ⟨a, b, c, d⟩ => hlen ⟨b, a, d, c⟩
      simp only [u', hlen, hlen', ↓reduceIte]
  have hu'_l1 : ∀ x y dv dh, u' (zeroLead1s x dv) (zeroLead1s y dh) dv dh = u' x y dv dh := by
    intro x y dv dh
    by_cases hlen : x.length = w ∧ y.length = w ∧ dv.length = w ∧ dh.length = w
    · obtain ⟨hx, hy, hdv, hdh⟩ := hlen
      simp only [u', zeroLead1s_length, hx, hy, hdv, hdh, and_self, ↓reduceIte]
      exact hu_l1 x y dv dh hx hy hdv hdh
    · simp only [u', zeroLead1s_length, hlen, ↓reduceIte]
  have hfr_congr : ∀ r x y dv dh, forcedRightAll mem r x y dv dh →
      forcedRightSum u' r x y dv dh = forcedRightSum u r x y dv dh := by
    intro r
    induction r with
    | zero => intro x y dv dh hm; exact hu'_eq x y dv dh hm
    | succ r ih =>
      intro x y dv dh hall
      cases y with
      | nil => cases hall
      | cons y0 y' =>
        cases dh with
        | nil => cases hall
        | cons dh0 dh' =>
          simp only [forcedRightAll] at hall
          simp only [forcedRightSum]
          rw [ih _ _ _ _ (hall 0), ih _ _ _ _ (hall 1)]
  have hfd_congr : ∀ r x y dv dh, forcedDownAll mem r x y dv dh →
      forcedDownSum u' r x y dv dh = forcedDownSum u r x y dv dh := by
    intro r
    induction r with
    | zero => intro x y dv dh hm; exact hu'_eq x y dv dh hm
    | succ r ih =>
      intro x y dv dh hall
      cases x with
      | nil => cases hall
      | cons x0 x' =>
        cases dv with
        | nil => cases hall
        | cons dv0 dv' =>
          simp only [forcedDownAll] at hall
          simp only [forcedDownSum]
          rw [ih _ _ _ _ (hall 0), ih _ _ _ _ (hall 1)]
  have hstep_to_u' : ∀ x y dv dh, mem x y dv dh → EagerCornerStep w S R mem u x y dv dh →
      EagerCornerStep w S R mem u' x y dv dh := by
    intro x y dv dh hm hs
    rcases hs with ⟨x0, x', dv0, dv', rfl, rfl, hall, hineq⟩ | ⟨y0, y', dh0, dh', rfl, rfl, hall, hineq⟩
    · refine Or.inl ⟨x0, x', dv0, dv', rfl, rfl, hall, ?_⟩
      dsimp only [] at hall hineq ⊢
      rw [hu'_eq _ _ _ _ hm, hfr_congr _ _ _ _ _ (hall 0), hfr_congr _ _ _ _ _ (hall 1)]
      exact hineq
    · refine Or.inr ⟨y0, y', dh0, dh', rfl, rfl, hall, ?_⟩
      dsimp only [] at hall hineq ⊢
      rw [hu'_eq _ _ _ _ hm, hfd_congr _ _ _ _ _ (hall 0), hfd_congr _ _ _ _ _ (hall 1)]
      exact hineq
  have hstep_from_u' : ∀ x y dv dh, mem x y dv dh → EagerCornerStep w S R mem u' x y dv dh →
      EagerCornerStep w S R mem u x y dv dh := by
    intro x y dv dh hm hs
    rcases hs with ⟨x0, x', dv0, dv', rfl, rfl, hall, hineq⟩ | ⟨y0, y', dh0, dh', rfl, rfl, hall, hineq⟩
    · refine Or.inl ⟨x0, x', dv0, dv', rfl, rfl, hall, ?_⟩
      dsimp only [] at hall hineq ⊢
      rw [hu'_eq _ _ _ _ hm, hfr_congr _ _ _ _ _ (hall 0), hfr_congr _ _ _ _ _ (hall 1)] at hineq
      exact hineq
    · refine Or.inr ⟨y0, y', dh0, dh', rfl, rfl, hall, ?_⟩
      dsimp only [] at hall hineq ⊢
      rw [hu'_eq _ _ _ _ hm, hfd_congr _ _ _ _ _ (hall 0), hfd_congr _ _ _ _ _ (hall 1)] at hineq
      exact hineq
  have hmap_flip_idem : ∀ l : List (Fin 2), (l.map flipLetter).map flipLetter = l := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp [show flipLetter (flipLetter a) = a by revert a; decide, ih]
  have hboth : ∀ x y dv dh, mem x y dv dh → u x y dv dh ≤ K ∧ EagerCornerStep w S R mem u x y dv dh := by
    intro x y dv dh hm
    obtain ⟨hx, hy, hdv, hdh, hne⟩ := hm
    have hfour := canon3_mem_four x y dv dh hx hy hdv hdh
    dsimp only [] at hfour
    rw [← hP, ← hmask] at hfour
    rcases hfour with h0 | h1 | h2 | h3
    · have hc0 : canon3 P mask (enc (zeroLead1s x dv)) (enc (zeroLead1s y dh)) (enc dv) (enc dh) =
          (enc dv, enc dh, enc (zeroLead1s x dv) * P + enc (zeroLead1s y dh)) := by
        rw [hmask, hP, canon3_zeroLead1s x y dv dh hx hy hdv hdh, ← hP, ← hmask]; exact h0
      have hm0 : mem (zeroLead1s x dv) (zeroLead1s y dh) dv dh := (hmem_l1 x y dv dh).mpr ⟨hx, hy, hdv, hdh, hne⟩
      obtain ⟨hb, hs⟩ := hcanon_ok _ _ _ _ (by rw [zeroLead1s_length, hx]) (by rw [zeroLead1s_length, hy])
        hdv hdh hc0 hm0.2.2.2.2
      refine ⟨by rwa [hu_l1 x y dv dh hx hy hdv hdh] at hb, ?_⟩
      exact hstep_from_u' _ _ _ _ ⟨hx, hy, hdv, hdh, hne⟩
        (eagerCornerStep_of_zeroLead1s hmem_l1 hu'_l1 (hstep_to_u' _ _ _ _ hm0 hs))
    · have hfx : (x.map flipLetter).length = w := by simpa using hx
      have hfy : (y.map flipLetter).length = w := by simpa using hy
      have hcf : canon3 P mask (enc (x.map flipLetter)) (enc (y.map flipLetter)) (enc dv) (enc dh) =
          canon3 P mask (enc x) (enc y) (enc dv) (enc dh) := by
        have hxlt : enc x < P := hP ▸ hx ▸ enc_lt x
        have hylt : enc y < P := hP ▸ hy ▸ enc_lt y
        rw [enc_flip, enc_flip, hx, hy, ← hP, ← hmask]
        exact canon3_flip (by omega) (by omega)
      have hc1 : canon3 P mask (enc (zeroLead1s (x.map flipLetter) dv))
          (enc (zeroLead1s (y.map flipLetter) dh)) (enc dv) (enc dh) =
          (enc dv, enc dh, enc (zeroLead1s (x.map flipLetter) dv) * P + enc (zeroLead1s (y.map flipLetter) dh)) := by
        rw [hmask, hP, canon3_zeroLead1s _ _ dv dh hfx hfy hdv hdh, ← hP, ← hmask, hcf]; exact h1
      have hmf : mem (x.map flipLetter) (y.map flipLetter) dv dh :=
        (hmem_flip x y dv dh).mpr ⟨hx, hy, hdv, hdh, hne⟩
      have hm1 : mem (zeroLead1s (x.map flipLetter) dv) (zeroLead1s (y.map flipLetter) dh) dv dh :=
        (hmem_l1 _ _ dv dh).mpr hmf
      obtain ⟨hb, hs⟩ := hcanon_ok _ _ _ _ (by rw [zeroLead1s_length, hfx]) (by rw [zeroLead1s_length, hfy])
        hdv hdh hc1 hm1.2.2.2.2
      have hb' : u x y dv dh ≤ K := by
        rwa [hu_l1 _ _ dv dh hfx hfy hdv hdh, hu_flip x y dv dh hx hy] at hb
      have hs1 := eagerCornerStep_of_zeroLead1s hmem_l1 hu'_l1 (hstep_to_u' _ _ _ _ hm1 hs)
      have hs2 := eagerCornerStep_comp hmem_flip hu'_flip hs1
      rw [hmap_flip_idem, hmap_flip_idem] at hs2
      exact ⟨hb', hstep_from_u' _ _ _ _ ⟨hx, hy, hdv, hdh, hne⟩ hs2⟩
    · have hc2 : canon3 P mask (enc (zeroLead1s y dh)) (enc (zeroLead1s x dv)) (enc dh) (enc dv) =
          (enc dh, enc dv, enc (zeroLead1s y dh) * P + enc (zeroLead1s x dv)) := by
        rw [hmask, hP, canon3_zeroLead1s y x dh dv hy hx hdh hdv, ← hP, ← hmask, canon3_swap]; exact h2
      have hms : mem y x dh dv := (hmem_swap x y dv dh).mpr ⟨hx, hy, hdv, hdh, hne⟩
      have hm2 : mem (zeroLead1s y dh) (zeroLead1s x dv) dh dv := (hmem_l1 y x dh dv).mpr hms
      obtain ⟨hb, hs⟩ := hcanon_ok _ _ _ _ (by rw [zeroLead1s_length, hy]) (by rw [zeroLead1s_length, hx])
        hdh hdv hc2 hm2.2.2.2.2
      have hb' : u x y dv dh ≤ K := by
        rwa [hu_l1 y x dh dv hy hx hdh hdv, hu_swap x y dv dh] at hb
      have hs1 := eagerCornerStep_of_zeroLead1s hmem_l1 hu'_l1 (hstep_to_u' _ _ _ _ hm2 hs)
      have hs2 := eagerCornerStep_swap hmem_swap hu'_swap hs1
      exact ⟨hb', hstep_from_u' _ _ _ _ ⟨hx, hy, hdv, hdh, hne⟩ hs2⟩
    · have hfx : (x.map flipLetter).length = w := by simpa using hx
      have hfy : (y.map flipLetter).length = w := by simpa using hy
      have hcf : canon3 P mask (enc (y.map flipLetter)) (enc (x.map flipLetter)) (enc dh) (enc dv) =
          canon3 P mask (enc x) (enc y) (enc dv) (enc dh) := by
        have hxlt : enc x < P := hP ▸ hx ▸ enc_lt x
        have hylt : enc y < P := hP ▸ hy ▸ enc_lt y
        rw [enc_flip, enc_flip, hx, hy, ← hP, ← hmask,
            canon3_flip (by omega) (by omega), canon3_swap]
      have hc3 : canon3 P mask (enc (zeroLead1s (y.map flipLetter) dh))
          (enc (zeroLead1s (x.map flipLetter) dv)) (enc dh) (enc dv) =
          (enc dh, enc dv, enc (zeroLead1s (y.map flipLetter) dh) * P + enc (zeroLead1s (x.map flipLetter) dv)) := by
        rw [hmask, hP, canon3_zeroLead1s _ _ dh dv hfy hfx hdh hdv, ← hP, ← hmask, hcf]; exact h3
      have hms : mem y x dh dv := (hmem_swap x y dv dh).mpr ⟨hx, hy, hdv, hdh, hne⟩
      have hmf : mem (y.map flipLetter) (x.map flipLetter) dh dv := (hmem_flip y x dh dv).mpr hms
      have hm3 : mem (zeroLead1s (y.map flipLetter) dh) (zeroLead1s (x.map flipLetter) dv) dh dv :=
        (hmem_l1 _ _ dh dv).mpr hmf
      obtain ⟨hb, hs⟩ := hcanon_ok _ _ _ _ (by rw [zeroLead1s_length, hfy]) (by rw [zeroLead1s_length, hfx])
        hdh hdv hc3 hm3.2.2.2.2
      have hb' : u x y dv dh ≤ K := by
        rwa [hu_l1 _ _ dh dv hfy hfx hdh hdv, hu_flip y x dh dv hy hx, hu_swap x y dv dh] at hb
      have hs1 := eagerCornerStep_of_zeroLead1s hmem_l1 hu'_l1 (hstep_to_u' _ _ _ _ hm3 hs)
      have hs2 := eagerCornerStep_comp hmem_flip hu'_flip hs1
      rw [hmap_flip_idem, hmap_flip_idem] at hs2
      have hs3 := eagerCornerStep_swap hmem_swap hu'_swap hs2
      exact ⟨hb', hstep_from_u' _ _ _ _ ⟨hx, hy, hdv, hdh, hne⟩ hs3⟩
  exact ⟨hw, fun x y dv dh hm => (hboth x y dv dh hm).1,
         fun x y dv dh _ _ _ _ _ hm => (hboth x y dv dh hm).2⟩

end Stats.Sequences
