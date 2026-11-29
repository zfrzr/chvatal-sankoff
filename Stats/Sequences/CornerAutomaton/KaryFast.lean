import Stats.Sequences.CornerAutomaton.KarySound
import Stats.Sequences.CornerAutomaton.Fast

/-!
# Fast bit-vector kernel checker for `k`-ary balanced corner certificates (`1 ≤ k ≤ 4`)

Bridges `KarySound.lean` (list-based `KaryCornerCert`) to pure `Nat` kernel evaluation over
bit-packed `Trie` tables (reusing `Trie`, `ChunkA`, `ChunkB`, `allA`, `allB` from
`RowAutomaton/Check.lean`).

Each letter of `Fin k` (`1 ≤ k ≤ 4`) is stored in 2 bits (`enc2b`), each binary arm `dv, dh`
in 1 bit per position (`enc`), and `S_k × Z_2` + two-sided `Lead1s` canonicalization is
performed in `O(w)` time using an 8-bit transposition-built first-appearance permutation
(`canonK`).

Main theorems:
- `karyCornerCert_of_checkF`: a kernel-checked `ChunkA` table witnesses `KaryCornerCert k S R K`.
- `start_of_karyCheckF`: a kernel-checked `allKaryStarts` witnesses coverage of all start states.
-/

namespace Stats.Sequences

/-! ### 2-bit window encoding (`1 ≤ k ≤ 4`) and scalar `Nat` row step -/

/-- Little-endian 2-bit encoding of a `List (Fin k)` (`k ≤ 4`). -/
def enc2b {k : Nat} : List (Fin k) → Nat
  | [] => 0
  | a :: l => a.val + 4 * enc2b l

theorem enc2b_lt {k : Nat} (hk : k ≤ 4) : ∀ l : List (Fin k), enc2b l < 4 ^ l.length
  | [] => by simp [enc2b]
  | a :: l => by
    have ha : a.val < 4 := Nat.lt_of_lt_of_le a.isLt hk
    have hl := enc2b_lt hk l
    simp only [enc2b, List.length_cons, Nat.pow_succ]
    omega

theorem enc2b_append {k : Nat} (l : List (Fin k)) (b : Fin k) :
    enc2b (l ++ [b]) = enc2b l + b.val * 4 ^ l.length := by
  induction l with
  | nil => simp [enc2b]
  | cons a l ih =>
    simp only [List.cons_append, enc2b, ih, List.length_cons, Nat.pow_succ]
    grind

theorem enc2b_cons_mod {k : Nat} (hk : k ≤ 4) (a : Fin k) (l : List (Fin k)) :
    enc2b (a :: l) % 4 = a.val := by
  have ha : a.val < 4 := Nat.lt_of_lt_of_le a.isLt hk
  simp only [enc2b]; omega

theorem enc2b_cons_div {k : Nat} (hk : k ≤ 4) (a : Fin k) (l : List (Fin k)) :
    enc2b (a :: l) / 4 = enc2b l := by
  have ha : a.val < 4 := Nat.lt_of_lt_of_le a.isLt hk
  simp only [enc2b]; omega

theorem enc2b_inj {k : Nat} (hk : k ≤ 4) :
    ∀ {x y : List (Fin k)}, x.length = y.length → enc2b x = enc2b y → x = y
  | [], [], _, _ => rfl
  | a :: x, b :: y, hlen, heq => by
    have ha : a.val < 4 := Nat.lt_of_lt_of_le a.isLt hk
    have hb : b.val < 4 := Nat.lt_of_lt_of_le b.isLt hk
    simp only [enc2b] at heq
    have hab : a = b := Fin.ext (by omega)
    subst hab
    have hxy : x = y := enc2b_inj hk (by simp at hlen; omega) (by omega)
    rw [hxy]

/-- Scalar `Nat` LCS row update on 2-bit window `t` and 1-bit arm `d`. -/
def karyRowAuxF (b : Nat) : Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, Tp, Rp => (0, Rp - Tp)
  | n + 1, t, d, Tp, Rp =>
    let tj := t &&& 3
    let dj := d &&& 1
    let Tc := Tp + dj
    let Rc := max (max Rp Tc) (Tp + if b == tj then 1 else 0)
    let res := karyRowAuxF b n (t >>> 2) (d >>> 1) Tc Rc
    ((if Rp < Rc then 1 else 0) + 2 * res.1, res.2)

/-- Uncapped `k`-ary row step in `Nat`: returns `(enc new_arm, carry_bit)`. -/
def karyRowF (w b t d : Nat) : Nat × Nat := karyRowAuxF b w t d 0 0

private theorem land_three_eq (x : Nat) : (x &&& 3) = x % 4 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod x 2

private theorem land_one_eq (x : Nat) : (x &&& 1) = x % 2 := by
  simp [Nat.and_two_pow_sub_one_eq_mod x 1]

private theorem shr_two_eq (x : Nat) : (x >>> 2) = x / 4 := by
  simpa using Nat.shiftRight_eq_div_pow x 2

private theorem shr_one_eq (x : Nat) : (x >>> 1) = x / 2 := by
  simpa using Nat.shiftRight_eq_div_pow x 1

theorem karyRowAuxF_eq {k : Nat} (hk : k ≤ 4) (b : Fin k) :
    ∀ (t : List (Fin k)) (d : List (Fin 2)) (Tp Rp : Nat), t.length = d.length →
      karyRowAuxF b.val t.length (enc2b t) (enc d) Tp Rp =
        (enc (karyCornerRowAux b t d Tp Rp).1, (karyCornerRowAux b t d Tp Rp).2)
  | [], [], Tp, Rp, _ => rfl
  | tj :: t, dj :: d, Tp, Rp, hlen => by
    simp only [List.length_cons] at hlen
    have ht : (enc2b (tj :: t) &&& 3) = tj.val := by rw [land_three_eq, enc2b_cons_mod hk]
    have htr : (enc2b (tj :: t) >>> 2) = enc2b t := by rw [shr_two_eq, enc2b_cons_div hk]
    have hd : (enc (dj :: d) &&& 1) = dj.val := by
      rw [land_one_eq]; simp only [enc]; have := dj.isLt; omega
    have hdr : (enc (dj :: d) >>> 1) = enc d := by
      rw [shr_one_eq]; simp only [enc]; have := dj.isLt; omega
    have hbeq : (b.val == tj.val) = decide (b = tj) := by
      by_cases h : b = tj
      · subst h; simp
      · have hv : b.val ≠ tj.val := fun heq => h (Fin.ext heq)
        simp [h, hv]
    simp only [List.length_cons, karyRowAuxF]
    rw [ht, htr, hd, hdr, hbeq]
    rw [karyRowAuxF_eq hk b t d _ _ (by omega)]
    simp only [karyCornerRowAux, enc]
    by_cases hbt : b = tj
    · subst hbt
      simp only [decide_true, ↓reduceIte]
      by_cases hlt : Rp < max (max Rp (Tp + dj.val)) (Tp + 1) <;> simp only [hlt, ↓reduceIte, Fin.val_one, Fin.val_zero]
    · simp only [hbt, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : Rp < max (max Rp (Tp + dj.val)) (Tp + 0) <;> simp only [hlt, ↓reduceIte, Fin.val_one, Fin.val_zero]

theorem karyRowF_eq {k : Nat} (hk : k ≤ 4) (w : Nat) (b : Fin k)
    {t : List (Fin k)} {d : List (Fin 2)} (ht : t.length = w) (hd : d.length = w) :
    karyRowF w b.val (enc2b t) (enc d) =
      (enc (karyCornerRowArm b t d), (karyCornerRowCarry b t d).val) := by
  have h := karyRowAuxF_eq hk b t d 0 0 (by omega)
  have hcarry := karyCornerRowCarry_val b (t := t) (d := d) (by omega)
  unfold karyRowF karyCornerRowArm karyCornerRowCarryNat at *
  rw [← ht, h, hcarry]

/-! ### 8-bit transposition-built `S_k` first-appearance canonicalization -/

/-- Pack 4 2-bit entries `(p0, p1, p2, p3)` into one 8-bit `Nat`. -/
def permPack (p0 p1 p2 p3 : Nat) : Nat := p0 + 4 * (p1 + 4 * (p2 + 4 * p3))

/-- Read entry `a ∈ {0,1,2,3}` from packed 8-bit permutation `p`. -/
def permGet (p a : Nat) : Nat := (p >>> (2 * a)) &&& 3

/-- Identity permutation on `{0,1,2,3}`: `0 + 4*(1 + 4*(2 + 4*3)) = 228`. -/
def permId : Nat := permPack 0 1 2 3

/-- Transposition `(u v)` on `Nat`. -/
def swapVal (u v c : Nat) : Nat := if c == u then v else if c == v then u else c

/-- Compose packed permutation `p` on the left with transposition `(u v)`. -/
def swapOut (u v p : Nat) : Nat :=
  permPack (swapVal u v (p &&& 3))
           (swapVal u v ((p >>> 2) &&& 3))
           (swapVal u v ((p >>> 4) &&& 3))
           (swapVal u v ((p >>> 6) &&& 3))

private theorem permGet_pack {p0 p1 p2 p3 a : Nat}
    (h0 : p0 < 4) (h1 : p1 < 4) (h2 : p2 < 4) (h3 : p3 < 4) (ha : a < 4) :
    permGet (permPack p0 p1 p2 p3) a =
      match a with | 0 => p0 | 1 => p1 | 2 => p2 | _ => p3 := by
  unfold permGet permPack
  rw [land_three_eq, Nat.shiftRight_eq_div_pow]
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] <;> omega

private theorem permGet_id {a : Nat} (ha : a < 4) : permGet permId a = a := by
  unfold permId
  rw [permGet_pack (by omega) (by omega) (by omega) (by omega) ha]
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;> rfl

private theorem swapVal_lt {k u v c : Nat} (hu : u < k) (hv : v < k) (hc : c < k) :
    swapVal u v c < k := by
  unfold swapVal
  by_cases h1 : c == u
  · simp [h1, hv]
  · by_cases h2 : c == v <;> simp [h1, h2, hu, hc]

private theorem swapVal_invol (u v c : Nat) : swapVal u v (swapVal u v c) = c := by
  unfold swapVal
  by_cases h1 : c = u
  · subst h1
    by_cases huv : v = c <;> simp [huv]
  · by_cases h2 : c = v
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem permGet_swapOut {u v p a : Nat} (hu : u < 4) (hv : v < 4) (ha : a < 4) :
    permGet (swapOut u v p) a = swapVal u v (permGet p a) := by
  have hb : ∀ x, (x &&& 3) < 4 := fun x => by rw [land_three_eq]; omega
  unfold swapOut
  rw [permGet_pack (swapVal_lt hu hv (hb _)) (swapVal_lt hu hv (hb _))
        (swapVal_lt hu hv (hb _)) (swapVal_lt hu hv (hb _)) ha]
  unfold permGet
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- `p` encodes a bijection `π : Fin k → Fin k` (with inverse `πinv`). -/
def IsPerm (k p : Nat) : Prop :=
  ∃ (π πinv : Fin k → Fin k),
    (∀ a, πinv (π a) = a) ∧ (∀ a, π (πinv a) = a) ∧ (∀ a : Fin k, permGet p a.val = (π a).val)

private theorem isPerm_id {k : Nat} (hk : k ≤ 4) : IsPerm k permId :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun a => permGet_id (Nat.lt_of_lt_of_le a.isLt hk)⟩

private theorem isPerm_swapOut {k u v p : Nat} (hk : k ≤ 4)
    (hp : IsPerm k p) (hu : u < k) (hv : v < k) : IsPerm k (swapOut u v p) := by
  rcases hp with ⟨π, πinv, hl, hr, hget⟩
  let sw : Fin k → Fin k := fun c => ⟨swapVal u v c.val, swapVal_lt hu hv c.isLt⟩
  have hsw : ∀ c : Fin k, sw (sw c) = c := fun c => Fin.ext (swapVal_invol u v c.val)
  refine ⟨fun a => sw (π a), fun a => πinv (sw a), fun a => ?_, fun a => ?_, fun a => ?_⟩
  · simp [hsw, hl]
  · simp [hr, hsw]
  · rw [permGet_swapOut (Nat.lt_of_lt_of_le hu hk) (Nat.lt_of_lt_of_le hv hk)
          (Nat.lt_of_lt_of_le a.isLt hk), hget a]

/-- Scan all `n` remaining 2-bit symbols of `t`, updating `(p, nxt)` by first-appearance swaps. -/
def scanAll (k : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, p, nxt => (p, nxt)
  | n + 1, t, p, nxt =>
    let a := t &&& 3
    let v := permGet p a
    if v < nxt then scanAll k n (t >>> 2) p nxt
    else if v < k && nxt < k then scanAll k n (t >>> 2) (swapOut v nxt p) (nxt + 1)
    else scanAll k n (t >>> 2) p nxt

/-- Skip leading `1`-bits of `d`, then scan all active symbols of `t`. -/
def scanActive (k : Nat) : Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, p, nxt => (p, nxt)
  | n + 1, t, d, p, nxt =>
    if d &&& 1 == 1 then scanActive k n (t >>> 2) (d >>> 1) p nxt
    else scanAll k (n + 1) t p nxt

/-- Compute the first-appearance permutation `p` of `(x, y)` after skipping dead leading-`1` positions. -/
def canonPermK (k w x y dv dh : Nat) : Nat :=
  let r1 := scanActive k w x dv permId 0
  (scanActive k w y dh r1.1 r1.2).1

/-- Apply packed permutation `p` to all `n` 2-bit symbols of `t`. -/
def applyPermAll (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, t => permGet p (t &&& 3) + 4 * applyPermAll p n (t >>> 2)

/-- Zero leading `1`-positions of `(t, d)` and apply packed permutation `p` to the remaining symbols. -/
def applyPermZero (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, t, d =>
    if d &&& 1 == 1 then 4 * applyPermZero p n (t >>> 2) (d >>> 1)
    else applyPermAll p (n + 1) t

/-- Canonicalize `(x, y)` under `S_k` + two-sided `Lead1s` for fixed `(dv, dh)`. -/
def canonPairK (k w x y dv dh : Nat) : Nat × Nat :=
  let p := canonPermK k w x y dv dh
  (applyPermZero p w x dv, applyPermZero p w y dh)

/-- Full `S_k × Z_2` + two-sided `Lead1s` canonicalization: returns `(cdv, cdh, cx, cy)`. -/
def canonK (k w x y dv dh : Nat) : Nat × Nat × Nat × Nat :=
  if dv < dh then
    let r := canonPairK k w x y dv dh
    (dv, dh, r.1, r.2)
  else if dh < dv then
    let r := canonPairK k w y x dh dv
    (dh, dv, r.1, r.2)
  else
    let r1 := canonPairK k w x y dv dh
    let r2 := canonPairK k w y x dh dv
    if r1.1 < r2.1 || (r1.1 == r2.1 && r1.2 <= r2.2) then
      (dv, dh, r1.1, r1.2)
    else
      (dh, dv, r2.1, r2.2)

/-! ### Proofs: `canonPermK` produces a bijection and `canonK` is `S_k × Z_2` + `Lead1s` invariant -/

private theorem isPerm_scanAll {k : Nat} (hk : k ≤ 4) :
    ∀ n t p nxt, IsPerm k p → IsPerm k (scanAll k n t p nxt).1
  | 0, _, _, _, hp => hp
  | n + 1, t, p, nxt, hp => by
    simp only [scanAll]
    split
    · exact isPerm_scanAll hk n _ _ _ hp
    · split
      · rename_i hcond
        have ⟨hv, hnxt⟩ : permGet p (t &&& 3) < k ∧ nxt < k := by
          simpa [Bool.and_eq_true, decide_eq_true_eq] using hcond
        exact isPerm_scanAll hk n _ _ _ (isPerm_swapOut hk hp hv hnxt)
      · exact isPerm_scanAll hk n _ _ _ hp

private theorem isPerm_scanActive {k : Nat} (hk : k ≤ 4) :
    ∀ n t d p nxt, IsPerm k p → IsPerm k (scanActive k n t d p nxt).1
  | 0, _, _, _, _, hp => hp
  | n + 1, t, d, p, nxt, hp => by
    simp only [scanActive]
    split
    · exact isPerm_scanActive hk n _ _ _ _ hp
    · exact isPerm_scanAll hk (n + 1) _ _ _ hp

theorem isPerm_canonPermK {k : Nat} (hk : k ≤ 4) (w x y dv dh : Nat) :
    IsPerm k (canonPermK k w x y dv dh) :=
  isPerm_scanActive hk w y dh _ _ (isPerm_scanActive hk w x dv permId 0 (isPerm_id hk))

private theorem applyPermAll_eq {k : Nat} (hk : k ≤ 4) (p : Nat) (π : Fin k → Fin k)
    (hget : ∀ a : Fin k, permGet p a.val = (π a).val) :
    ∀ (x : List (Fin k)), applyPermAll p x.length (enc2b x) = enc2b (x.map π)
  | [] => rfl
  | a :: x => by
    have hm : (enc2b (a :: x) &&& 3) = a.val := by rw [land_three_eq, enc2b_cons_mod hk]
    have hd : (enc2b (a :: x) >>> 2) = enc2b x := by rw [shr_two_eq, enc2b_cons_div hk]
    simp only [List.length_cons, applyPermAll]
    rw [hm, hd, hget a, applyPermAll_eq hk p π hget x]
    rfl

private theorem applyPermZero_eq {k : Nat} (hk : k ≤ 4) (hk0 : 0 < k) (p : Nat) (π : Fin k → Fin k)
    (hget : ∀ a : Fin k, permGet p a.val = (π a).val) :
    ∀ (x : List (Fin k)) (dv : List (Fin 2)), x.length = dv.length →
      applyPermZero p x.length (enc2b x) (enc dv) = enc2b (zeroLead1sK ⟨0, hk0⟩ (x.map π) dv)
  | [], [], _ => rfl
  | a :: x, d0 :: dv, hlen => by
    simp only [List.length_cons] at hlen
    have hd : (enc (d0 :: dv) &&& 1) = d0.val := by
      rw [land_one_eq]; simp only [enc]; have := d0.isLt; omega
    have hdr : (enc (d0 :: dv) >>> 1) = enc dv := by
      rw [shr_one_eq]; simp only [enc]; have := d0.isLt; omega
    have hxr : (enc2b (a :: x) >>> 2) = enc2b x := by rw [shr_two_eq, enc2b_cons_div hk]
    simp only [List.length_cons, applyPermZero, hd]
    by_cases h1 : d0 = 1
    · subst h1
      simp only [Fin.val_one, beq_self_eq_true, ↓reduceIte]
      rw [hxr, hdr, applyPermZero_eq hk hk0 p π hget x dv (by omega)]
      simp [List.map_cons, zeroLead1sK, enc2b]
    · have h0 : d0.val ≠ 1 := fun hv => h1 (Fin.ext hv)
      simp only [show (d0.val == 1) = false by simp [h0], Bool.false_eq_true, ↓reduceIte,
        List.map_cons, zeroLead1sK, h1]
      exact applyPermAll_eq hk p π hget (a :: x)

/-- Two packed permutations `(p, nxt)` and `(p', nxt')` agree on all already-assigned outputs `< nxt`
modulo bijection `π`. -/
private def PermRel {k : Nat} (π : Fin k → Fin k) (p p' nxt : Nat) : Prop :=
  IsPerm k p ∧ IsPerm k p' ∧
  ∀ a : Fin k, (permGet p' (π a).val < nxt ↔ permGet p a.val < nxt) ∧
    (permGet p a.val < nxt → permGet p' (π a).val = permGet p a.val)

private theorem permRel_id {k : Nat} (hk : k ≤ 4) (π : Fin k → Fin k) :
    PermRel π permId permId 0 :=
  ⟨isPerm_id hk, isPerm_id hk, fun _ => ⟨by omega, by omega⟩⟩

private theorem permRel_step {k : Nat} (hk : k ≤ 4) {π : Fin k → Fin k}
    (hinj : ∀ a b, π a = π b → a = b) {p p' nxt : Nat} (hrel : PermRel π p p' nxt)
    (a : Fin k) (hnxt : nxt < k) (hge : ¬ permGet p a.val < nxt) :
    let v := permGet p a.val
    let v' := permGet p' (π a).val
    PermRel π (swapOut v nxt p) (swapOut v' nxt p') (nxt + 1) := by
  rcases hrel with ⟨hp, hp', hag⟩
  have hv_lt : permGet p a.val < k := by
    rcases hp with ⟨ρ, _, _, _, hg⟩; rw [hg a]; exact (ρ a).isLt
  have hv'_lt : permGet p' (π a).val < k := by
    rcases hp' with ⟨ρ', _, _, _, hg'⟩; rw [hg' (π a)]; exact (ρ' (π a)).isLt
  have hge' : ¬ permGet p' (π a).val < nxt := fun h => hge ((hag a).1.mp h)
  have hp_inj : ∀ x y : Fin k, permGet p x.val = permGet p y.val → x = y := by
    rcases hp with ⟨ρ, ρinv, hl, _, hg⟩
    intro x y hxy; rw [hg x, hg y] at hxy
    have h1 := congrArg ρinv (Fin.ext hxy); rwa [hl, hl] at h1
  have hp'_inj : ∀ x y : Fin k, permGet p' x.val = permGet p' y.val → x = y := by
    rcases hp' with ⟨ρ', ρ'inv, hl', _, hg'⟩
    intro x y hxy; rw [hg' x, hg' y] at hxy
    have h1 := congrArg ρ'inv (Fin.ext hxy); rwa [hl', hl'] at h1
  refine ⟨isPerm_swapOut hk hp hv_lt hnxt, isPerm_swapOut hk hp' hv'_lt hnxt, fun b => ?_⟩
  rw [permGet_swapOut (Nat.lt_of_lt_of_le hv_lt hk) (Nat.lt_of_lt_of_le hnxt hk)
        (Nat.lt_of_lt_of_le b.isLt hk),
      permGet_swapOut (Nat.lt_of_lt_of_le hv'_lt hk) (Nat.lt_of_lt_of_le hnxt hk)
        (Nat.lt_of_lt_of_le (π b).isLt hk)]
  by_cases hba : b = a
  · subst hba
    simp [swapVal]
  · have hpi_ne : π b ≠ π a := fun h => hba (hinj b a h)
    have hpb_ne_v : permGet p b.val ≠ permGet p a.val := fun h => hba (hp_inj b a h)
    have hpb'_ne_v' : permGet p' (π b).val ≠ permGet p' (π a).val := fun h => hpi_ne (hp'_inj (π b) (π a) h)
    by_cases hlt : permGet p b.val < nxt
    · have heq := (hag b).2 hlt
      have hne1 : permGet p b.val ≠ nxt := by omega
      have hne2 : permGet p' (π b).val ≠ nxt := by omega
      have hs1 : swapVal (permGet p a.val) nxt (permGet p b.val) = permGet p b.val := by
        simp [swapVal, hpb_ne_v, hne1]
      have hs2 : swapVal (permGet p' (π a).val) nxt (permGet p' (π b).val) = permGet p' (π b).val := by
        simp [swapVal, hpb'_ne_v', hne2]
      rw [hs1, hs2, heq]
      exact ⟨by omega, fun _ => rfl⟩
    · have hlt' : ¬ permGet p' (π b).val < nxt := fun h => hlt ((hag b).1.mp h)
      have hge1 : ¬ swapVal (permGet p a.val) nxt (permGet p b.val) < nxt + 1 := by
        unfold swapVal
        simp only [show (permGet p b.val == permGet p a.val) = false by simp [hpb_ne_v],
          Bool.false_eq_true, ↓reduceIte]
        by_cases hbn : permGet p b.val = nxt
        · simp only [hbn, beq_self_eq_true, ↓reduceIte]
          have hvn : permGet p a.val ≠ nxt := fun hv => hpb_ne_v (by omega)
          omega
        · simp only [show (permGet p b.val == nxt) = false by simp [hbn], Bool.false_eq_true, ↓reduceIte]
          omega
      have hge2 : ¬ swapVal (permGet p' (π a).val) nxt (permGet p' (π b).val) < nxt + 1 := by
        unfold swapVal
        simp only [show (permGet p' (π b).val == permGet p' (π a).val) = false by simp [hpb'_ne_v'],
          Bool.false_eq_true, ↓reduceIte]
        by_cases hbn : permGet p' (π b).val = nxt
        · simp only [hbn, beq_self_eq_true, ↓reduceIte]
          have hvn : permGet p' (π a).val ≠ nxt := fun hv => hpb'_ne_v' (by omega)
          omega
        · simp only [show (permGet p' (π b).val == nxt) = false by simp [hbn], Bool.false_eq_true, ↓reduceIte]
          omega
      exact ⟨⟨fun h => absurd h hge2, fun h => absurd h hge1⟩, fun h => absurd h hge1⟩

/-- Monotonicity: once `permGet p a < nxt`, further `scanAll` steps never change `permGet p a` or
decrease `nxt`. -/
private theorem scanAll_mono {k : Nat} (hk : k ≤ 4) :
    ∀ n t p nxt, IsPerm k p →
      nxt ≤ (scanAll k n t p nxt).2 ∧
      ∀ a : Fin k, permGet p a.val < nxt →
        permGet (scanAll k n t p nxt).1 a.val = permGet p a.val
  | 0, _, _, _, _ => ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | n + 1, t, p, nxt, hp => by
    simp only [scanAll]
    split
    · exact scanAll_mono hk n _ _ _ hp
    · split
      · rename_i hge hcond
        have ⟨hv, hnxt⟩ : permGet p (t &&& 3) < k ∧ nxt < k := by
          simpa [Bool.and_eq_true, decide_eq_true_eq] using hcond
        have ⟨hle, hkeep⟩ := scanAll_mono hk n (t >>> 2) (swapOut (permGet p (t &&& 3)) nxt p)
          (nxt + 1) (isPerm_swapOut hk hp hv hnxt)
        refine ⟨by omega, fun a ha => ?_⟩
        have hsw : permGet (swapOut (permGet p (t &&& 3)) nxt p) a.val = permGet p a.val := by
          rw [permGet_swapOut (Nat.lt_of_lt_of_le hv hk) (Nat.lt_of_lt_of_le hnxt hk)
                (Nat.lt_of_lt_of_le a.isLt hk)]
          unfold swapVal
          have h1 : permGet p a.val ≠ permGet p (t &&& 3) := by omega
          have h2 : permGet p a.val ≠ nxt := by omega
          simp [h1, h2]
        rw [hkeep a (by omega), hsw]
      · exact scanAll_mono hk n _ _ _ hp

private theorem scanAll_visited {k : Nat} (hk : k ≤ 4) :
    ∀ (x : List (Fin k)) (p nxt : Nat), IsPerm k p →
      ∀ a ∈ x, permGet (scanAll k x.length (enc2b x) p nxt).1 a.val <
        (scanAll k x.length (enc2b x) p nxt).2
  | [], _, _, _, _, ha => by cases ha
  | b :: x, p, nxt, hp, a, ha => by
    have hm : (enc2b (b :: x) &&& 3) = b.val := by rw [land_three_eq, enc2b_cons_mod hk]
    have hd : (enc2b (b :: x) >>> 2) = enc2b x := by rw [shr_two_eq, enc2b_cons_div hk]
    simp only [List.length_cons, scanAll, hm, hd]
    have hb_lt : permGet p b.val < k := by
      rcases hp with ⟨ρ, _, _, _, hg⟩; rw [hg b]; exact (ρ b).isLt
    by_cases hlt : permGet p b.val < nxt
    · simp only [hlt, ↓reduceIte]
      rcases List.mem_cons.mp ha with rfl | hmem
      · have ⟨hle, hkeep⟩ := scanAll_mono hk x.length (enc2b x) p nxt hp
        rw [hkeep a hlt]; omega
      · exact scanAll_visited hk x p nxt hp a hmem
    · simp only [hlt, ↓reduceIte]
      have hnxt_lt : nxt < k := by omega
      have hcond : (permGet p b.val < k && nxt < k) = true := by simp [hb_lt, hnxt_lt]
      simp only [hcond, ↓reduceIte]
      have hp' := isPerm_swapOut hk hp hb_lt hnxt_lt
      rcases List.mem_cons.mp ha with rfl | hmem
      · have hsw : permGet (swapOut (permGet p a.val) nxt p) a.val = nxt := by
          rw [permGet_swapOut (Nat.lt_of_lt_of_le hb_lt hk) (Nat.lt_of_lt_of_le hnxt_lt hk)
                (Nat.lt_of_lt_of_le a.isLt hk)]
          simp [swapVal]
        have ⟨hle, hkeep⟩ := scanAll_mono hk x.length (enc2b x) (swapOut (permGet p a.val) nxt p) (nxt + 1) hp'
        rw [hkeep a (by omega), hsw]; omega
      · exact scanAll_visited hk x _ _ hp' a hmem

private theorem scanAll_permRel {k : Nat} (hk : k ≤ 4) {π : Fin k → Fin k}
    (hinj : ∀ a b, π a = π b → a = b) :
    ∀ (x : List (Fin k)) (p p' nxt : Nat), PermRel π p p' nxt →
      (scanAll k x.length (enc2b (x.map π)) p' nxt).2 = (scanAll k x.length (enc2b x) p nxt).2 ∧
      PermRel π (scanAll k x.length (enc2b x) p nxt).1
                (scanAll k x.length (enc2b (x.map π)) p' nxt).1
                (scanAll k x.length (enc2b x) p nxt).2
  | [], p, p', nxt, hrel => ⟨rfl, hrel⟩
  | b :: x, p, p', nxt, hrel => by
    have hm1 : (enc2b (b :: x) &&& 3) = b.val := by rw [land_three_eq, enc2b_cons_mod hk]
    have hd1 : (enc2b (b :: x) >>> 2) = enc2b x := by rw [shr_two_eq, enc2b_cons_div hk]
    have hm2 : (enc2b ((b :: x).map π) &&& 3) = (π b).val := by
      simp only [List.map_cons]; rw [land_three_eq, enc2b_cons_mod hk]
    have hd2 : (enc2b ((b :: x).map π) >>> 2) = enc2b (x.map π) := by
      simp only [List.map_cons]; rw [shr_two_eq, enc2b_cons_div hk]
    simp only [List.length_cons, scanAll, hm1, hd1, hm2, hd2]
    by_cases hlt : permGet p b.val < nxt
    · have hlt' : permGet p' (π b).val < nxt := (hrel.2.2 b).1.mpr hlt
      simp only [hlt, hlt', ↓reduceIte]
      exact scanAll_permRel hk hinj x p p' nxt hrel
    · have hlt' : ¬ permGet p' (π b).val < nxt := fun h => hlt ((hrel.2.2 b).1.mp h)
      have hv_lt : permGet p b.val < k := by
        rcases hrel.1 with ⟨ρ, _, _, _, hg⟩; rw [hg b]; exact (ρ b).isLt
      have hv'_lt : permGet p' (π b).val < k := by
        rcases hrel.2.1 with ⟨ρ', _, _, _, hg'⟩; rw [hg' (π b)]; exact (ρ' (π b)).isLt
      have hnxt : nxt < k := by omega
      simp only [hlt, hlt', hv_lt, hv'_lt, hnxt, decide_true, Bool.and_self, ↓reduceIte]
      exact scanAll_permRel hk hinj x _ _ (nxt + 1) (permRel_step hk hinj hrel b hnxt hlt)

private theorem scanActive_permRel {k : Nat} (hk : k ≤ 4) {π : Fin k → Fin k}
    (hinj : ∀ a b, π a = π b → a = b) :
    ∀ (x : List (Fin k)) (d : List (Fin 2)) (p p' nxt : Nat), x.length = d.length → PermRel π p p' nxt →
      (scanActive k x.length (enc2b (x.map π)) (enc d) p' nxt).2 =
        (scanActive k x.length (enc2b x) (enc d) p nxt).2 ∧
      PermRel π (scanActive k x.length (enc2b x) (enc d) p nxt).1
                (scanActive k x.length (enc2b (x.map π)) (enc d) p' nxt).1
                (scanActive k x.length (enc2b x) (enc d) p nxt).2
  | [], [], _, _, _, _, hrel => ⟨rfl, hrel⟩
  | b :: x, d0 :: d, p, p', nxt, hlen, hrel => by
    simp only [List.length_cons] at hlen
    have hd : (enc (d0 :: d) &&& 1) = d0.val := by
      rw [land_one_eq]; simp only [enc]; have := d0.isLt; omega
    have hdr : (enc (d0 :: d) >>> 1) = enc d := by
      rw [shr_one_eq]; simp only [enc]; have := d0.isLt; omega
    have hxr1 : (enc2b (b :: x) >>> 2) = enc2b x := by rw [shr_two_eq, enc2b_cons_div hk]
    have hxr2 : (enc2b ((b :: x).map π) >>> 2) = enc2b (x.map π) := by
      simp only [List.map_cons]; rw [shr_two_eq, enc2b_cons_div hk]
    simp only [List.length_cons, scanActive, hd]
    split
    · rw [hxr1, hxr2, hdr]
      exact scanActive_permRel hk hinj x d p p' nxt (by omega) hrel
    · exact scanAll_permRel hk hinj (b :: x) p p' nxt hrel

private theorem scanActive_mono {k : Nat} (hk : k ≤ 4) :
    ∀ n t d p nxt, IsPerm k p →
      nxt ≤ (scanActive k n t d p nxt).2 ∧
      ∀ a : Fin k, permGet p a.val < nxt →
        permGet (scanActive k n t d p nxt).1 a.val = permGet p a.val
  | 0, _, _, _, _, _ => ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | n + 1, t, d, p, nxt, hp => by
    simp only [scanActive]
    split
    · exact scanActive_mono hk n _ _ _ _ hp
    · exact scanAll_mono hk (n + 1) _ _ _ hp

private theorem applyPermAll_congr {k : Nat} (hk : k ≤ 4) (π : Fin k → Fin k) (p p' : Nat) :
    ∀ (x : List (Fin k)), (∀ a ∈ x, permGet p' (π a).val = permGet p a.val) →
      applyPermAll p' x.length (enc2b (x.map π)) = applyPermAll p x.length (enc2b x)
  | [], _ => rfl
  | b :: x, h => by
    have hm1 : (enc2b (b :: x) &&& 3) = b.val := by rw [land_three_eq, enc2b_cons_mod hk]
    have hd1 : (enc2b (b :: x) >>> 2) = enc2b x := by rw [shr_two_eq, enc2b_cons_div hk]
    have hm2 : (enc2b ((b :: x).map π) &&& 3) = (π b).val := by
      simp only [List.map_cons]; rw [land_three_eq, enc2b_cons_mod hk]
    have hd2 : (enc2b ((b :: x).map π) >>> 2) = enc2b (x.map π) := by
      simp only [List.map_cons]; rw [shr_two_eq, enc2b_cons_div hk]
    simp only [List.length_cons, applyPermAll, hm1, hd1, hm2, hd2,
      h b (List.mem_cons_self ..),
      applyPermAll_congr hk π p p' x (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem applyPermZero_congr_of_scanActive {k : Nat} (hk : k ≤ 4) {π : Fin k → Fin k}
    (p p' nxt : Nat) (hrel : ∀ a : Fin k, permGet p a.val < nxt → permGet p' (π a).val = permGet p a.val) :
    ∀ (x : List (Fin k)) (d : List (Fin 2)) (p0 nxt0 : Nat),
      x.length = d.length → IsPerm k p0 →
      (let r := scanActive k x.length (enc2b x) (enc d) p0 nxt0
       r.2 ≤ nxt ∧ ∀ a : Fin k, permGet r.1 a.val < r.2 → permGet p a.val = permGet r.1 a.val) →
      applyPermZero p' x.length (enc2b (x.map π)) (enc d) =
        applyPermZero p x.length (enc2b x) (enc d)
  | [], [], _, _, _, _, _ => rfl
  | b :: x, d0 :: d, p0, nxt0, hlen, hp0, hsc => by
    simp only [List.length_cons] at hlen
    have hd : (enc (d0 :: d) &&& 1) = d0.val := by
      rw [land_one_eq]; simp only [enc]; have := d0.isLt; omega
    have hdr : (enc (d0 :: d) >>> 1) = enc d := by
      rw [shr_one_eq]; simp only [enc]; have := d0.isLt; omega
    have hxr1 : (enc2b (b :: x) >>> 2) = enc2b x := by rw [shr_two_eq, enc2b_cons_div hk]
    have hxr2 : (enc2b ((b :: x).map π) >>> 2) = enc2b (x.map π) := by
      simp only [List.map_cons]; rw [shr_two_eq, enc2b_cons_div hk]
    simp only [List.length_cons, applyPermZero, hd]
    by_cases h1 : d0.val == 1
    · simp only [h1, ↓reduceIte, hxr1, hxr2, hdr]
      congr 1
      have hsc_eq : scanActive k (b :: x).length (enc2b (b :: x)) (enc (d0 :: d)) p0 nxt0 =
          scanActive k x.length (enc2b x) (enc d) p0 nxt0 := by
        simp only [List.length_cons, scanActive, hd, h1, ↓reduceIte, hxr1, hdr]
      have hsc' : let r := scanActive k x.length (enc2b x) (enc d) p0 nxt0
          r.2 ≤ nxt ∧ ∀ a : Fin k, permGet r.1 a.val < r.2 → permGet p a.val = permGet r.1 a.val := by
        rwa [← hsc_eq]
      exact applyPermZero_congr_of_scanActive hk p p' nxt hrel x d p0 nxt0 (by omega) hp0 hsc'
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hsc_eq : scanActive k (b :: x).length (enc2b (b :: x)) (enc (d0 :: d)) p0 nxt0 =
          scanAll k (x.length + 1) (enc2b (b :: x)) p0 nxt0 := by
        simp only [List.length_cons, scanActive, hd, h1, Bool.false_eq_true, ↓reduceIte]
      have hsc' : let r := scanAll k (x.length + 1) (enc2b (b :: x)) p0 nxt0
          r.2 ≤ nxt ∧ ∀ a : Fin k, permGet r.1 a.val < r.2 → permGet p a.val = permGet r.1 a.val := by
        rwa [← hsc_eq]
      refine applyPermAll_congr hk π p p' (b :: x) fun a ha => ?_
      have hvis := scanAll_visited hk (b :: x) p0 nxt0 hp0 a ha
      have hpeq := hsc'.2 a hvis
      exact hrel a (by rw [hpeq]; exact Nat.lt_of_lt_of_le hvis hsc'.1)

/-- `canonPairK` is invariant under every alphabet permutation `π : Fin k → Fin k`. -/
theorem canonPairK_perm {k : Nat} (hk : k ≤ 4) {π : Fin k → Fin k}
    (hinj : ∀ a b, π a = π b → a = b) (w : Nat) {x y : List (Fin k)} {dv dh : List (Fin 2)}
    (hx : x.length = w) (hy : y.length = w) (hdv : dv.length = w) (hdh : dh.length = w) :
    canonPairK k w (enc2b (x.map π)) (enc2b (y.map π)) (enc dv) (enc dh) =
      canonPairK k w (enc2b x) (enc2b y) (enc dv) (enc dh) := by
  unfold canonPairK canonPermK
  dsimp only []
  have hr1 := scanActive_permRel hk hinj x dv permId permId 0 (by omega) (permRel_id hk π)
  rw [hx] at hr1
  have hr2 := scanActive_permRel hk hinj y dh
    (scanActive k w (enc2b x) (enc dv) permId 0).1
    (scanActive k w (enc2b (x.map π)) (enc dv) permId 0).1
    (scanActive k w (enc2b x) (enc dv) permId 0).2
    (by omega) hr1.2
  rw [hy] at hr2
  rw [hr1.1]
  let r1 := scanActive k w (enc2b x) (enc dv) permId 0
  let r2 := scanActive k w (enc2b y) (enc dh) r1.1 r1.2
  let r1' := scanActive k w (enc2b (x.map π)) (enc dv) permId 0
  let r2' := scanActive k w (enc2b (y.map π)) (enc dh) r1'.1 r1.2
  have hrel2 : ∀ a : Fin k, permGet r2.1 a.val < r2.2 → permGet r2'.1 (π a).val = permGet r2.1 a.val :=
    fun a ha => (hr2.2.2.2 a).2 ha
  have hm2 := scanActive_mono hk w (enc2b y) (enc dh) r1.1 r1.2
    (isPerm_scanActive hk w (enc2b x) (enc dv) permId 0 (isPerm_id hk))
  have hx_eq : applyPermZero r2'.1 w (enc2b (x.map π)) (enc dv) =
      applyPermZero r2.1 w (enc2b x) (enc dv) := by
    rw [← hx]
    exact applyPermZero_congr_of_scanActive hk r2.1 r2'.1 r2.2 hrel2 x dv permId 0 (by omega)
      (isPerm_id hk) (by rw [hx]; exact hm2)
  have hy_eq : applyPermZero r2'.1 w (enc2b (y.map π)) (enc dh) =
      applyPermZero r2.1 w (enc2b y) (enc dh) := by
    rw [← hy]
    exact applyPermZero_congr_of_scanActive hk r2.1 r2'.1 r2.2 hrel2 y dh r1.1 r1.2 (by omega)
      (isPerm_scanActive hk w (enc2b x) (enc dv) permId 0 (isPerm_id hk))
      (by rw [hy]; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩)
  exact Prod.ext hx_eq hy_eq

private theorem scanActive_zeroLead1s {k : Nat} (hk : k ≤ 4) (z : Fin k) :
    ∀ (x : List (Fin k)) (d : List (Fin 2)) (p nxt : Nat), x.length = d.length →
      scanActive k x.length (enc2b (zeroLead1sK z x d)) (enc d) p nxt =
        scanActive k x.length (enc2b x) (enc d) p nxt
  | [], [], _, _, _ => rfl
  | a :: x, d0 :: d, p, nxt, hlen => by
    simp only [List.length_cons] at hlen
    have hd : (enc (d0 :: d) &&& 1) = d0.val := by
      rw [land_one_eq]; simp only [enc]; have := d0.isLt; omega
    have hdr : (enc (d0 :: d) >>> 1) = enc d := by
      rw [shr_one_eq]; simp only [enc]; have := d0.isLt; omega
    simp only [List.length_cons, zeroLead1sK]
    by_cases h1 : d0 = 1
    · subst h1
      have hxr1 : (enc2b (z :: zeroLead1sK z x d) >>> 2) = enc2b (zeroLead1sK z x d) := by
        rw [shr_two_eq, enc2b_cons_div hk]
      have hxr2 : (enc2b (a :: x) >>> 2) = enc2b x := by rw [shr_two_eq, enc2b_cons_div hk]
      simp only [↓reduceIte, scanActive, hd, Fin.val_one, beq_self_eq_true, hxr1, hxr2, hdr]
      exact scanActive_zeroLead1s hk z x d p nxt (by omega)
    · simp only [h1, ↓reduceIte]

private theorem applyPermZero_zeroLead1s {k : Nat} (hk : k ≤ 4) (z : Fin k) (p : Nat) :
    ∀ (x : List (Fin k)) (d : List (Fin 2)), x.length = d.length →
      applyPermZero p x.length (enc2b (zeroLead1sK z x d)) (enc d) =
        applyPermZero p x.length (enc2b x) (enc d)
  | [], [], _ => rfl
  | a :: x, d0 :: d, hlen => by
    simp only [List.length_cons] at hlen
    have hd : (enc (d0 :: d) &&& 1) = d0.val := by
      rw [land_one_eq]; simp only [enc]; have := d0.isLt; omega
    have hdr : (enc (d0 :: d) >>> 1) = enc d := by
      rw [shr_one_eq]; simp only [enc]; have := d0.isLt; omega
    simp only [List.length_cons, zeroLead1sK]
    by_cases h1 : d0 = 1
    · subst h1
      have hxr1 : (enc2b (z :: zeroLead1sK z x d) >>> 2) = enc2b (zeroLead1sK z x d) := by
        rw [shr_two_eq, enc2b_cons_div hk]
      have hxr2 : (enc2b (a :: x) >>> 2) = enc2b x := by rw [shr_two_eq, enc2b_cons_div hk]
      simp only [↓reduceIte, applyPermZero, hd, Fin.val_one, beq_self_eq_true, hxr1, hxr2, hdr]
      rw [applyPermZero_zeroLead1s hk z p x d (by omega)]
    · simp only [h1, ↓reduceIte]

/-- `canonK` is invariant under `S_k` permutations. -/
theorem canonK_perm {k : Nat} (hk : k ≤ 4) {π : Fin k → Fin k}
    (hinj : ∀ a b, π a = π b → a = b) (w : Nat) {x y : List (Fin k)} {dv dh : List (Fin 2)}
    (hx : x.length = w) (hy : y.length = w) (hdv : dv.length = w) (hdh : dh.length = w) :
    canonK k w (enc2b (x.map π)) (enc2b (y.map π)) (enc dv) (enc dh) =
      canonK k w (enc2b x) (enc2b y) (enc dv) (enc dh) := by
  unfold canonK
  rw [canonPairK_perm hk hinj w hx hy hdv hdh, canonPairK_perm hk hinj w hy hx hdh hdv]

/-- `canonK` is invariant under leg-swap (`Z_2`). -/
theorem canonK_swap (k w x y dv dh : Nat) :
    canonK k w y x dh dv = canonK k w x y dv dh := by
  unfold canonK
  by_cases h1 : dh < dv
  · have h2 : ¬ dv < dh := by omega
    simp [h1, h2]
  · by_cases h2 : dv < dh
    · simp [h1, h2]
    · have heq : dv = dh := by omega
      subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte]
      generalize canonPairK k w x y dv dv = r1
      generalize canonPairK k w y x dv dv = r2
      rcases r1 with ⟨a1, b1⟩
      rcases r2 with ⟨a2, b2⟩
      by_cases hlt1 : a1 < a2
      · have h2' : ¬ a2 < a1 := by omega
        have hne : (a2 == a1) = false := by simp [show a2 ≠ a1 by omega]
        simp [hlt1, h2', hne]
      · by_cases hlt2 : a2 < a1
        · have hne : (a1 == a2) = false := by simp [show a1 ≠ a2 by omega]
          simp [hlt1, hlt2, hne]
        · have ha : a1 = a2 := by omega
          subst ha
          simp only [Nat.lt_irrefl, beq_self_eq_true, Bool.true_and, Bool.false_or, decide_false]
          by_cases hb1 : b1 ≤ b2
          · by_cases hb2 : b2 ≤ b1
            · have hb : b1 = b2 := by omega
              subst hb; simp
            · simp [hb1, hb2]
          · have hb2 : b2 ≤ b1 := by omega
            simp [hb1, hb2]

/-- `canonK` is invariant under two-sided `Lead1s` erasure. -/
theorem canonK_zeroLead1s {k : Nat} (hk : k ≤ 4) (z : Fin k) (w : Nat)
    {x y : List (Fin k)} {dv dh : List (Fin 2)}
    (hx : x.length = w) (hy : y.length = w) (hdv : dv.length = w) (hdh : dh.length = w) :
    canonK k w (enc2b (zeroLead1sK z x dv)) (enc2b (zeroLead1sK z y dh)) (enc dv) (enc dh) =
      canonK k w (enc2b x) (enc2b y) (enc dv) (enc dh) := by
  have hp : ∀ (a b : List (Fin k)) (da db : List (Fin 2)),
      a.length = w → b.length = w → da.length = w → db.length = w →
      canonPairK k w (enc2b (zeroLead1sK z a da)) (enc2b (zeroLead1sK z b db)) (enc da) (enc db) =
        canonPairK k w (enc2b a) (enc2b b) (enc da) (enc db) := by
    intro a b da db ha hb hda hdb
    unfold canonPairK canonPermK
    dsimp only []
    have hs1 := scanActive_zeroLead1s hk z a da permId 0 (by omega)
    rw [ha] at hs1
    rw [hs1]
    have hs2 := scanActive_zeroLead1s hk z b db
      (scanActive k w (enc2b a) (enc da) permId 0).1
      (scanActive k w (enc2b a) (enc da) permId 0).2 (by omega)
    rw [hb] at hs2
    rw [hs2]
    have ha1 := applyPermZero_zeroLead1s hk z
      (scanActive k w (enc2b b) (enc db)
        (scanActive k w (enc2b a) (enc da) permId 0).1
        (scanActive k w (enc2b a) (enc da) permId 0).2).1 a da (by omega)
    rw [ha] at ha1
    have hb1 := applyPermZero_zeroLead1s hk z
      (scanActive k w (enc2b b) (enc db)
        (scanActive k w (enc2b a) (enc da) permId 0).1
        (scanActive k w (enc2b a) (enc da) permId 0).2).1 b db (by omega)
    rw [hb] at hb1
    rw [ha1, hb1]
  unfold canonK
  dsimp only []
  rw [hp x y dv dh hx hy hdv hdh, hp y x dh dv hy hx hdh hdv]

/-- Every `(x, y, dv, dh)` maps under `canonK` to a state obtained by optional leg-swap,
some bijection `π : Fin k → Fin k`, and two-sided `zeroLead1sK ⟨0, hk0⟩`. -/
theorem canonK_exists_orbit {k : Nat} (hk : k ≤ 4) (hk0 : 0 < k) (w : Nat)
    {x y : List (Fin k)} {dv dh : List (Fin 2)}
    (hx : x.length = w) (hy : y.length = w) (hdv : dv.length = w) (hdh : dh.length = w) :
    ∃ (cx cy : List (Fin k)) (cdv cdh : List (Fin 2)),
      cx.length = w ∧ cy.length = w ∧ cdv.length = w ∧ cdh.length = w ∧
      canonK k w (enc2b x) (enc2b y) (enc dv) (enc dh) = (enc cdv, enc cdh, enc2b cx, enc2b cy) ∧
      ∃ (π πinv : Fin k → Fin k), (∀ a, πinv (π a) = a) ∧ (∀ a, π (πinv a) = a) ∧
        ((cx = zeroLead1sK ⟨0, hk0⟩ (x.map π) dv ∧ cy = zeroLead1sK ⟨0, hk0⟩ (y.map π) dh ∧
          cdv = dv ∧ cdh = dh) ∨
         (cx = zeroLead1sK ⟨0, hk0⟩ (y.map π) dh ∧ cy = zeroLead1sK ⟨0, hk0⟩ (x.map π) dv ∧
          cdv = dh ∧ cdh = dv)) := by
  have hlenZ : ∀ (z : Fin k) (t : List (Fin k)) (d : List (Fin 2)), (zeroLead1sK z t d).length = t.length := by
    intro z t
    induction t with
    | nil => intro d; cases d <;> rfl
    | cons _ t ih =>
      intro d; cases d with
      | nil => rfl
      | cons d0 d => simp only [zeroLead1sK]; split <;> simp [ih d]
  have hpair : ∀ (a b : List (Fin k)) (da db : List (Fin 2)),
      a.length = w → b.length = w → da.length = w → db.length = w →
      ∃ (π πinv : Fin k → Fin k), (∀ c, πinv (π c) = c) ∧ (∀ c, π (πinv c) = c) ∧
        canonPairK k w (enc2b a) (enc2b b) (enc da) (enc db) =
          (enc2b (zeroLead1sK ⟨0, hk0⟩ (a.map π) da), enc2b (zeroLead1sK ⟨0, hk0⟩ (b.map π) db)) := by
    intro a b da db ha hb hda hdb
    obtain ⟨π, πinv, hl, hr, hget⟩ := isPerm_canonPermK hk w (enc2b a) (enc2b b) (enc da) (enc db)
    refine ⟨π, πinv, hl, hr, ?_⟩
    unfold canonPairK
    dsimp only []
    have e1 := applyPermZero_eq hk hk0 (canonPermK k w (enc2b a) (enc2b b) (enc da) (enc db)) π hget a da (by omega)
    have e2 := applyPermZero_eq hk hk0 (canonPermK k w (enc2b a) (enc2b b) (enc da) (enc db)) π hget b db (by omega)
    rw [ha] at e1; rw [hb] at e2; rw [e1, e2]
  obtain ⟨π1, π1inv, hl1, hr1, hp1⟩ := hpair x y dv dh hx hy hdv hdh
  obtain ⟨π2, π2inv, hl2, hr2, hp2⟩ := hpair y x dh dv hy hx hdh hdv
  have hopt1 : ∃ (cx cy : List (Fin k)) (cdv cdh : List (Fin 2)),
      cx.length = w ∧ cy.length = w ∧ cdv.length = w ∧ cdh.length = w ∧
      (enc dv, enc dh, (canonPairK k w (enc2b x) (enc2b y) (enc dv) (enc dh)).1,
        (canonPairK k w (enc2b x) (enc2b y) (enc dv) (enc dh)).2) =
        (enc cdv, enc cdh, enc2b cx, enc2b cy) ∧
      ∃ (π πinv : Fin k → Fin k), (∀ a, πinv (π a) = a) ∧ (∀ a, π (πinv a) = a) ∧
        ((cx = zeroLead1sK ⟨0, hk0⟩ (x.map π) dv ∧ cy = zeroLead1sK ⟨0, hk0⟩ (y.map π) dh ∧
          cdv = dv ∧ cdh = dh) ∨
         (cx = zeroLead1sK ⟨0, hk0⟩ (y.map π) dh ∧ cy = zeroLead1sK ⟨0, hk0⟩ (x.map π) dv ∧
          cdv = dh ∧ cdh = dv)) := by
    refine ⟨zeroLead1sK ⟨0, hk0⟩ (x.map π1) dv, zeroLead1sK ⟨0, hk0⟩ (y.map π1) dh, dv, dh,
      by rw [hlenZ, List.length_map, hx], by rw [hlenZ, List.length_map, hy], hdv, hdh,
      by rw [hp1], π1, π1inv, hl1, hr1, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  have hopt2 : ∃ (cx cy : List (Fin k)) (cdv cdh : List (Fin 2)),
      cx.length = w ∧ cy.length = w ∧ cdv.length = w ∧ cdh.length = w ∧
      (enc dh, enc dv, (canonPairK k w (enc2b y) (enc2b x) (enc dh) (enc dv)).1,
        (canonPairK k w (enc2b y) (enc2b x) (enc dh) (enc dv)).2) =
        (enc cdv, enc cdh, enc2b cx, enc2b cy) ∧
      ∃ (π πinv : Fin k → Fin k), (∀ a, πinv (π a) = a) ∧ (∀ a, π (πinv a) = a) ∧
        ((cx = zeroLead1sK ⟨0, hk0⟩ (x.map π) dv ∧ cy = zeroLead1sK ⟨0, hk0⟩ (y.map π) dh ∧
          cdv = dv ∧ cdh = dh) ∨
         (cx = zeroLead1sK ⟨0, hk0⟩ (y.map π) dh ∧ cy = zeroLead1sK ⟨0, hk0⟩ (x.map π) dv ∧
          cdv = dh ∧ cdh = dv)) := by
    refine ⟨zeroLead1sK ⟨0, hk0⟩ (y.map π2) dh, zeroLead1sK ⟨0, hk0⟩ (x.map π2) dv, dh, dv,
      by rw [hlenZ, List.length_map, hy], by rw [hlenZ, List.length_map, hx], hdh, hdv,
      by rw [hp2], π2, π2inv, hl2, hr2, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
  unfold canonK
  dsimp only []
  by_cases h1 : enc dv < enc dh
  · simp only [h1, ↓reduceIte]; exact hopt1
  · simp only [h1, ↓reduceIte]
    by_cases h2 : enc dh < enc dv
    · simp only [h2, ↓reduceIte]; exact hopt2
    · simp only [h2, ↓reduceIte]
      split
      · exact hopt1
      · exact hopt2

/-! ### Trie lookup and kernel-checked `stepKaryCorner` -/

/-- Packed trie lookup for a `k`-ary corner state `(x, y, dv, dh)` via `canonK`. -/
noncomputable def lookCanonK (k w w4 bk wb W L P : Nat) (T : Trie) (x y dv dh : Nat) : Nat :=
  let c := canonK k w x y dv dh
  let keyA := c.1 + P * (c.2.1 + P * c.2.2.1)
  lookT w4 bk wb W L T keyA c.2.2.2

/-- Membership predicate backed by `T`. -/
def memKary (k w w4 bk wb W L P : Nat) (T : Trie)
    (x y : List (Fin k)) (dv dh : List (Fin 2)) : Prop :=
  x.length = w ∧ y.length = w ∧ dv.length = w ∧ dh.length = w ∧
  lookCanonK k w w4 bk wb W L P T (enc2b x) (enc2b y) (enc dv) (enc dh) ≠ 0

/-- Potential function backed by `T`. -/
noncomputable def uKary (k w w4 bk wb W L P : Nat) (T : Trie)
    (x y : List (Fin k)) (dv dh : List (Fin 2)) : Nat :=
  lookCanonK k w w4 bk wb W L P T (enc2b x) (enc2b y) (enc dv) (enc dh) >>> 2

/-- Evaluate all `b < m` children of a `DOWN` move: returns `(all_present, sum_u)`. -/
noncomputable def evalKaryDown (k w w4 bk wb W L P H Q4 : Nat) (T : Trie)
    (x' y dv' dh : Nat) : Nat → Bool × Nat
  | 0 => (true, 0)
  | b + 1 =>
    let rest := evalKaryDown k w w4 bk wb W L P H Q4 T x' y dv' dh b
    if !rest.1 then (false, 0)
    else
      let row := karyRowF w b y dh
      let nx := x' + b * Q4
      let ndv := dv' + row.2 * H
      let wbv := lookCanonK k w w4 bk wb W L P T nx y ndv row.1
      if wbv == 0 then (false, 0) else (true, rest.2 + (wbv >>> 2))

/-- Evaluate all `b < m` children of a `RIGHT` move: returns `(all_present, sum_u)`. -/
noncomputable def evalKaryRight (k w w4 bk wb W L P H Q4 : Nat) (T : Trie)
    (x y' dv dh' : Nat) : Nat → Bool × Nat
  | 0 => (true, 0)
  | b + 1 =>
    let rest := evalKaryRight k w w4 bk wb W L P H Q4 T x y' dv dh' b
    if !rest.1 then (false, 0)
    else
      let row := karyRowF w b x dv
      let ny := y' + b * Q4
      let ndh := dh' + row.2 * H
      let wbv := lookCanonK k w w4 bk wb W L P T x ny row.1 ndh
      if wbv == 0 then (false, 0) else (true, rest.2 + (wbv >>> 2))

/-- Single-state kernel check for `KaryCornerStep` at key `(keyA, y)` with packed word `a`.
Returns `0` on pass, `1` on failure. -/
noncomputable def stepKaryCorner (k w w4 bk S R K wb W L P P2 H Q4 : Nat) (T : Trie)
    (keyA lo _p i a : Nat) : Nat :=
  if a == 0 then 0
  else
    let u := a >>> 2
    if K < u then 1
    else
      let mv := a &&& 3
      let y := lo + L * i
      let dv := keyA % P
      let dh := (keyA / P) % P
      let x := keyA / P2
      if mv == 1 then
        let dv0 := dv &&& 1
        let ev := evalKaryDown k w w4 bk wb W L P H Q4 T (x >>> 2) y (dv >>> 1) dh k
        if ev.1 && decide (k * (u + R) ≤ k * S * dv0 + ev.2) then 0 else 1
      else if mv == 2 then
        let dh0 := dh &&& 1
        let ev := evalKaryRight k w w4 bk wb W L P H Q4 T x (y >>> 2) dv (dh >>> 1) k
        if ev.1 && decide (k * (u + R) ≤ k * S * dh0 + ev.2) then 0 else 1
      else 1

/-! ### Soundness of `evalKaryDown` / `evalKaryRight` and `karyCornerCert_of_checkF` -/

private theorem evalKaryDown_sound {k w w4 bk wb W L P H Q4 : Nat} (T : Trie)
    (hk : k ≤ 4) (hH : H = 2 ^ (w - 1)) (hQ4 : Q4 = 4 ^ (w - 1))
    {x' y : List (Fin k)} {dv' dh : List (Fin 2)}
    (hx' : x'.length = w - 1) (hy : y.length = w) (hdv' : dv'.length = w - 1) (hdh : dh.length = w)
    (hw : 0 < w) :
    ∀ (m : Nat) (hm : m ≤ k),
      (evalKaryDown k w w4 bk wb W L P H Q4 T (enc2b x') (enc2b y) (enc dv') (enc dh) m).1 = true →
      (∀ (i : Fin m),
        let b : Fin k := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
        memKary k w w4 bk wb W L P T (x' ++ [b]) y
          (dv' ++ [karyCornerRowCarry b y dh]) (karyCornerRowArm b y dh)) ∧
      (evalKaryDown k w w4 bk wb W L P H Q4 T (enc2b x') (enc2b y) (enc dv') (enc dh) m).2 =
        ((List.finRange m).map fun i =>
          let b : Fin k := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
          uKary k w w4 bk wb W L P T (x' ++ [b]) y
            (dv' ++ [karyCornerRowCarry b y dh]) (karyCornerRowArm b y dh)).sum := by
  intro m hm
  induction m with
  | zero => intro _; exact ⟨fun i => absurd i.isLt (by omega), rfl⟩
  | succ m ih =>
    intro hev
    simp only [evalKaryDown] at hev ⊢
    generalize hrest : evalKaryDown k w w4 bk wb W L P H Q4 T (enc2b x') (enc2b y) (enc dv') (enc dh) m = rest at hev ⊢
    cases h1 : rest.1 with
    | false => simp [h1] at hev
    | true =>
      simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hev ⊢
      let bm : Fin k := ⟨m, by omega⟩
      have hrow := karyRowF_eq hk w bm hy hdh
      have hnx : enc2b x' + m * Q4 = enc2b (x' ++ [bm]) := by
        rw [enc2b_append, hx', hQ4]
      have hndv : enc dv' + (karyCornerRowCarry bm y dh).val * H = enc (dv' ++ [karyCornerRowCarry bm y dh]) := by
        rw [enc_append, hdv', hH, Nat.mul_comm]; simp [enc]
      have hwb_ne : lookCanonK k w w4 bk wb W L P T (enc2b (x' ++ [bm])) (enc2b y)
          (enc (dv' ++ [karyCornerRowCarry bm y dh])) (enc (karyCornerRowArm bm y dh)) ≠ 0 := by
        rw [hrow, hnx, hndv] at hev
        intro hz; simp [hz] at hev
      have hih := ih (by omega) (by rw [hrest]; exact h1)
      have hbm_mem : memKary k w w4 bk wb W L P T (x' ++ [bm]) y
          (dv' ++ [karyCornerRowCarry bm y dh]) (karyCornerRowArm bm y dh) :=
        ⟨by simp [hx']; omega, hy, by simp [hdv']; omega,
          by rw [karyCornerRowArm_length bm (by omega), hy], hwb_ne⟩
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i.val < m
        · exact hih.1 ⟨i.val, hi⟩
        · have heqi : i.val = m := by have := i.isLt; omega
          simpa [bm, heqi] using hbm_mem
      · rw [hrow, hnx, hndv]
        simp only [show (lookCanonK k w w4 bk wb W L P T (enc2b (x' ++ [bm])) (enc2b y)
            (enc (dv' ++ [karyCornerRowCarry bm y dh])) (enc (karyCornerRowArm bm y dh)) == 0) = false by
          simp [hwb_ne], Bool.false_eq_true, ↓reduceIte]
        rw [List.finRange_succ_last, List.map_append, List.sum_append]
        simp only [List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        have hsum_prev : rest.2 = ((List.finRange m).map fun i : Fin m =>
            let b : Fin k := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩
            uKary k w w4 bk wb W L P T (x' ++ [b]) y
              (dv' ++ [karyCornerRowCarry b y dh]) (karyCornerRowArm b y dh)).sum := by
          rw [← hrest]; exact hih.2
        rw [hsum_prev]; rfl

private theorem evalKaryRight_sound {k w w4 bk wb W L P H Q4 : Nat} (T : Trie)
    (hk : k ≤ 4) (hH : H = 2 ^ (w - 1)) (hQ4 : Q4 = 4 ^ (w - 1))
    {x y' : List (Fin k)} {dv dh' : List (Fin 2)}
    (hx : x.length = w) (hy' : y'.length = w - 1) (hdv : dv.length = w) (hdh' : dh'.length = w - 1)
    (hw : 0 < w) :
    ∀ (m : Nat) (hm : m ≤ k),
      (evalKaryRight k w w4 bk wb W L P H Q4 T (enc2b x) (enc2b y') (enc dv) (enc dh') m).1 = true →
      (∀ (i : Fin m),
        let b : Fin k := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
        memKary k w w4 bk wb W L P T x (y' ++ [b])
          (karyCornerRowArm b x dv) (dh' ++ [karyCornerRowCarry b x dv])) ∧
      (evalKaryRight k w w4 bk wb W L P H Q4 T (enc2b x) (enc2b y') (enc dv) (enc dh') m).2 =
        ((List.finRange m).map fun i =>
          let b : Fin k := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
          uKary k w w4 bk wb W L P T x (y' ++ [b])
            (karyCornerRowArm b x dv) (dh' ++ [karyCornerRowCarry b x dv])).sum := by
  intro m hm
  induction m with
  | zero => intro _; exact ⟨fun i => absurd i.isLt (by omega), rfl⟩
  | succ m ih =>
    intro hev
    simp only [evalKaryRight] at hev ⊢
    generalize hrest : evalKaryRight k w w4 bk wb W L P H Q4 T (enc2b x) (enc2b y') (enc dv) (enc dh') m = rest at hev ⊢
    cases h1 : rest.1 with
    | false => simp [h1] at hev
    | true =>
      simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hev ⊢
      let bm : Fin k := ⟨m, by omega⟩
      have hrow := karyRowF_eq hk w bm hx hdv
      have hny : enc2b y' + m * Q4 = enc2b (y' ++ [bm]) := by
        rw [enc2b_append, hy', hQ4]
      have hndh : enc dh' + (karyCornerRowCarry bm x dv).val * H = enc (dh' ++ [karyCornerRowCarry bm x dv]) := by
        rw [enc_append, hdh', hH, Nat.mul_comm]; simp [enc]
      have hwb_ne : lookCanonK k w w4 bk wb W L P T (enc2b x) (enc2b (y' ++ [bm]))
          (enc (karyCornerRowArm bm x dv)) (enc (dh' ++ [karyCornerRowCarry bm x dv])) ≠ 0 := by
        rw [hrow, hny, hndh] at hev
        intro hz; simp [hz] at hev
      have hih := ih (by omega) (by rw [hrest]; exact h1)
      have hbm_mem : memKary k w w4 bk wb W L P T x (y' ++ [bm])
          (karyCornerRowArm bm x dv) (dh' ++ [karyCornerRowCarry bm x dv]) :=
        ⟨hx, by simp [hy']; omega, by rw [karyCornerRowArm_length bm (by omega), hx],
          by simp [hdh']; omega, hwb_ne⟩
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i.val < m
        · exact hih.1 ⟨i.val, hi⟩
        · have heqi : i.val = m := by have := i.isLt; omega
          simpa [bm, heqi] using hbm_mem
      · rw [hrow, hny, hndh]
        simp only [show (lookCanonK k w w4 bk wb W L P T (enc2b x) (enc2b (y' ++ [bm]))
            (enc (karyCornerRowArm bm x dv)) (enc (dh' ++ [karyCornerRowCarry bm x dv])) == 0) = false by
          simp [hwb_ne], Bool.false_eq_true, ↓reduceIte]
        rw [List.finRange_succ_last, List.map_append, List.sum_append]
        simp only [List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        have hsum_prev : rest.2 = ((List.finRange m).map fun i : Fin m =>
            let b : Fin k := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩
            uKary k w w4 bk wb W L P T x (y' ++ [b])
              (karyCornerRowArm b x dv) (dh' ++ [karyCornerRowCarry b x dv])).sum := by
          rw [← hrest]; exact hih.2
        rw [hsum_prev]; rfl

/-- **Main kernel bridge for `k`-ary corner certificates (`1 ≤ k ≤ 4`).** -/
theorem karyCornerCert_of_checkF
    {k w w4 bk kk S R K wb W L P P2 H Q4 : Nat} {T : Trie}
    (hk0 : 0 < k) (hk4 : k ≤ 4) (hw : 0 < w)
    (hw4 : w4 = 4 * w) (hbk : bk + kk = 2 * w) (hW : W = 2 ^ wb)
    (hL : L = 2 ^ bk) (hP : P = 2 ^ w) (hP2 : P2 = P * P)
    (hH : H = 2 ^ (w - 1)) (hQ4 : Q4 = 4 ^ (w - 1))
    (h : ChunkA bk kk wb (stepKaryCorner k w w4 bk S R K wb W L P P2 H Q4 T) w4 T 0 1) :
    KaryCornerCert k S R K (memKary k w w4 bk wb W L P T) (uKary k w w4 bk wb W L P T) := by
  have hcheck : ∀ (cx cy : List (Fin k)) (cdv cdh : List (Fin 2)),
      cx.length = w → cy.length = w → cdv.length = w → cdh.length = w →
      let keyA := enc cdv + P * (enc cdh + P * enc2b cx)
      let a := lookT w4 bk wb W L T keyA (enc2b cy)
      a ≠ 0 →
      stepKaryCorner k w w4 bk S R K wb W L P P2 H Q4 T
        keyA (enc2b cy % L) ((enc2b cy / L) % 2) (enc2b cy / L) a = 0 := by
    intro cx cy cdv cdh hcx hcy hcdv hcdh
    have hdv_lt : enc cdv < P := by rw [hP, ← hcdv]; exact enc_lt cdv
    have hdh_lt : enc cdh < P := by rw [hP, ← hcdh]; exact enc_lt cdh
    have hcx_lt : enc2b cx < P * P := by
      have : enc2b cx < 4 ^ w := hcx ▸ enc2b_lt hk4 cx
      have hp4 : P * P = 4 ^ w := by
        rw [hP, ← Nat.pow_add, show w + w = 2 * w by omega, Nat.pow_mul]
      omega
    have hcy_lt : enc2b cy < 4 ^ w := hcy ▸ enc2b_lt hk4 cy
    have hkey_lt : enc cdv + P * (enc cdh + P * enc2b cx) < 2 ^ w4 := by
      have hp4 : P * (P * (P * P)) = 2 ^ w4 := by
        rw [hP, hw4, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have h1 : enc cdh + P * enc2b cx < P * (P * P) := by
        have := Nat.mul_le_mul_left P (show enc2b cx + 1 ≤ P * P by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      have h2 := Nat.mul_le_mul_left P (show enc cdh + P * enc2b cx + 1 ≤ P * (P * P) by omega)
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    have hLpos : 0 < L := by rw [hL]; exact Nat.pow_pos (by omega)
    have hlo_lt : enc2b cy % L < 2 ^ bk := by rw [← hL]; exact Nat.mod_lt _ hLpos
    have hhi_lt : enc2b cy / L < 2 ^ kk := by
      rw [hL, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← Nat.pow_add,
        show kk + bk = 2 * w by omega, Nat.pow_mul]
      simpa using hcy_lt
    dsimp only []
    intro _
    have hstep := h (enc cdv + P * (enc cdh + P * enc2b cx)) hkey_lt
      (enc2b cy % L) hlo_lt (enc2b cy / L) hhi_lt
    have hlook_eq : lookT w4 bk wb W L T (enc cdv + P * (enc cdh + P * enc2b cx)) (enc2b cy) =
        slotN wb (getLeaf bk (Trie.sub w4 T (enc cdv + P * (enc cdh + P * enc2b cx))) (enc2b cy % L)) (enc2b cy / L) := by
      unfold lookT look3 slotN; rw [hW]; rfl
    have hzero : 0 + 1 * (enc cdv + P * (enc cdh + P * enc2b cx)) =
        enc cdv + P * (enc cdh + P * enc2b cx) := by omega
    have hzero2 : 0 + 1 * (enc2b cy % L) = enc2b cy % L := by omega
    rw [hzero, hzero2] at hstep
    rwa [hlook_eq]
  have hcanon_step : ∀ (cx cy : List (Fin k)) (cdv cdh : List (Fin 2)),
      cx.length = w → cy.length = w → cdv.length = w → cdh.length = w →
      canonK k w (enc2b cx) (enc2b cy) (enc cdv) (enc cdh) = (enc cdv, enc cdh, enc2b cx, enc2b cy) →
      memKary k w w4 bk wb W L P T cx cy cdv cdh →
      uKary k w w4 bk wb W L P T cx cy cdv cdh ≤ K ∧
      KaryCornerStep k S R (memKary k w w4 bk wb W L P T) (uKary k w w4 bk wb W L P T) cx cy cdv cdh := by
    intro cx cy cdv cdh hcx hcy hcdv hcdh hfix hmem
    have ha_ne : lookT w4 bk wb W L T (enc cdv + P * (enc cdh + P * enc2b cx)) (enc2b cy) ≠ 0 := by
      have := hmem.2.2.2.2; unfold lookCanonK at this; rw [hfix] at this; exact this
    have hst := hcheck cx cy cdv cdh hcx hcy hcdv hcdh ha_ne
    have hdv_lt : enc cdv < P := by rw [hP, ← hcdv]; exact enc_lt cdv
    have hdh_lt : enc cdh < P := by rw [hP, ← hcdh]; exact enc_lt cdh
    have hLpos : 0 < L := by rw [hL]; exact Nat.pow_pos (by omega)
    have hPpos : 0 < P := by rw [hP]; exact Nat.pow_pos (by omega)
    have hmod_y : enc2b cy % L + L * (enc2b cy / L) = enc2b cy := by
      have := Nat.div_add_mod (enc2b cy) L; omega
    have hkey_dv : (enc cdv + P * (enc cdh + P * enc2b cx)) % P = enc cdv := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdv_lt]
    have hkey_dh : ((enc cdv + P * (enc cdh + P * enc2b cx)) / P) % P = enc cdh := by
      rw [Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hdv_lt, Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdh_lt]
    have hkey_x : (enc cdv + P * (enc cdh + P * enc2b cx)) / P2 = enc2b cx := by
      rw [hP2, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hdv_lt,
        Nat.zero_add, Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hdh_lt, Nat.zero_add]
    have hu_eq : uKary k w w4 bk wb W L P T cx cy cdv cdh =
        lookT w4 bk wb W L T (enc cdv + P * (enc cdh + P * enc2b cx)) (enc2b cy) >>> 2 := by
      unfold uKary lookCanonK; rw [hfix]
    unfold stepKaryCorner at hst
    simp only [show (lookT w4 bk wb W L T (enc cdv + P * (enc cdh + P * enc2b cx)) (enc2b cy) == 0) = false by
      simp [ha_ne], Bool.false_eq_true, ↓reduceIte] at hst
    generalize ha_def : lookT w4 bk wb W L T (enc cdv + P * (enc cdh + P * enc2b cx)) (enc2b cy) = a at hst hu_eq
    by_cases hK : K < a >>> 2
    · simp [hK] at hst
    · simp only [hK, ↓reduceIte, hmod_y, hkey_dv, hkey_dh, hkey_x] at hst
      refine ⟨by rw [hu_eq]; omega, ?_⟩
      by_cases hmv1 : (a &&& 3) == 1
      · simp only [hmv1, ↓reduceIte] at hst
        cases cx with
        | nil => simp at hcx; omega
        | cons x0 x' =>
          cases cdv with
          | nil => simp at hcdv; omega
          | cons dv0 dv' =>
            have hx' : x'.length = w - 1 := by simp at hcx; omega
            have hdv' : dv'.length = w - 1 := by simp at hcdv; omega
            have hdv0 : (enc (dv0 :: dv') &&& 1) = dv0.val := by
              rw [land_one_eq]; simp only [enc]; have := dv0.isLt; omega
            have hdv_r : (enc (dv0 :: dv') >>> 1) = enc dv' := by
              rw [shr_one_eq]; simp only [enc]; have := dv0.isLt; omega
            have hx_r : (enc2b (x0 :: x') >>> 2) = enc2b x' := by
              rw [shr_two_eq, enc2b_cons_div hk4]
            rw [hdv0, hdv_r, hx_r] at hst
            have hcond : (evalKaryDown k w w4 bk wb W L P H Q4 T (enc2b x') (enc2b cy) (enc dv') (enc cdh) k).1 = true ∧
                k * (a >>> 2 + R) ≤ k * S * dv0.val +
                  (evalKaryDown k w w4 bk wb W L P H Q4 T (enc2b x') (enc2b cy) (enc dv') (enc cdh) k).2 := by
              split at hst
              · rename_i hc; simpa [Bool.and_eq_true, decide_eq_true_eq] using hc
              · simp at hst
            obtain ⟨hmem_b, hsum_b⟩ := evalKaryDown_sound T hk4 hH hQ4 hx' hcy hdv' hcdh hw k (Nat.le_refl k) hcond.1
            refine Or.inl ⟨x0, x', dv0, dv', rfl, rfl, hmem_b, ?_⟩
            rw [hu_eq]
            have hsum_eq : sumFin k (fun b => uKary k w w4 bk wb W L P T (x' ++ [b]) cy
                (dv' ++ [karyCornerRowCarry b cy cdh]) (karyCornerRowArm b cy cdh)) =
                (evalKaryDown k w w4 bk wb W L P H Q4 T (enc2b x') (enc2b cy) (enc dv') (enc cdh) k).2 :=
              hsum_b.symm
            rw [hsum_eq]; exact hcond.2
      · simp only [hmv1, Bool.false_eq_true, ↓reduceIte] at hst
        by_cases hmv2 : (a &&& 3) == 2
        · simp only [hmv2, ↓reduceIte] at hst
          cases cy with
          | nil => simp at hcy; omega
          | cons y0 y' =>
            cases cdh with
            | nil => simp at hcdh; omega
            | cons dh0 dh' =>
              have hy' : y'.length = w - 1 := by simp at hcy; omega
              have hdh' : dh'.length = w - 1 := by simp at hcdh; omega
              have hdh0 : (enc (dh0 :: dh') &&& 1) = dh0.val := by
                rw [land_one_eq]; simp only [enc]; have := dh0.isLt; omega
              have hdh_r : (enc (dh0 :: dh') >>> 1) = enc dh' := by
                rw [shr_one_eq]; simp only [enc]; have := dh0.isLt; omega
              have hy_r : (enc2b (y0 :: y') >>> 2) = enc2b y' := by
                rw [shr_two_eq, enc2b_cons_div hk4]
              rw [hdh0, hdh_r, hy_r] at hst
              have hcond : (evalKaryRight k w w4 bk wb W L P H Q4 T (enc2b cx) (enc2b y') (enc cdv) (enc dh') k).1 = true ∧
                  k * (a >>> 2 + R) ≤ k * S * dh0.val +
                    (evalKaryRight k w w4 bk wb W L P H Q4 T (enc2b cx) (enc2b y') (enc cdv) (enc dh') k).2 := by
                split at hst
                · rename_i hc; simpa [Bool.and_eq_true, decide_eq_true_eq] using hc
                · simp at hst
              obtain ⟨hmem_b, hsum_b⟩ := evalKaryRight_sound T hk4 hH hQ4 hcx hy' hcdv hdh' hw k (Nat.le_refl k) hcond.1
              refine Or.inr ⟨y0, y', dh0, dh', rfl, rfl, hmem_b, ?_⟩
              rw [hu_eq]
              have hsum_eq : sumFin k (fun b => uKary k w w4 bk wb W L P T cx (y' ++ [b])
                  (karyCornerRowArm b cx cdv) (dh' ++ [karyCornerRowCarry b cx cdv])) =
                  (evalKaryRight k w w4 bk wb W L P H Q4 T (enc2b cx) (enc2b y') (enc cdv) (enc dh') k).2 :=
                hsum_b.symm
              rw [hsum_eq]; exact hcond.2
        · simp [hmv2] at hst
  -- Lift from canonical representatives to all `(x, y, dv, dh)` via `S_k × Z_2` + `Lead1s` invariance
  have hmem_perm : ∀ (π πinv : Fin k → Fin k), (∀ a, πinv (π a) = a) →
      ∀ x y dv dh, memKary k w w4 bk wb W L P T (x.map π) (y.map π) dv dh ↔
        memKary k w w4 bk wb W L P T x y dv dh := by
    intro π πinv hl x y dv dh
    have hinj : ∀ a b, π a = π b → a = b := fun a b hab => by
      have := congrArg πinv hab; rwa [hl, hl] at this
    constructor
    · rintro ⟨hx, hy, hdv, hdh, hne⟩
      simp only [List.length_map] at hx hy
      refine ⟨hx, hy, hdv, hdh, ?_⟩
      unfold lookCanonK at hne ⊢
      rwa [canonK_perm hk4 hinj w hx hy hdv hdh] at hne
    · rintro ⟨hx, hy, hdv, hdh, hne⟩
      refine ⟨by simp [hx], by simp [hy], hdv, hdh, ?_⟩
      unfold lookCanonK at hne ⊢
      rwa [canonK_perm hk4 hinj w hx hy hdv hdh]
  have hu_perm : ∀ (π πinv : Fin k → Fin k), (∀ a, πinv (π a) = a) →
      ∀ x y dv dh, x.length = w → y.length = w → dv.length = w → dh.length = w →
        uKary k w w4 bk wb W L P T (x.map π) (y.map π) dv dh =
          uKary k w w4 bk wb W L P T x y dv dh := by
    intro π πinv hl x y dv dh hx hy hdv hdh
    have hinj : ∀ a b, π a = π b → a = b := fun a b hab => by
      have := congrArg πinv hab; rwa [hl, hl] at this
    unfold uKary lookCanonK
    rw [canonK_perm hk4 hinj w hx hy hdv hdh]
  have hmem_swap : ∀ x y dv dh, memKary k w w4 bk wb W L P T y x dh dv ↔
      memKary k w w4 bk wb W L P T x y dv dh := by
    intro x y dv dh
    constructor <;> rintro ⟨h1, h2, h3, h4, hne⟩ <;>
      exact ⟨h2, h1, h4, h3, by unfold lookCanonK at hne ⊢; rwa [canonK_swap] at hne⟩
  have hu_swap : ∀ x y dv dh, uKary k w w4 bk wb W L P T y x dh dv =
      uKary k w w4 bk wb W L P T x y dv dh := by
    intro x y dv dh; unfold uKary lookCanonK; rw [canonK_swap]
  have hlenZ : ∀ (t : List (Fin k)) (d : List (Fin 2)), (zeroLead1sK ⟨0, hk0⟩ t d).length = t.length := by
    intro t; induction t with
    | nil => intro d; cases d <;> rfl
    | cons _ t ih => intro d; cases d with
      | nil => rfl
      | cons _ d => simp only [zeroLead1sK]; split <;> simp [ih d]
  have hmem_z : ∀ x y dv dh, memKary k w w4 bk wb W L P T (zeroLead1sK ⟨0, hk0⟩ x dv) (zeroLead1sK ⟨0, hk0⟩ y dh) dv dh ↔
      memKary k w w4 bk wb W L P T x y dv dh := by
    intro x y dv dh
    constructor
    · rintro ⟨hx, hy, hdv, hdh, hne⟩
      rw [hlenZ] at hx hy
      refine ⟨hx, hy, hdv, hdh, ?_⟩
      unfold lookCanonK at hne ⊢
      rwa [canonK_zeroLead1s hk4 ⟨0, hk0⟩ w hx hy hdv hdh] at hne
    · rintro ⟨hx, hy, hdv, hdh, hne⟩
      refine ⟨by rw [hlenZ, hx], by rw [hlenZ, hy], hdv, hdh, ?_⟩
      unfold lookCanonK at hne ⊢
      rwa [canonK_zeroLead1s hk4 ⟨0, hk0⟩ w hx hy hdv hdh]
  have hu_z : ∀ x y dv dh, x.length = w → y.length = w → dv.length = w → dh.length = w →
      uKary k w w4 bk wb W L P T (zeroLead1sK ⟨0, hk0⟩ x dv) (zeroLead1sK ⟨0, hk0⟩ y dh) dv dh =
        uKary k w w4 bk wb W L P T x y dv dh := by
    intro x y dv dh hx hy hdv hdh
    unfold uKary lookCanonK
    rw [canonK_zeroLead1s hk4 ⟨0, hk0⟩ w hx hy hdv hdh]
  -- Define length-guarded `u` only on `w`-length lists? Wait: `karyCornerStep_perm` / `of_zeroLead1s`
  -- needs `hu` for all lengths, so let's handle lengths cleanly by only applying on valid `w`-length states!
  -- Wait: for `memKary`, every reachable state has length `w`! So we prove `bound` and `step` directly!
  have hcanon_of : ∀ (x y : List (Fin k)) (dv dh : List (Fin 2)),
      memKary k w w4 bk wb W L P T x y dv dh →
      uKary k w w4 bk wb W L P T x y dv dh ≤ K ∧
      KaryCornerStep k S R (memKary k w w4 bk wb W L P T) (uKary k w w4 bk wb W L P T) x y dv dh := by
    intro x y dv dh hm
    rcases hm with ⟨hx, hy, hdv, hdh, hne⟩
    obtain ⟨cx, cy, cdv, cdh, hcx, hcy, hcdv, hcdh, hcan, π, πinv, hl, hr, horb⟩ :=
      canonK_exists_orbit hk4 hk0 w hx hy hdv hdh
    have hinj : ∀ a b, π a = π b → a = b := fun a b hab => by
      have := congrArg πinv hab; rwa [hl, hl] at this
    have hfix : canonK k w (enc2b cx) (enc2b cy) (enc cdv) (enc cdh) = (enc cdv, enc cdh, enc2b cx, enc2b cy) := by
      rcases horb with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · rw [canonK_zeroLead1s hk4 ⟨0, hk0⟩ w (by simp [hx]) (by simp [hy]) hdv hdh,
            canonK_perm hk4 hinj w hx hy hdv hdh, hcan]
      · rw [canonK_zeroLead1s hk4 ⟨0, hk0⟩ w (by simp [hy]) (by simp [hx]) hdh hdv,
            canonK_perm hk4 hinj w hy hx hdh hdv, canonK_swap, hcan]
    have hcmem : memKary k w w4 bk wb W L P T cx cy cdv cdh := by
      refine ⟨hcx, hcy, hcdv, hcdh, ?_⟩
      unfold lookCanonK at hne ⊢
      rw [hfix, ← hcan]; exact hne
    have hcu : uKary k w w4 bk wb W L P T cx cy cdv cdh = uKary k w w4 bk wb W L P T x y dv dh := by
      unfold uKary lookCanonK; rw [hfix, ← hcan]
    obtain ⟨hbd, hst_c⟩ := hcanon_step cx cy cdv cdh hcx hcy hcdv hcdh hfix hcmem
    refine ⟨hcu ▸ hbd, ?_⟩
    -- Notice: `uKary` agrees with `u'` defined to be `uKary` on length-`w` inputs (and `0` elsewhere),
    -- so `karyCornerStep_of_zeroLead1s` + `karyCornerStep_perm` + `karyCornerStep_swap` apply directly!
    let u' : List (Fin k) → List (Fin k) → List (Fin 2) → List (Fin 2) → Nat := fun a b da db =>
      if a.length = w ∧ b.length = w ∧ da.length = w ∧ db.length = w then
        uKary k w w4 bk wb W L P T a b da db
      else 0
    have hu'_eq : ∀ a b da db, a.length = w → b.length = w → da.length = w → db.length = w →
        u' a b da db = uKary k w w4 bk wb W L P T a b da db := fun a b da db ha hb hda hdb => by
      simp [u', ha, hb, hda, hdb]
    have hstep_to_u' : ∀ a b da db, a.length = w → b.length = w → da.length = w → db.length = w →
        (KaryCornerStep k S R (memKary k w w4 bk wb W L P T) (uKary k w w4 bk wb W L P T) a b da db ↔
         KaryCornerStep k S R (memKary k w w4 bk wb W L P T) u' a b da db) := by
      intro a b da db ha hb hda hdb
      have hdown_eq : ∀ (x' : List (Fin k)) (dv' : List (Fin 2)) (x0 : Fin k) (dv0 : Fin 2),
          a = x0 :: x' → da = dv0 :: dv' →
          (fun c => u' (x' ++ [c]) b (dv' ++ [karyCornerRowCarry c b db]) (karyCornerRowArm c b db)) =
          (fun c => uKary k w w4 bk wb W L P T (x' ++ [c]) b (dv' ++ [karyCornerRowCarry c b db]) (karyCornerRowArm c b db)) := by
        intro x' dv' x0 dv0 hax hdav; funext c
        exact hu'_eq _ _ _ _ (by simp [hax] at ha ⊢; omega) hb (by simp [hdav] at hda ⊢; omega)
          (by rw [karyCornerRowArm_length c (by omega), hb])
      have hright_eq : ∀ (y' : List (Fin k)) (dh' : List (Fin 2)) (y0 : Fin k) (dh0 : Fin 2),
          b = y0 :: y' → db = dh0 :: dh' →
          (fun c => u' a (y' ++ [c]) (karyCornerRowArm c a da) (dh' ++ [karyCornerRowCarry c a da])) =
          (fun c => uKary k w w4 bk wb W L P T a (y' ++ [c]) (karyCornerRowArm c a da) (dh' ++ [karyCornerRowCarry c a da])) := by
        intro y' dh' y0 dh0 hby hdbv; funext c
        exact hu'_eq _ _ _ _ ha (by simp [hby] at hb ⊢; omega)
          (by rw [karyCornerRowArm_length c (by omega), ha]) (by simp [hdbv] at hdb ⊢; omega)
      constructor <;> rintro (⟨x0, x', dv0, dv', rfl, rfl, h1, h2⟩ | ⟨y0, y', dh0, dh', rfl, rfl, h1, h2⟩)
      · refine Or.inl ⟨x0, x', dv0, dv', rfl, rfl, h1, ?_⟩
        rw [hu'_eq _ _ _ _ ha hb hda hdb, hdown_eq x' dv' x0 dv0 rfl rfl]; exact h2
      · refine Or.inr ⟨y0, y', dh0, dh', rfl, rfl, h1, ?_⟩
        rw [hu'_eq _ _ _ _ ha hb hda hdb, hright_eq y' dh' y0 dh0 rfl rfl]; exact h2
      · refine Or.inl ⟨x0, x', dv0, dv', rfl, rfl, h1, ?_⟩
        rw [hu'_eq _ _ _ _ ha hb hda hdb, hdown_eq x' dv' x0 dv0 rfl rfl] at h2; exact h2
      · refine Or.inr ⟨y0, y', dh0, dh', rfl, rfl, h1, ?_⟩
        rw [hu'_eq _ _ _ _ ha hb hda hdb, hright_eq y' dh' y0 dh0 rfl rfl] at h2; exact h2
    have hu'_z : ∀ a b da db, u' (zeroLead1sK ⟨0, hk0⟩ a da) (zeroLead1sK ⟨0, hk0⟩ b db) da db = u' a b da db := by
      intro a b da db; dsimp only [u']; rw [hlenZ, hlenZ]
      split
      · rename_i hc; exact hu_z a b da db hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
      · rfl
    have hu'_perm : ∀ (ρ ρinv : Fin k → Fin k), (∀ c, ρinv (ρ c) = c) →
        ∀ a b da db, u' (a.map ρ) (b.map ρ) da db = u' a b da db := by
      intro ρ ρinv hrl a b da db; dsimp only [u']; simp only [List.length_map]
      split
      · rename_i hc; exact hu_perm ρ ρinv hrl a b da db hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
      · rfl
    have hu'_swap : ∀ a b da db, u' b a db da = u' a b da db := by
      intro a b da db; dsimp only [u']
      by_cases hc : a.length = w ∧ b.length = w ∧ da.length = w ∧ db.length = w
      · simp [hc, hu_swap]
      · have hc' : ¬ (b.length = w ∧ a.length = w ∧ db.length = w ∧ da.length = w) := fun h =>
          hc ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
        simp [hc, hc']
    have hst_c' := (hstep_to_u' cx cy cdv cdh hcx hcy hcdv hcdh).mp hst_c
    have hst_xy' : KaryCornerStep k S R (memKary k w w4 bk wb W L P T) u' x y dv dh := by
      rcases horb with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have h1 := karyCornerStep_of_zeroLead1s ⟨0, hk0⟩ hmem_z hu'_z hst_c'
        have h2 := karyCornerStep_perm πinv π hr hl (hmem_perm πinv π hr) (hu'_perm πinv π hr) h1
        simpa [List.map_map, Function.comp_def, hl] using h2
      · have h1 := karyCornerStep_of_zeroLead1s ⟨0, hk0⟩ hmem_z hu'_z hst_c'
        have h2 := karyCornerStep_perm πinv π hr hl (hmem_perm πinv π hr) (hu'_perm πinv π hr) h1
        have h3 : KaryCornerStep k S R (memKary k w w4 bk wb W L P T) u' y x cdv cdh := by
          simpa [List.map_map, Function.comp_def, hl] using h2
        exact karyCornerStep_swap hmem_swap hu'_swap h3
    exact (hstep_to_u' x y dv dh hx hy hdv hdh).mpr hst_xy'
  exact ⟨fun x y dv dh hm => (hcanon_of x y dv dh hm).1, fun x y dv dh hm => (hcanon_of x y dv dh hm).2⟩

/-! ### Start-state completeness check for `k`-ary windows (`k^(2*w)` pairs) -/

/-- Bounded conjunction `∀ d < m, f d = true` with structural recursion for fast kernel reduction. -/
def allLt (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | d + 1 => f d && allLt f d

private theorem allLt_sound {f : Nat → Bool} : ∀ m, allLt f m = true → ∀ d < m, f d = true
  | 0, _, _, hd => by omega
  | m + 1, h, d, hd => by
    simp only [allLt, Bool.and_eq_true] at h
    by_cases hdm : d = m
    · subst hdm; exact h.1
    · exact allLt_sound m h.2 d (by omega)

/-- Check that every base-4 `x` of `nx` digits `< k` (with prefix `ax`, multiplier `mx`) and
every base-4 `y` of `ny` digits `< k` (with prefix `ay`, multiplier `my`) has `lookCanonK ≠ 0`. -/
noncomputable def allKaryStartsY (k w w4 bk wb W L P : Nat) (T : Trie) (x : Nat) : Nat → Nat → Nat → Bool
  | 0, ay, _ => lookCanonK k w w4 bk wb W L P T x ay 0 0 != 0
  | n + 1, ay, my => allLt (fun d => allKaryStartsY k w w4 bk wb W L P T x n (ay + d * my) (4 * my)) k

noncomputable def allKaryStarts (k w w4 bk wb W L P : Nat) (T : Trie) : Nat → Nat → Nat → Bool
  | 0, ax, _ => allKaryStartsY k w w4 bk wb W L P T ax w 0 1
  | n + 1, ax, mx => allLt (fun d => allKaryStarts k w w4 bk wb W L P T n (ax + d * mx) (4 * mx)) k

private theorem allKaryStartsY_sound {k w w4 bk wb W L P : Nat} {T : Trie} {x : Nat} :
    ∀ n ay my, allKaryStartsY k w w4 bk wb W L P T x n ay my = true →
      ∀ y : List (Fin k), y.length = n →
        lookCanonK k w w4 bk wb W L P T x (ay + enc2b y * my) 0 0 ≠ 0
  | 0, ay, _, h, [], _ => by
    simp only [allKaryStartsY, enc2b, Nat.zero_mul, Nat.add_zero] at h ⊢
    intro hz; simp [hz] at h
  | n + 1, ay, my, h, a :: y, hlen => by
    simp only [allKaryStartsY] at h
    have hsub := allLt_sound k h a.val a.isLt
    have hrec := allKaryStartsY_sound n (ay + a.val * my) (4 * my) hsub y (by simp at hlen; omega)
    have heq : ay + a.val * my + enc2b y * (4 * my) = ay + enc2b (a :: y) * my := by
      simp only [enc2b]; grind
    rwa [heq] at hrec

private theorem allKaryStarts_sound {k w w4 bk wb W L P : Nat} {T : Trie} :
    ∀ n ax mx, allKaryStarts k w w4 bk wb W L P T n ax mx = true →
      ∀ x y : List (Fin k), x.length = n → y.length = w →
        lookCanonK k w w4 bk wb W L P T (ax + enc2b x * mx) (enc2b y) 0 0 ≠ 0
  | 0, ax, _, h, [], y, _, hy => by
    simp only [allKaryStarts] at h
    have := allKaryStartsY_sound w 0 1 h y hy
    simpa [enc2b] using this
  | n + 1, ax, mx, h, a :: x, y, hlen, hy => by
    simp only [allKaryStarts] at h
    have hsub := allLt_sound k h a.val a.isLt
    have hrec := allKaryStarts_sound n (ax + a.val * mx) (4 * mx) hsub x y (by simp at hlen; omega) hy
    have heq : ax + a.val * mx + enc2b x * (4 * mx) = ax + enc2b (a :: x) * mx := by
      simp only [enc2b]; grind
    rwa [heq] at hrec

/-- Start-state completeness for `k`-ary corner certificates. -/
theorem start_of_karyCheckF {k w w4 bk wb W L P : Nat} {T : Trie}
    (h : allKaryStarts k w w4 bk wb W L P T w 0 1 = true) :
    ∀ x y : List (Fin k), x.length = w → y.length = w →
      memKary k w w4 bk wb W L P T x y (List.replicate w 0) (List.replicate w 0) := by
  intro x y hx hy
  have hrep : ∀ n, enc (List.replicate n (0 : Fin 2)) = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  refine ⟨hx, hy, by simp, by simp, ?_⟩
  have hne := allKaryStarts_sound w 0 1 h x y hx hy
  simpa [hrep w] using hne

end Stats.Sequences
