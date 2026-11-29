import Stats.Sequences.CornerAutomaton.K4W6.Data0

namespace Stats.Sequences.K4W6
open Trie (node leaf)

def T_0 : Trie := node T_00 T_01
def T_ : Trie := node T_0 T_1

local notation "Φ" => stepKaryCorner 4 3 12 0 1048576 615399 4933954 25 33554432 1 8 64 4 16 T_

theorem F_zero (d a p i : Nat) : Φ d a p i 0 = 0 := rfl

def CA (n : Nat) (tr : Trie) (pre wt : Nat) : Prop := ChunkA 0 6 25 Φ n tr pre wt

def CB (d n : Nat) (tr : Trie) (pre wt : Nat) : Prop := ChunkB 6 25 (Φ d) n tr pre wt

theorem cA_all {n : Nat} {tr : Trie} {pre wt : Nat}
    (h : allA 25 33554432 4 0 Φ n tr pre wt = 0) : CA n tr pre wt :=
  chunkA_of_all rfl rfl F_zero _ _ _ _ h

theorem cB_all {d n : Nat} {tr : Trie} {pre wt : Nat}
    (h : allB 25 33554432 4 (Φ d) n tr pre wt = 0) : CB d n tr pre wt :=
  chunkB_of_all rfl rfl (F_zero d) _ _ _ _ h

theorem cA_node {n : Nat} {z o : Trie} {pre wt : Nat} (h0 : CA n z pre (wt * 2))
    (h1 : CA n o (pre + wt) (wt * 2)) : CA (n + 1) (node z o) pre wt :=
  chunkA_node h0 h1

theorem cB_node {d n : Nat} {z o : Trie} {pre wt : Nat} (h0 : CB d n z pre (wt * 2))
    (h1 : CB d n o (pre + wt) (wt * 2)) : CB d (n + 1) (node z o) pre wt :=
  chunkB_node h0 h1

theorem cA_empty (n pre wt : Nat) : CA n (leaf 0) pre wt := chunkA_empty F_zero n pre wt

theorem cB_empty (d n pre wt : Nat) : CB d n (leaf 0) pre wt := chunkB_empty (F_zero d) n pre wt

theorem cA_leaf {tr : Trie} {pre wt : Nat} (h : CB pre 0 tr 0 1) : CA 0 tr pre wt :=
  chunkA_leaf h

end Stats.Sequences.K4W6
