import Stats.Sequences.CornerAutomaton.C12.Data0
import Stats.Sequences.CornerAutomaton.C12.Data1
import Stats.Sequences.CornerAutomaton.C12.Data2

namespace Stats.Sequences.C12
open Trie (node leaf)

def T_000000000000 : Trie := node T_0000000000000 T_0000000000001
def T_00000000000 : Trie := node T_000000000000 T_000000000001
def T_0000000000 : Trie := node T_00000000000 T_00000000001
def T_000000000 : Trie := node T_0000000000 T_0000000001
def T_00000000 : Trie := node T_000000000 T_000000001
def T_0000000 : Trie := node T_00000000 T_00000001
def T_000000 : Trie := node T_0000000 T_0000001
def T_00000 : Trie := node T_000000 T_000001
def T_000010 : Trie := node T_0000100 T_0000101
def T_00001 : Trie := node T_000010 T_000011
def T_0000 : Trie := node T_00000 T_00001
def T_0001000 : Trie := node T_00010000 T_00010001
def T_000100 : Trie := node T_0001000 T_0001001
def T_00010 : Trie := node T_000100 T_000101
def T_000110 : Trie := node T_0001100 T_0001101
def T_00011 : Trie := node T_000110 T_000111
def T_0001 : Trie := node T_00010 T_00011
def T_000 : Trie := node T_0000 T_0001
def T_00100000 : Trie := node T_001000000 T_001000001
def T_0010000 : Trie := node T_00100000 T_00100001
def T_001000 : Trie := node T_0010000 T_0010001
def T_00100 : Trie := node T_001000 T_001001
def T_0010100 : Trie := node T_00101000 T_00101001
def T_001010 : Trie := node T_0010100 T_0010101
def T_00101 : Trie := node T_001010 T_001011
def T_0010 : Trie := node T_00100 T_00101
def T_0011000 : Trie := node T_00110000 T_00110001
def T_001100 : Trie := node T_0011000 T_0011001
def T_00110 : Trie := node T_001100 T_001101
def T_001110 : Trie := node T_0011100 T_0011101
def T_00111 : Trie := node T_001110 T_001111
def T_0011 : Trie := node T_00110 T_00111
def T_001 : Trie := node T_0010 T_0011
def T_00 : Trie := node T_000 T_001
def T_010000000 : Trie := node T_0100000000 T_0100000001
def T_01000000 : Trie := node T_010000000 T_010000001
def T_0100000 : Trie := node T_01000000 T_01000001
def T_0100001 : Trie := node T_01000010 T_01000011
def T_010000 : Trie := node T_0100000 T_0100001
def T_010001 : Trie := node T_0100010 T_0100011
def T_01000 : Trie := node T_010000 T_010001
def T_0100100 : Trie := node T_01001000 T_01001001
def T_010010 : Trie := node T_0100100 T_0100101
def T_01001 : Trie := node T_010010 T_010011
def T_0100 : Trie := node T_01000 T_01001
def T_01010000 : Trie := node T_010100000 T_010100001
def T_0101000 : Trie := node T_01010000 T_01010001
def T_0101001 : Trie := node T_01010010 T_01010011
def T_010100 : Trie := node T_0101000 T_0101001
def T_01010 : Trie := node T_010100 T_010101
def T_010110 : Trie := node T_0101100 T_0101101
def T_01011 : Trie := node T_010110 T_010111
def T_0101 : Trie := node T_01010 T_01011
def T_010 : Trie := node T_0100 T_0101
def T_01100000 : Trie := node T_011000000 T_011000001
def T_0110000 : Trie := node T_01100000 T_01100001
def T_0110001 : Trie := node T_01100010 T_01100011
def T_011000 : Trie := node T_0110000 T_0110001
def T_01100 : Trie := node T_011000 T_011001
def T_0110100 : Trie := node T_01101000 T_01101001
def T_011010 : Trie := node T_0110100 T_0110101
def T_01101 : Trie := node T_011010 T_011011
def T_0110 : Trie := node T_01100 T_01101
def T_0111000 : Trie := node T_01110000 T_01110001
def T_0111001 : Trie := node T_01110010 T_01110011
def T_011100 : Trie := node T_0111000 T_0111001
def T_01110 : Trie := node T_011100 T_011101
def T_0111 : Trie := node T_01110 T_01111
def T_011 : Trie := node T_0110 T_0111
def T_01 : Trie := node T_010 T_011
def T_0 : Trie := node T_00 T_01
def T_1000000000 : Trie := node T_10000000000 T_10000000001
def T_100000000 : Trie := node T_1000000000 T_1000000001
def T_10000000 : Trie := node T_100000000 T_100000001
def T_10000001 : Trie := node T_100000010 T_100000011
def T_1000000 : Trie := node T_10000000 T_10000001
def T_1000001000 : Trie := node T_10000010000 T_10000010001
def T_100000100 : Trie := node T_1000001000 T_1000001001
def T_10000010 : Trie := node T_100000100 T_100000101
def T_1000001 : Trie := node T_10000010 T_10000011
def T_100000 : Trie := node T_1000000 T_1000001
def T_1000010 : Trie := node T_10000100 T_10000101
def T_100001 : Trie := node T_1000010 T_1000011
def T_10000 : Trie := node T_100000 T_100001
def T_10001000 : Trie := node T_100010000 T_100010001
def T_1000100 : Trie := node T_10001000 T_10001001
def T_100010 : Trie := node T_1000100 T_1000101
def T_10001 : Trie := node T_100010 T_100011
def T_1000 : Trie := node T_10000 T_10001
def T_100100000 : Trie := node T_1001000000 T_1001000001
def T_10010000 : Trie := node T_100100000 T_100100001
def T_1001000 : Trie := node T_10010000 T_10010001
def T_1001001 : Trie := node T_10010010 T_10010011
def T_100100 : Trie := node T_1001000 T_1001001
def T_10010 : Trie := node T_100100 T_100101
def T_1001100 : Trie := node T_10011000 T_10011001
def T_100110 : Trie := node T_1001100 T_1001101
def T_10011 : Trie := node T_100110 T_100111
def T_1001 : Trie := node T_10010 T_10011
def T_100 : Trie := node T_1000 T_1001
def T_101000000 : Trie := node T_1010000000 T_1010000001
def T_10100000 : Trie := node T_101000000 T_101000001
def T_1010000 : Trie := node T_10100000 T_10100001
def T_10100010 : Trie := node T_101000100 T_101000101
def T_1010001 : Trie := node T_10100010 T_10100011
def T_101000 : Trie := node T_1010000 T_1010001
def T_101001 : Trie := node T_1010010 T_1010011
def T_10100 : Trie := node T_101000 T_101001
def T_1010100 : Trie := node T_10101000 T_10101001
def T_101010 : Trie := node T_1010100 T_1010101
def T_10101 : Trie := node T_101010 T_101011
def T_1010 : Trie := node T_10100 T_10101
def T_1011000 : Trie := node T_10110000 T_10110001
def T_101100 : Trie := node T_1011000 T_1011001
def T_10110 : Trie := node T_101100 T_101101
def T_101110 : Trie := node T_1011100 T_1011101
def T_10111 : Trie := node T_101110 T_101111
def T_1011 : Trie := node T_10110 T_10111
def T_101 : Trie := node T_1010 T_1011
def T_10 : Trie := node T_100 T_101
def T_1100000000 : Trie := node T_11000000000 T_11000000001
def T_110000000 : Trie := node T_1100000000 T_1100000001
def T_11000000 : Trie := node T_110000000 T_110000001
def T_11000001 : Trie := node T_110000010 T_110000011
def T_1100000 : Trie := node T_11000000 T_11000001
def T_110000100 : Trie := node T_1100001000 T_1100001001
def T_11000010 : Trie := node T_110000100 T_110000101
def T_1100001 : Trie := node T_11000010 T_11000011
def T_110000 : Trie := node T_1100000 T_1100001
def T_110001 : Trie := node T_1100010 T_1100011
def T_11000 : Trie := node T_110000 T_110001
def T_1100100 : Trie := node T_11001000 T_11001001
def T_110010 : Trie := node T_1100100 T_1100101
def T_11001 : Trie := node T_110010 T_110011
def T_1100 : Trie := node T_11000 T_11001
def T_11010000 : Trie := node T_110100000 T_110100001
def T_1101000 : Trie := node T_11010000 T_11010001
def T_110100 : Trie := node T_1101000 T_1101001
def T_11010 : Trie := node T_110100 T_110101
def T_11011 : Trie := node T_110110 T_110111
def T_1101 : Trie := node T_11010 T_11011
def T_110 : Trie := node T_1100 T_1101
def T_11100000 : Trie := node T_111000000 T_111000001
def T_11100001 : Trie := node T_111000010 T_111000011
def T_1110000 : Trie := node T_11100000 T_11100001
def T_11100010 : Trie := node T_111000100 T_111000101
def T_1110001 : Trie := node T_11100010 T_11100011
def T_111000 : Trie := node T_1110000 T_1110001
def T_11100 : Trie := node T_111000 T_111001
def T_111010 : Trie := node T_1110100 T_1110101
def T_11101 : Trie := node T_111010 T_111011
def T_1110 : Trie := node T_11100 T_11101
def T_1111000 : Trie := node T_11110000 T_11110001
def T_111100 : Trie := node T_1111000 T_1111001
def T_11110 : Trie := node T_111100 T_111101
def T_1111 : Trie := node T_11110 T_11111
def T_111 : Trie := node T_1110 T_1111
def T_11 : Trie := node T_110 T_111
def T_1 : Trie := node T_10 T_11
def T_ : Trie := node T_0 T_1

local notation "Φ" => stepCorner 18 2 4194304 1653425 17936764 27 134217728 4 64 4096 63 32 T_

theorem F_zero (d a p i : Nat) : Φ d a p i 0 = 0 := rfl

def CA (n : Nat) (tr : Trie) (pre wt : Nat) : Prop := ChunkA 2 4 27 Φ n tr pre wt

def CB (d n : Nat) (tr : Trie) (pre wt : Nat) : Prop := ChunkB 4 27 (Φ d) n tr pre wt

theorem cA_all {n : Nat} {tr : Trie} {pre wt : Nat}
    (h : allA 27 134217728 2 2 Φ n tr pre wt = 0) : CA n tr pre wt :=
  chunkA_of_all rfl rfl F_zero _ _ _ _ h

theorem cB_all {d n : Nat} {tr : Trie} {pre wt : Nat}
    (h : allB 27 134217728 2 (Φ d) n tr pre wt = 0) : CB d n tr pre wt :=
  chunkB_of_all rfl rfl (F_zero d) _ _ _ _ h

theorem cA_node {n : Nat} {z o : Trie} {pre wt : Nat} (h0 : CA n z pre (wt * 2))
    (h1 : CA n o (pre + wt) (wt * 2)) : CA (n + 1) (node z o) pre wt :=
  chunkA_node h0 h1

theorem cB_node {d n : Nat} {z o : Trie} {pre wt : Nat} (h0 : CB d n z pre (wt * 2))
    (h1 : CB d n o (pre + wt) (wt * 2)) : CB d (n + 1) (node z o) pre wt :=
  chunkB_node h0 h1

theorem cA_empty (n pre wt : Nat) : CA n (leaf 0) pre wt := chunkA_empty F_zero n pre wt

theorem cB_empty (d n pre wt : Nat) : CB d n (leaf 0) pre wt := chunkB_empty (F_zero d) n pre wt

theorem cA_leaf {tr : Trie} {pre wt : Nat} (h : CB pre 2 tr 0 1) : CA 0 tr pre wt :=
  chunkA_leaf h

end Stats.Sequences.C12
