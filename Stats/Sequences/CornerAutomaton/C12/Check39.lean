import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_11110000 : CA 10 T_11110000 15 256 := cA_all (by decide +kernel)
theorem c_11110001 : CA 10 T_11110001 143 256 := cA_all (by decide +kernel)
theorem c_1111001 : CA 11 T_1111001 79 128 := cA_all (by decide +kernel)
theorem c_111101 : CA 12 T_111101 47 64 := cA_all (by decide +kernel)

end Stats.Sequences.C12
