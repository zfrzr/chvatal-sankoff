import Stats.Sequences.CornerAutomaton.E12.Table

namespace Stats.Sequences.E12
open Trie (node leaf)

theorem c_111000011 : CA 9 T_111000011 391 512 := cA_all (by decide +kernel)
theorem c_11100010 : CA 10 T_11100010 71 256 := cA_all (by decide +kernel)
theorem c_11100011 : CA 10 T_11100011 199 256 := cA_all (by decide +kernel)
theorem c_111001 : CA 12 T_111001 39 64 := cA_all (by decide +kernel)
theorem c_111010 : CA 12 T_111010 23 64 := cA_all (by decide +kernel)
theorem c_111011 : CA 12 T_111011 55 64 := cA_all (by decide +kernel)
theorem c_1111000 : CA 11 T_1111000 15 128 := cA_all (by decide +kernel)
theorem c_1111001 : CA 11 T_1111001 79 128 := cA_all (by decide +kernel)
theorem c_111101 : CA 12 T_111101 47 64 := cA_all (by decide +kernel)
theorem c_11111 : CA 13 T_11111 31 32 := cA_all (by decide +kernel)

end Stats.Sequences.E12
