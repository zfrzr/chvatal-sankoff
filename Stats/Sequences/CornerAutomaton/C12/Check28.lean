import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_10101001 : CA 10 T_10101001 149 256 := cA_all (by decide +kernel)
theorem c_1010101 : CA 11 T_1010101 85 128 := cA_all (by decide +kernel)
theorem c_101011 : CA 12 T_101011 53 64 := cA_all (by decide +kernel)
theorem c_10110000 : CA 10 T_10110000 13 256 := cA_all (by decide +kernel)

end Stats.Sequences.C12
