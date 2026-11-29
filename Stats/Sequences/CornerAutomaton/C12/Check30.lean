import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_1011101 : CA 11 T_1011101 93 128 := cA_all (by decide +kernel)
theorem c_101111 : CA 12 T_101111 61 64 := cA_all (by decide +kernel)
theorem c_11000000000 : CA 7 T_11000000000 3 2048 := cA_all (by decide +kernel)
theorem c_11000000001 : CA 7 T_11000000001 1027 2048 := cA_all (by decide +kernel)

end Stats.Sequences.C12
