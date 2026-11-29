import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_0011100 : CA 11 T_0011100 28 128 := cA_all (by decide +kernel)
theorem c_0011101 : CA 11 T_0011101 92 128 := cA_all (by decide +kernel)
theorem c_001111 : CA 12 T_001111 60 64 := cA_all (by decide +kernel)
theorem c_0100000000 : CA 8 T_0100000000 2 1024 := cA_all (by decide +kernel)

end Stats.Sequences.C12
