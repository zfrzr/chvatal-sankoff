import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_01110010 : CA 10 T_01110010 78 256 := cA_all (by decide +kernel)
theorem c_01110011 : CA 10 T_01110011 206 256 := cA_all (by decide +kernel)
theorem c_011101 : CA 12 T_011101 46 64 := cA_all (by decide +kernel)
theorem c_01111 : CA 13 T_01111 30 32 := cA_all (by decide +kernel)

end Stats.Sequences.C12
