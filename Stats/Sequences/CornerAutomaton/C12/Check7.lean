import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_00110000 : CA 10 T_00110000 12 256 := cA_all (by decide +kernel)
theorem c_00110001 : CA 10 T_00110001 140 256 := cA_all (by decide +kernel)
theorem c_0011001 : CA 11 T_0011001 76 128 := cA_all (by decide +kernel)
theorem c_001101 : CA 12 T_001101 44 64 := cA_all (by decide +kernel)

end Stats.Sequences.C12
