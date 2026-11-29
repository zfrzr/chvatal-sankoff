import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_01001001 : CA 10 T_01001001 146 256 := cA_all (by decide +kernel)
theorem c_0100101 : CA 11 T_0100101 82 128 := cA_all (by decide +kernel)
theorem c_010011 : CA 12 T_010011 50 64 := cA_all (by decide +kernel)
theorem c_010100000 : CA 9 T_010100000 10 512 := cA_all (by decide +kernel)

end Stats.Sequences.C12
