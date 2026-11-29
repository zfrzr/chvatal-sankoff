import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_0100000001 : CA 8 T_0100000001 514 1024 := cA_all (by decide +kernel)
theorem c_010000001 : CA 9 T_010000001 258 512 := cA_all (by decide +kernel)
theorem c_01000001 : CA 10 T_01000001 130 256 := cA_all (by decide +kernel)
theorem c_01000010 : CA 10 T_01000010 66 256 := cA_all (by decide +kernel)

end Stats.Sequences.C12
