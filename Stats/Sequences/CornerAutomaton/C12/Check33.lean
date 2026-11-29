import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_1100010 : CA 11 T_1100010 35 128 := cA_all (by decide +kernel)
theorem c_1100011 : CA 11 T_1100011 99 128 := cA_all (by decide +kernel)
theorem c_11001000 : CA 10 T_11001000 19 256 := cA_all (by decide +kernel)
theorem c_11001001 : CA 10 T_11001001 147 256 := cA_all (by decide +kernel)

end Stats.Sequences.C12
