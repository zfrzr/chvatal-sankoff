import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_100000010 : CA 9 T_100000010 129 512 := cA_all (by decide +kernel)
theorem c_100000011 : CA 9 T_100000011 385 512 := cA_all (by decide +kernel)
theorem c_10000010000 : CA 7 T_10000010000 65 2048 := cA_all (by decide +kernel)
theorem c_10000010001 : CA 7 T_10000010001 1089 2048 := cA_all (by decide +kernel)

end Stats.Sequences.C12
