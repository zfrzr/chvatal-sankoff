import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_1100000001 : CA 8 T_1100000001 515 1024 := cA_all (by decide +kernel)
theorem c_110000001 : CA 9 T_110000001 259 512 := cA_all (by decide +kernel)
theorem c_110000010 : CA 9 T_110000010 131 512 := cA_all (by decide +kernel)
theorem c_110000011 : CA 9 T_110000011 387 512 := cA_all (by decide +kernel)

end Stats.Sequences.C12
