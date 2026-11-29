import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_110111 : CA 12 T_110111 59 64 := cA_all (by decide +kernel)
theorem c_111000000 : CA 9 T_111000000 7 512 := cA_all (by decide +kernel)
theorem c_111000001 : CA 9 T_111000001 263 512 := cA_all (by decide +kernel)
theorem c_111000010 : CA 9 T_111000010 135 512 := cA_all (by decide +kernel)

end Stats.Sequences.C12
