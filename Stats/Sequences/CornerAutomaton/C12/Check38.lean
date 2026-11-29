import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_111001 : CA 12 T_111001 39 64 := cA_all (by decide +kernel)
theorem c_1110100 : CA 11 T_1110100 23 128 := cA_all (by decide +kernel)
theorem c_1110101 : CA 11 T_1110101 87 128 := cA_all (by decide +kernel)
theorem c_111011 : CA 12 T_111011 55 64 := cA_all (by decide +kernel)

end Stats.Sequences.C12
