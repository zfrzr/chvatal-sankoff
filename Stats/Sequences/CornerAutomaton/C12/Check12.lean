import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_010100001 : CA 9 T_010100001 266 512 := cA_all (by decide +kernel)
theorem c_01010001 : CA 10 T_01010001 138 256 := cA_all (by decide +kernel)
theorem c_01010010 : CA 10 T_01010010 74 256 := cA_all (by decide +kernel)
theorem c_01010011 : CA 10 T_01010011 202 256 := cA_all (by decide +kernel)

end Stats.Sequences.C12
