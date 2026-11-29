import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_1100001000 : CA 8 T_1100001000 67 1024 := cA_all (by decide +kernel)
theorem c_1100001001 : CA 8 T_1100001001 579 1024 := cA_all (by decide +kernel)
theorem c_110000101 : CA 9 T_110000101 323 512 := cA_all (by decide +kernel)
theorem c_11000011 : CA 10 T_11000011 195 256 := cA_all (by decide +kernel)

end Stats.Sequences.C12
