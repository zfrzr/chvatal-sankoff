import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_11010001 : CA 10 T_11010001 139 256 := cA_all (by decide +kernel)
theorem c_1101001 : CA 11 T_1101001 75 128 := cA_all (by decide +kernel)
theorem c_110101 : CA 12 T_110101 43 64 := cA_all (by decide +kernel)
theorem c_110110 : CA 12 T_110110 27 64 := cA_all (by decide +kernel)

end Stats.Sequences.C12
