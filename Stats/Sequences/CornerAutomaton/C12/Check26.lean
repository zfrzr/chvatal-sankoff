import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_101000001 : CA 9 T_101000001 261 512 := cA_all (by decide +kernel)
theorem c_10100001 : CA 10 T_10100001 133 256 := cA_all (by decide +kernel)
theorem c_101000100 : CA 9 T_101000100 69 512 := cA_all (by decide +kernel)
theorem c_101000101 : CA 9 T_101000101 325 512 := cA_all (by decide +kernel)

end Stats.Sequences.C12
