import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_10001001 : CA 10 T_10001001 145 256 := cA_all (by decide +kernel)
theorem c_1000101 : CA 11 T_1000101 81 128 := cA_all (by decide +kernel)
theorem c_100011 : CA 12 T_100011 49 64 := cA_all (by decide +kernel)
theorem c_1001000000 : CA 8 T_1001000000 9 1024 := cA_all (by decide +kernel)

end Stats.Sequences.C12
