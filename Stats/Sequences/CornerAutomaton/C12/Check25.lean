import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_1001101 : CA 11 T_1001101 89 128 := cA_all (by decide +kernel)
theorem c_100111 : CA 12 T_100111 57 64 := cA_all (by decide +kernel)
theorem c_1010000000 : CA 8 T_1010000000 5 1024 := cA_all (by decide +kernel)
theorem c_1010000001 : CA 8 T_1010000001 517 1024 := cA_all (by decide +kernel)

end Stats.Sequences.C12
