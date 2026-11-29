import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_10000000000 : CA 7 T_10000000000 1 2048 := cA_all (by decide +kernel)
theorem c_10000000001 : CA 7 T_10000000001 1025 2048 := cA_all (by decide +kernel)
theorem c_1000000001 : CA 8 T_1000000001 513 1024 := cA_all (by decide +kernel)
theorem c_100000001 : CA 9 T_100000001 257 512 := cA_all (by decide +kernel)

end Stats.Sequences.C12
