import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_0000000000000 : CA 5 T_0000000000000 0 8192 := cA_all (by decide +kernel)
theorem c_0000000000001 : CA 5 T_0000000000001 4096 8192 := cA_all (by decide +kernel)
theorem c_000000000001 : CA 6 T_000000000001 2048 4096 := cA_all (by decide +kernel)
theorem c_00000000001 : CA 7 T_00000000001 1024 2048 := cA_all (by decide +kernel)

end Stats.Sequences.C12
