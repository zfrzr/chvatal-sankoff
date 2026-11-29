import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_0000000001 : CA 8 T_0000000001 512 1024 := cA_all (by decide +kernel)
theorem c_000000001 : CA 9 T_000000001 256 512 := cA_all (by decide +kernel)
theorem c_00000001 : CA 10 T_00000001 128 256 := cA_all (by decide +kernel)
theorem c_0000001 : CA 11 T_0000001 64 128 := cA_all (by decide +kernel)

end Stats.Sequences.C12
