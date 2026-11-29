import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_001000001 : CA 9 T_001000001 260 512 := cA_all (by decide +kernel)
theorem c_00100001 : CA 10 T_00100001 132 256 := cA_all (by decide +kernel)
theorem c_0010001 : CA 11 T_0010001 68 128 := cA_all (by decide +kernel)
theorem c_001001 : CA 12 T_001001 36 64 := cA_all (by decide +kernel)

end Stats.Sequences.C12
