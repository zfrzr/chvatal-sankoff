import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_00101000 : CA 10 T_00101000 20 256 := cA_all (by decide +kernel)
theorem c_00101001 : CA 10 T_00101001 148 256 := cA_all (by decide +kernel)
theorem c_0010101 : CA 11 T_0010101 84 128 := cA_all (by decide +kernel)
theorem c_001011 : CA 12 T_001011 52 64 := cA_all (by decide +kernel)

end Stats.Sequences.C12
