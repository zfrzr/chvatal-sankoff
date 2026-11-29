import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_010101 : CA 12 T_010101 42 64 := cA_all (by decide +kernel)
theorem c_0101100 : CA 11 T_0101100 26 128 := cA_all (by decide +kernel)
theorem c_0101101 : CA 11 T_0101101 90 128 := cA_all (by decide +kernel)
theorem c_010111 : CA 12 T_010111 58 64 := cA_all (by decide +kernel)

end Stats.Sequences.C12
