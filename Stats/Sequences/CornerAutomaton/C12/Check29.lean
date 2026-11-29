import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_10110001 : CA 10 T_10110001 141 256 := cA_all (by decide +kernel)
theorem c_1011001 : CA 11 T_1011001 77 128 := cA_all (by decide +kernel)
theorem c_101101 : CA 12 T_101101 45 64 := cA_all (by decide +kernel)
theorem c_1011100 : CA 11 T_1011100 29 128 := cA_all (by decide +kernel)

end Stats.Sequences.C12
