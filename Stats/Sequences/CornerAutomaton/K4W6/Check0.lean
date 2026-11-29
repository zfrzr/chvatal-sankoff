import Stats.Sequences.CornerAutomaton.K4W6.Table

namespace Stats.Sequences.K4W6
open Trie (node leaf)

theorem c_00 : CA 10 T_00 0 4 := cA_all (by decide +kernel)
theorem c_01 : CA 10 T_01 2 4 := cA_all (by decide +kernel)
theorem c_1 : CA 11 T_1 1 2 := cA_all (by decide +kernel)

end Stats.Sequences.K4W6
