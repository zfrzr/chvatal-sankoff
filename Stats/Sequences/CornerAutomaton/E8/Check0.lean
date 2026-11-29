import Stats.Sequences.CornerAutomaton.E8.Table

namespace Stats.Sequences.E8
open Trie (node leaf)

theorem c_0 : CA 11 T_0 0 2 := cA_all (by decide +kernel)
theorem c_1 : CA 11 T_1 1 2 := cA_all (by decide +kernel)

end Stats.Sequences.E8
