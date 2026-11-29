import Stats.Sequences.CornerAutomaton.K3W6.Table

namespace Stats.Sequences.K3W6
open Trie (node leaf)

theorem c_0 : CA 11 T_0 0 2 := cA_all (by decide +kernel)
theorem c_1 : CA 11 T_1 1 2 := cA_all (by decide +kernel)

end Stats.Sequences.K3W6
