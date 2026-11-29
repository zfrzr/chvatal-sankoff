import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_10010011 : CA 10 T_10010011 201 256 := cA_all (by decide +kernel)
theorem c_100101 : CA 12 T_100101 41 64 := cA_all (by decide +kernel)
theorem c_10011000 : CA 10 T_10011000 25 256 := cA_all (by decide +kernel)
theorem c_10011001 : CA 10 T_10011001 153 256 := cA_all (by decide +kernel)

end Stats.Sequences.C12
