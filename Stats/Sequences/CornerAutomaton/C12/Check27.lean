import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_10100011 : CA 10 T_10100011 197 256 := cA_all (by decide +kernel)
theorem c_1010010 : CA 11 T_1010010 37 128 := cA_all (by decide +kernel)
theorem c_1010011 : CA 11 T_1010011 101 128 := cA_all (by decide +kernel)
theorem c_10101000 : CA 10 T_10101000 21 256 := cA_all (by decide +kernel)

end Stats.Sequences.C12
