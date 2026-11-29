import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_01000011 : CA 10 T_01000011 194 256 := cA_all (by decide +kernel)
theorem c_0100010 : CA 11 T_0100010 34 128 := cA_all (by decide +kernel)
theorem c_0100011 : CA 11 T_0100011 98 128 := cA_all (by decide +kernel)
theorem c_01001000 : CA 10 T_01001000 18 256 := cA_all (by decide +kernel)

end Stats.Sequences.C12
