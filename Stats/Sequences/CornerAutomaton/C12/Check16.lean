import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_0110101 : CA 11 T_0110101 86 128 := cA_all (by decide +kernel)
theorem c_011011 : CA 12 T_011011 54 64 := cA_all (by decide +kernel)
theorem c_01110000 : CA 10 T_01110000 14 256 := cA_all (by decide +kernel)
theorem c_01110001 : CA 10 T_01110001 142 256 := cA_all (by decide +kernel)

end Stats.Sequences.C12
