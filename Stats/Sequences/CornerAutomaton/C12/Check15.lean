import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_01100011 : CA 10 T_01100011 198 256 := cA_all (by decide +kernel)
theorem c_011001 : CA 12 T_011001 38 64 := cA_all (by decide +kernel)
theorem c_01101000 : CA 10 T_01101000 22 256 := cA_all (by decide +kernel)
theorem c_01101001 : CA 10 T_01101001 150 256 := cA_all (by decide +kernel)

end Stats.Sequences.C12
