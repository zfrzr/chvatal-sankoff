import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_111000011 : CA 9 T_111000011 391 512 := cA_all (by decide +kernel)
theorem c_111000100 : CA 9 T_111000100 71 512 := cA_all (by decide +kernel)
theorem c_111000101 : CA 9 T_111000101 327 512 := cA_all (by decide +kernel)
theorem c_11100011 : CA 10 T_11100011 199 256 := cA_all (by decide +kernel)

end Stats.Sequences.C12
