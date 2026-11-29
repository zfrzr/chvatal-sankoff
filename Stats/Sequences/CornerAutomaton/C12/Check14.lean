import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_011000000 : CA 9 T_011000000 6 512 := cA_all (by decide +kernel)
theorem c_011000001 : CA 9 T_011000001 262 512 := cA_all (by decide +kernel)
theorem c_01100001 : CA 10 T_01100001 134 256 := cA_all (by decide +kernel)
theorem c_01100010 : CA 10 T_01100010 70 256 := cA_all (by decide +kernel)

end Stats.Sequences.C12
