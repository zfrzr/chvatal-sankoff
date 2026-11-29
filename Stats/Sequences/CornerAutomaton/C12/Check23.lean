import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_1001000001 : CA 8 T_1001000001 521 1024 := cA_all (by decide +kernel)
theorem c_100100001 : CA 9 T_100100001 265 512 := cA_all (by decide +kernel)
theorem c_10010001 : CA 10 T_10010001 137 256 := cA_all (by decide +kernel)
theorem c_10010010 : CA 10 T_10010010 73 256 := cA_all (by decide +kernel)

end Stats.Sequences.C12
