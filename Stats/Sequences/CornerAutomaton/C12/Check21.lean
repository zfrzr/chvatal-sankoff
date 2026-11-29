import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_10000101 : CA 10 T_10000101 161 256 := cA_all (by decide +kernel)
theorem c_1000011 : CA 11 T_1000011 97 128 := cA_all (by decide +kernel)
theorem c_100010000 : CA 9 T_100010000 17 512 := cA_all (by decide +kernel)
theorem c_100010001 : CA 9 T_100010001 273 512 := cA_all (by decide +kernel)

end Stats.Sequences.C12
