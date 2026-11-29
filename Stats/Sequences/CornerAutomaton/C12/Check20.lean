import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_1000001001 : CA 8 T_1000001001 577 1024 := cA_all (by decide +kernel)
theorem c_100000101 : CA 9 T_100000101 321 512 := cA_all (by decide +kernel)
theorem c_10000011 : CA 10 T_10000011 193 256 := cA_all (by decide +kernel)
theorem c_10000100 : CA 10 T_10000100 33 256 := cA_all (by decide +kernel)

end Stats.Sequences.C12
