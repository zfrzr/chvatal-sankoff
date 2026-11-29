import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_1100101 : CA 11 T_1100101 83 128 := cA_all (by decide +kernel)
theorem c_110011 : CA 12 T_110011 51 64 := cA_all (by decide +kernel)
theorem c_110100000 : CA 9 T_110100000 11 512 := cA_all (by decide +kernel)
theorem c_110100001 : CA 9 T_110100001 267 512 := cA_all (by decide +kernel)

end Stats.Sequences.C12
