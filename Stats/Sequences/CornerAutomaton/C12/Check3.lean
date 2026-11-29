import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_00010000 : CA 10 T_00010000 8 256 := cA_all (by decide +kernel)
theorem c_00010001 : CA 10 T_00010001 136 256 := cA_all (by decide +kernel)
theorem c_0001001 : CA 11 T_0001001 72 128 := cA_all (by decide +kernel)
theorem c_000101 : CA 12 T_000101 40 64 := cA_all (by decide +kernel)

end Stats.Sequences.C12
