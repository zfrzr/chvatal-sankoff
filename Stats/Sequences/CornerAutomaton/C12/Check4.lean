import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_0001100 : CA 11 T_0001100 24 128 := cA_all (by decide +kernel)
theorem c_0001101 : CA 11 T_0001101 88 128 := cA_all (by decide +kernel)
theorem c_000111 : CA 12 T_000111 56 64 := cA_all (by decide +kernel)
theorem c_001000000 : CA 9 T_001000000 4 512 := cA_all (by decide +kernel)

end Stats.Sequences.C12
