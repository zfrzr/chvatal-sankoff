import Stats.Sequences.CornerAutomaton.C12.Table

namespace Stats.Sequences.C12
open Trie (node leaf)

theorem c_000001 : CA 12 T_000001 32 64 := cA_all (by decide +kernel)
theorem c_0000100 : CA 11 T_0000100 16 128 := cA_all (by decide +kernel)
theorem c_0000101 : CA 11 T_0000101 80 128 := cA_all (by decide +kernel)
theorem c_000011 : CA 12 T_000011 48 64 := cA_all (by decide +kernel)

end Stats.Sequences.C12
