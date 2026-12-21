import Lake
open Lake DSL

package leanplayground where

@[default_target]
lean_lib Leanplayground where

lean_lib «LeanplaygroundUtil» where
  globs := #[.andSubmodules `TLogs.Util]

require "chasenorman" / Canonical @ git "v4.37.0"

require "JOSHCLUNE" / Hammer @ git "v4.37.0"

require "leanprover" / sos @ git "8ba6c3434b3943527947a60c2d1d15a54dc142e5"

require "nomeata" / loogle @ git "9f11169aaebf1ed1e7dcc4077f2aafe0fcf66fd0"

require "PatrickMassot" / verbose @ git "ea52f4bf6c60d986cb3fa2a5b7d7a8429b886eed"

require "leanprover" / verso @ git "v4.37.0"

require "leanprover-community" / mathlib @ git "v4.37.1"
