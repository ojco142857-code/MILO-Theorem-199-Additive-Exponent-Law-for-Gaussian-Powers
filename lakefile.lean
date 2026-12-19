import Lake
open Lake DSL

package Teorema199LeyAditivaGaussiana where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib Teorema199LeyAditivaGaussiana where

lean_lib Teorema199LeyAditivaGaussianaVerificado where
