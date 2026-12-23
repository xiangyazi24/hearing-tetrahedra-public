import Lake
open Lake DSL

package «hearingTetrahedra» where
  version := v!"0.1.0"
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "0df444a360eaa60ab8c11dca51a86af692955474"

/-- Algebraic and geometric lemmas of the Hearing-tetrahedra proof. -/
@[default_target]
lean_lib HearingTetrahedra where
