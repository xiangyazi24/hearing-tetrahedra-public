import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndChain
import HearingTetrahedra.Wave.RowEvaluation.MirrorEndTied
import HearingTetrahedra.Wave.ForbiddenTrace.ForbiddenTraceTheorem

/-!
# The chain at a tied end of an altitude band, closed

The integral at the base point of a tied end section and the trace formula near forbidden points
are theorems, so the chain at a tied end holds without further input.
-/

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The chain at a tied end** of an altitude band. -/
theorem altitudeTiedEndChain_closed : AltitudeTiedEndChain :=
  altitudeTiedEndChain tied_baseValue ForbiddenTrace.forbiddenTrace

end HearingTetrahedra.Wave.RowEvaluation
