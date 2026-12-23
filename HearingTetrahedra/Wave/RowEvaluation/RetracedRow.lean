import HearingTetrahedra.Wave.LocalModel.LocalComparison
import HearingTetrahedra.Wave.RowEvaluation.RetracedEvaluation
import HearingTetrahedra.Wave.WedgeFrontKernel.FrontKernelTheorem
import HearingTetrahedra.Wave.WedgeKernel.TraceBoundRegular

/-!
# The row of a retraced perpendicular

The local comparison, the regularity of the models and the front of the wedge are theorems, so
that the evaluation of the row depends only on the forbidden trace, the finiteness of the
carriers and the isolation of the periods.
-/

namespace HearingTetrahedra.Wave.RowEvaluation

open PeriodicTrace

/-- **The evaluation of the rows of retraced perpendiculars.** -/
theorem retracedPerpendicular_evaluation (forbidden : ForbiddenTrace) (finite : FiniteCarriers)
    (isolation : PeriodIsolation) : EvaluationOf RetracedPerpendicular :=
  evaluationOf_retracedPerpendicular forbidden LocalModel.localComparison
    (modelsRegular_of_wedge LocalModel.wedgeModesRegular) WedgeFrontKernel.wedgeFrontKernel
      finite isolation

end HearingTetrahedra.Wave.RowEvaluation
