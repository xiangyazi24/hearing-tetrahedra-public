import HearingTetrahedra.GermFormula.BlockPlanarCrossing
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic
import HearingTetrahedra.HeatPairs.GermData
import Mathlib.Analysis.Analytic.Order
import HearingTetrahedra.HeatPairs.GermDataKernel
import HearingTetrahedra.HeatPairs.SingleInsertionTerm
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.Prod
import HearingTetrahedra.GermFormula.GaussianCone
import Mathlib.Analysis.Meromorphic.Basic
import HearingTetrahedra.GermFormula.LowPairFrame
import HearingTetrahedra.GermFormula.InsertionOrderGeometry

/-! # Physical plane and coarea normalization of the insertion ray -/
noncomputable section
namespace HearingTetrahedra.GermFormula.InsertionRay
open TetraGram CumulativeOrders ContactTypes HeatPairs BlockAmplitude LowContact
open Real InnerProductGeometry
open scoped RealInnerProductSpace

/-- Product of the outside line factor, the two singleton amplitudes,
and orientation count. The merged two-face Brownian amplitude is not included. -/
def externalFactor (v : Face → Point) (σ : Equiv.Perm Face) (weight : ℝ) : ℝ :=
  2*weight*π*(faceArea v (σ 0)^2*faceArea v (σ 1)^2) /
    ((3*volume v)^2*sqrt (retainedMinor v σ))

private theorem pull_scale {n R s sc w P J C : ℝ} (hn : 0<n) (hJ : 0<J)
    (hs : 0<s) (h1 : s*C*J = n^3*R) (h2 : sc*s*J^2 = w*(4*π*R/n)*P) :
    (2*w*π*P/(n^2*J))*(2*C/n^2) = sc := by
  apply mul_right_cancel₀ (mul_ne_zero hs.ne' (pow_ne_zero 2 hJ.ne'))
  rw [show sc*(s*J^2) = sc*s*J^2 by ring, h2]
  calc
    (2*w*π*P/(n^2*J)*(2*C/n^2))*(s*J^2) = 4*w*π*P*(s*C*J)/n^4 := by
      field_simp [hn.ne',hJ.ne']; ring
    _ = w*(4*π*R/n)*P := by rw [h1]; field_simp [hn.ne']

/-- The full orientation factor and the two delta halves are the same
calculation at weights one and one half. Area steps are divided by 3V once. -/
theorem external_times_area {v : Face → Point} {σ : Equiv.Perm Face}
    (hv : AffineIndependent ℝ v) (hg : InsertionGeometry v σ)
    {weight : ℝ} (hw : 0<weight) :
    externalFactor v σ weight * (2*sqrt (mergedMinor v σ)/(3*volume v)^2) =
      (insertionTerm v weight σ).scale := by
  let t := insertionTerm v weight σ
  let J := sqrt (retainedMinor v σ)
  let C := sqrt (mergedMinor v σ)
  have hJ : 0<J := sqrt_pos.mpr (retainedMinor_pos hv σ)
  have hC : 0<C := sqrt_pos.mpr (mergedMinor_pos hv σ)
  have j2 : J^2 = retainedMinor v σ := sq_sqrt (retainedMinor_pos hv σ).le
  have c2 : C^2 = mergedMinor v σ := sq_sqrt (mergedMinor_pos hv σ).le
  have V := hg.values hv hw
  have hs : 0<t.slope := V.centered.slope_pos
  have hv0 := volume_pos v hv
  have hR := hg.radius_pos hv
  have he : t.slope*C*J = (3*volume v)^3*Rigidity.cumulativeRadius v := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,c2,j2,mul_assoc]
    have ha := V.slope_sq
    change t.slope^2*(mergedMinor v σ*retainedMinor v σ)=_ at ha
    rw [ha, ← three_volume_mul_cumulativeRadius hv, volumeMinor]
    ring
  have hh := V.growth
  rw [← j2] at hh
  exact pull_scale (by positivity) hJ hs he hh

end HearingTetrahedra.GermFormula.InsertionRay
