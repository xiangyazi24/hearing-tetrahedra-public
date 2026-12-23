import HearingTetrahedra.CrossMoment.OUClockProduct
import HearingTetrahedra.CrossMoment.OUJumpLaw
import HearingTetrahedra.CrossMoment.BridgeInnovations

/-! # Lebesgue density of a finite bridge chain
The final observation at the pinned endpoint is not assigned a Lebesgue
density; it is the closing heat factor. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace HearingTetrahedra.CrossMoment.BridgeChainDensity
open OUGaussianKernel OUBridge

def heat (d : ℝ) (x y : Plane) : ℝ := planarDensity d (OUGaussianKernel.sq (fun i ↦ y i-x i))

def mean (d s : ℝ) (x m : Plane) (i : Fin 2) : ℝ :=
  m i + s/(d+s)*(x i-m i)

def variance (d s : ℝ) : ℝ := 2*d*s/(d+s)

def transition (d s : ℝ) (m x y : Plane) : ℝ :=
  normal (variance d s) (fun i ↦ y i-mean d s x m i)

theorem heat_pos {d : ℝ} (hd : 0 < d) (x y : Plane) : 0 < heat d x y := by
  unfold heat planarDensity
  positivity

theorem variance_pos {d s : ℝ} (hd : 0 < d) (hs : 0 < s) : 0 < variance d s := by
  unfold variance
  positivity

private theorem square_split {d s : ℝ} (hd : 0 < d) (hs : 0 < s) (x y m : ℝ) :
    -(y-x)^2/(4*d) - (m-y)^2/(4*s) =
      -(m-x)^2/(4*(d+s)) - (y-(m+s/(d+s)*(x-m)))^2/(2*variance d s) := by
  unfold variance
  field_simp [hd.ne',hs.ne',(add_pos hd hs).ne']; ring

/-- One free-heat ratio is exactly the innovation density, including its area factor. -/
theorem heat_split {d s : ℝ} (hd : 0 < d) (hs : 0 < s) (x y m : Plane) :
    heat d x y * heat s y m = heat (d+s) x m * transition d s m x y := by
  have hcoef : (1/(4*Real.pi*d))*(1/(4*Real.pi*s)) =
      (1/(4*Real.pi*(d+s)))*(1/(2*Real.pi*variance d s)) := by
    unfold variance
    field_simp [hd.ne',hs.ne',(add_pos hd hs).ne',Real.pi_pos.ne']; ring
  have he : -OUGaussianKernel.sq (fun i ↦ y i-x i)/(4*d) + -OUGaussianKernel.sq (fun i ↦ m i-y i)/(4*s) =
      -OUGaussianKernel.sq (fun i ↦ m i-x i)/(4*(d+s)) + -OUGaussianKernel.sq (fun i ↦ y i-mean d s x m i)/(2*variance d s) := by
    unfold OUGaussianKernel.sq mean
    simp only [Fin.sum_univ_two,neg_add,add_div]
    linear_combination square_split hd hs (x 0) (y 0) (m 0) + square_split hd hs (x 1) (y 1) (m 1)
  unfold heat planarDensity transition normal
  rw [show Real.exp (-OUGaussianKernel.sq (fun i ↦ y i-mean d s x m i)/(2*variance d s))/(2*Real.pi*variance d s) =
    (1/(2*Real.pi*variance d s))*Real.exp (-OUGaussianKernel.sq (fun i ↦ y i-mean d s x m i)/(2*variance d s)) by ring]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (1/(4*Real.pi*(d+s))),← Real.exp_add,← Real.exp_add,hcoef,he]

/-- Sampled-bridge coefficient from the covariance calculation agrees
with the heat kernel's center and variance, with no factor of two missing. -/
theorem time_parameters (T u v : ℝ≥0) :
    (((T:ℝ)-v)/(((v:ℝ)-u)+((T:ℝ)-v)) = BridgeInnovations.keep T u v ∧
    variance ((v:ℝ)-u) ((T:ℝ)-v) = 2*BridgeInnovations.clockVar T u v) := by
  unfold BridgeInnovations.clockVar BridgeInnovations.keep variance
  rw [show (v:ℝ)-u+((T:ℝ)-v) = (T:ℝ)-u by ring]
  exact ⟨rfl,by ring⟩

end HearingTetrahedra.CrossMoment.BridgeChainDensity
