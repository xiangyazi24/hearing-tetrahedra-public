import HearingTetrahedra.BridgeLaw.Isonormal
import HearingTetrahedra.BridgeLaw.Kernel
import HearingTetrahedra.BridgeLaw.Loops
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A Gaussian bridge in a finite-dimensional space

The Gaussian isometry of `L²(ℝ; V)`, applied to indicators of intervals, gives a
process with independent increments and covariance `2 min(u, w)` times the
identity.  Subtracting the linear interpolation of its value at one gives the
bridge.  Its restriction to a regular grid has exactly the law of the closed loop
formed from independent Gaussian increments.
-/

noncomputable section

open MeasureTheory Module ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeLaw

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Square-integrable vector functions of time. -/
abbrev TimeSpace : Type _ := Lp V 2 (volume : Measure ℝ)

/-- Indices of a chosen Hilbert basis of the time space. -/
def TimeIndex : Set (TimeSpace V) := (exists_hilbertBasis ℝ (TimeSpace V)).choose

/-- A chosen Hilbert basis of the time space. -/
def timeBasis : HilbertBasis (TimeIndex V) ℝ (TimeSpace V) :=
  (exists_hilbertBasis ℝ (TimeSpace V)).choose_spec.choose

/-- The probability space carrying the bridge. -/
abbrev BridgeSpace : Type _ := TimeIndex V → ℝ

/-- The probability law carrying the bridge. -/
abbrev bridgeProb : Measure (BridgeSpace V) := coordLaw (TimeIndex V)

variable {V}

/-- The indicator of the interval from zero to `u` with a constant vector value. -/
def step (u : ℝ) (x : V) : TimeSpace V :=
  indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := u)) measure_Ioc_lt_top.ne x

/-- Inner products of interval indicators at nonnegative times. -/
theorem inner_step {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (x y : V) :
    ⟪step u x, step w y⟫ = min u w * ⟪x, y⟫ := by
  rw [step, step, L2.inner_indicatorConstLp_indicatorConstLp _ _ measure_Ioc_lt_top.ne
    measure_Ioc_lt_top.ne, Set.Ioc_inter_Ioc, sup_idem,
    Real.volume_real_Ioc_of_le (le_min hu hw), sub_zero, smul_eq_mul]

/-- The Gaussian process with independent increments, started at the origin. In each coordinate its
covariance at the times `s` and `s'` is `2 min s s'`, twice that of the standard Brownian motion, as
the heat semigroup of the Laplacian requires. -/
def motion (u : ℝ) (ω : BridgeSpace V) : V :=
  √2 • ∑ c, (noise (timeBasis V) (step u (stdOrthonormalBasis ℝ V c)) ω -
    noise (timeBasis V) (step 0 (stdOrthonormalBasis ℝ V c)) ω) • stdOrthonormalBasis ℝ V c

/-- The Gaussian bridge from the origin to itself in unit time. In each coordinate its covariance at
the times `s` and `s'` is `2 (min s s' - s s')`, twice that of the standard Brownian bridge. -/
def bridge (u : ℝ) (ω : BridgeSpace V) : V := motion u ω - u • motion 1 ω

/-- The process starts at the origin. -/
@[simp] theorem motion_zero (ω : BridgeSpace V) : motion 0 ω = 0 := by
  simp [motion]

/-- The bridge starts at the origin. -/
@[simp] theorem bridge_zero (ω : BridgeSpace V) : bridge 0 ω = 0 := by
  simp [bridge]

/-- The bridge ends at the origin. -/
@[simp] theorem bridge_one (ω : BridgeSpace V) : bridge 1 ω = 0 := by
  simp [bridge]

/-- The vector of the time space representing a scalar increment of the process. -/
def increment (u w : ℝ) (x : V) : TimeSpace V :=
  ∑ c, (√2 * ⟪stdOrthonormalBasis ℝ V c, x⟫) •
    (step u (stdOrthonormalBasis ℝ V c) - step w (stdOrthonormalBasis ℝ V c))

/-- Scalar increments of the process are values of the Gaussian isometry. -/
theorem inner_motion_sub (u w : ℝ) (x : V) :
    ∀ᵐ ω ∂bridgeProb V,
      ⟪motion u ω - motion w ω, x⟫ = noise (timeBasis V) (increment u w x) ω := by
  have h2 := noise_sum (timeBasis V) Finset.univ
    (fun c => √2 * ⟪stdOrthonormalBasis ℝ V c, x⟫)
    (fun c => step u (stdOrthonormalBasis ℝ V c) - step w (stdOrthonormalBasis ℝ V c))
  have h3 : ∀ᵐ ω ∂bridgeProb V, ∀ c, noise (timeBasis V)
      (step u (stdOrthonormalBasis ℝ V c) - step w (stdOrthonormalBasis ℝ V c)) ω =
        noise (timeBasis V) (step u (stdOrthonormalBasis ℝ V c)) ω -
          noise (timeBasis V) (step w (stdOrthonormalBasis ℝ V c)) ω :=
    ae_all_iff.mpr fun c => noise_sub (timeBasis V) _ _
  filter_upwards [h2, h3] with ω h4 h5
  rw [increment, h4, motion, motion, ← smul_sub, ← Finset.sum_sub_distrib, real_inner_smul_left,
    sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h5, ← sub_smul, real_inner_smul_left]
  ring

/-- Inner products of the vectors representing scalar increments. -/
theorem inner_increment {u w u' w' : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (hu' : 0 ≤ u') (hw' : 0 ≤ w')
    (x y : V) : ⟪increment u w x, increment u' w' y⟫ =
      2 * (min u u' - min u w' - (min w u' - min w w')) * ⟪x, y⟫ := by
  have horth (c c' : Fin (finrank ℝ V)) :
      ⟪stdOrthonormalBasis ℝ V c, stdOrthonormalBasis ℝ V c'⟫ = if c = c' then 1 else 0 :=
    orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ V).orthonormal c c'
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp_rw [increment, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, inner_step hu hu', inner_step hu hw', inner_step hw hu',
    inner_step hw hw', horth]
  simp only [mul_ite, mul_one, mul_zero]
  have he (c : Fin (finrank ℝ V)) :
      (∑ c', √2 * ⟪stdOrthonormalBasis ℝ V c, x⟫ * (√2 * ⟪stdOrthonormalBasis ℝ V c', y⟫ *
        ((if c = c' then min u u' else 0) - (if c = c' then min u w' else 0) -
          ((if c = c' then min w u' else 0) - (if c = c' then min w w' else 0))))) =
        2 * (min u u' - min u w' - (min w u' - min w w')) *
          (⟪x, stdOrthonormalBasis ℝ V c⟫ * ⟪stdOrthonormalBasis ℝ V c, y⟫) := by
    rw [Finset.sum_eq_single c]
    · simp only [if_true]
      rw [real_inner_comm x]
      linear_combination (min u u' - min u w' - (min w u' - min w w')) *
        (⟪x, stdOrthonormalBasis ℝ V c⟫ * ⟪stdOrthonormalBasis ℝ V c, y⟫) * hs
    · intro c' _ hc
      simp [hc.symm]
    · simp
  simp_rw [he]
  rw [← Finset.mul_sum, (stdOrthonormalBasis ℝ V).sum_inner_mul_inner]

variable [MeasurableSpace V] [BorelSpace V]

/-- The process is measurable at each time. -/
@[fun_prop]
theorem measurable_motion (u : ℝ) : Measurable (motion (V := V) u) := by
  have h (g : TimeSpace V) : Measurable (noise (timeBasis V) g) :=
    (Lp.stronglyMeasurable _).measurable
  unfold motion
  exact (Finset.measurable_sum _ fun c _ => ((h _).sub (h _)).smul_const _).const_smul _

/-- The bridge is measurable at each time. -/
@[fun_prop]
theorem measurable_bridge (u : ℝ) : Measurable (bridge (V := V) u) := by
  unfold bridge
  fun_prop

end HearingTetrahedra.BridgeLaw
