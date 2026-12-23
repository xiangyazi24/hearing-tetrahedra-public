import HearingTetrahedra.GermFormula.BlockKernelModes

/-! # The killed kernel and the ordinary Brownian endpoint event

The OU path is a positive scalar multiple of a time-changed Brownian path
with generator the Laplacian. Its clock exhausts a whole interval, not only
the transformed dyadic samples. We pass from dyadic survival to strict
survival only for almost every starting point, as required in the integrated
two-label calculation.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
open CrossMoment
open OUGaussianKernel OUModePath OUCanonicalPaths OUKernelSetLaw

/-- Uncontracted squared-radius-clock path. -/
def uncontractedPath {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x : Plane)
    (w : Fin 2 → Ω) (s : ℝ≥0) : Plane :=
  fun i => x i + sqrt 2 * B s (w i)

private theorem clock_coe {v : ℝ} (hv : 0 ≤ v) :
    ((OUSupMoment.ouTime v : ℝ≥0):ℝ) = (exp (2*v)-1)/2 := by
  have he : 1 ≤ exp (2*v) := one_le_exp_iff.mpr (by positivity)
  exact Real.coe_toNNReal _ (by positivity)

/-- The time-change fills the entire Brownian time interval. -/
theorem coneClock_onto {T : ℝ} (hT : 0 < T) :
    (fun t : ℝ => OUSupMoment.ouTime (T*t)) '' Icc 0 1 =
      Icc 0 (OUSupMoment.ouTime T) := by
  ext s
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨zero_le,?_⟩
    change ((OUSupMoment.ouTime (T*t):ℝ≥0):ℝ) ≤ ((OUSupMoment.ouTime T:ℝ≥0):ℝ)
    rw [clock_coe (mul_nonneg hT.le ht.1),clock_coe hT.le]
    have hh := exp_le_exp.mpr (show 2*(T*t) ≤ 2*T by nlinarith [mul_nonneg hT.le (sub_nonneg.mpr ht.2)])
    linarith
  · intro hs
    let u : ℝ := log (2*(s:ℝ)+1)
    have harg : 0 < 2*(s:ℝ)+1 := by positivity
    have hu : 0 ≤ u := log_nonneg (by have := s.coe_nonneg; linarith : (1:ℝ) ≤ 2*(s:ℝ)+1)
    have hsc : (s:ℝ) ≤ ((OUSupMoment.ouTime T:ℝ≥0):ℝ) := hs.2
    rw [clock_coe hT.le] at hsc
    have hut : u ≤ 2*T := (log_le_iff_le_exp harg).mpr (by linarith)
    refine ⟨u/(2*T),⟨div_nonneg hu (by positivity), (div_le_iff₀ (by positivity : 0 < 2*T)).mpr (by linarith)⟩,?_⟩
    apply NNReal.eq
    rw [clock_coe (mul_nonneg hT.le (div_nonneg hu (by positivity)))]
    have he : 2*(T*(u/(2*T)))=u := by field_simp [hT.ne']
    rw [he,show exp u = 2*(s:ℝ)+1 by exact exp_log harg]
    ring

theorem contractedPath_wedge_iff {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x : Plane)
    (th T : ℝ) (w : Fin 2 → Ω) (t : ℝ) :
    trajectory B x T w t ∈ OUKilledDyadic.wedge th ↔
      uncontractedPath B x w (OUSupMoment.ouTime (T*t)) ∈ OUKilledDyadic.wedge th := by
  let a := exp (-(T*t))
  let z := uncontractedPath B x w (OUSupMoment.ouTime (T*t))
  have ha : 0 < a := exp_pos _
  change (0 < a*z 0 ∧ 0 < sin th*(a*z 1)-cos th*(a*z 0)) ↔
      (0 < z 0 ∧ 0 < sin th*z 1-cos th*z 0)
  rw [show sin th*(a*z 1)-cos th*(a*z 0) = a*(sin th*z 1-cos th*z 0) by ring]
  simp only [mul_pos_iff_of_pos_left ha]

theorem strictSurvival_uncontracted {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x : Plane)
    (th : ℝ) {T : ℝ} (hT : 0<T) (w : Fin 2 → Ω) :
    OUMovingGuard.survives th (trajectory B x T w) ↔
    ∀ s ∈ Icc 0 (OUSupMoment.ouTime T), uncontractedPath B x w s ∈ OUKilledDyadic.wedge th := by
  rw [← coneClock_onto hT]
  constructor
  · intro h s hs
    rcases hs with ⟨t,ht,rfl⟩
    exact (contractedPath_wedge_iff _ _ _ _ _ _).mp (h t ht)
  · intro h t ht
    exact (contractedPath_wedge_iff _ _ _ _ _ _).mpr (h _ ⟨t,ht,rfl⟩)

theorem uncontract_endpoint {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x : Plane)
    (T : ℝ) (w : Fin 2 → Ω) :
    (fun i => exp T * trajectory B x T w 1 i) = uncontractedPath B x w (OUSupMoment.ouTime T) := by
  funext i
  simp only [trajectory,OUSupMoment.coord,mul_one,uncontractedPath]
  rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {mu : Measure Ω} [IsProbabilityMeasure mu]
variable {B : ℝ≥0 → Ω → ℝ}

end HearingTetrahedra.GermFormula.BlockAmplitude
