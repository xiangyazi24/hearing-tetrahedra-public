import HearingTetrahedra.Dirichlet.FriedrichsEnergy
import HearingTetrahedra.Wave.PeriodicTrace.WaveModels
import HearingTetrahedra.Wave.LocalModel.BesselProfile
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Separated solutions of the eigenvalue equation about an edge

The function `Im (z ^ ν) B_ν (ρ² |z|² / 4) b(x₃)`, where `z` is the projection of the point to
the plane orthogonal to the edge and `b'' = -ζ² b`, satisfies `-Δ e = (ρ² + ζ²) e` off the half
plane where `z` is a nonpositive real number. It and its gradient have polynomial growth when
`ν ≥ 1`.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff ComplexConjugate
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

open PeriodicTrace

/-- The projection to the plane orthogonal to the edge, as a linear map. -/
def planeMap : Point →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3) : Point →L[ℝ] ℝ) +
    (EuclideanSpace.proj (1 : Fin 3) : Point →L[ℝ] ℝ).smulRight Complex.I

/-- The linear map is the projection. -/
theorem planeMap_apply (x : Point) : planeMap x = planePart x := by
  change (x 0 : ℂ) + x 1 • Complex.I = _
  rw [Complex.real_smul]
  rfl

/-- The coordinate along the edge, as a linear map. -/
def axisMap : Point →L[ℝ] ℝ := (EuclideanSpace.proj (2 : Fin 3) : Point →L[ℝ] ℝ)

/-- The factor of a separated solution along the edge. -/
structure IsAxialFactor (ζ : ℝ) (b b' : ℝ → ℂ) : Prop where
  /-- The first derivative. -/
  deriv_first : ∀ t, HasDerivAt b (b' t) t
  /-- The equation `b'' = -ζ² b`. -/
  deriv_second : ∀ t, HasDerivAt b' (-((ζ : ℂ) ^ 2 * b t)) t
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ b
  /-- Bounds for the factor and its derivative. -/
  bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, ‖b t‖ ≤ K ∧ ‖b' t‖ ≤ K

/-- The radial and angular factor of a separated solution. -/
def planarFactor (ν κ : ℝ) (z : ℂ) : ℝ :=
  (z ^ (ν : ℂ)).im * besselProfile ν (κ * ‖z‖ ^ 2)

/-- The separated solution. -/
def separated (ν κ : ℝ) (b : ℝ → ℂ) (x : Point) : ℂ :=
  (planarFactor ν κ (planeMap x) : ℂ) * b (axisMap x)

variable {ν κ : ℝ}

private theorem contDiffAt_power {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun w : ℂ => (w ^ (ν : ℂ)).im) z := by
  have h1 : AnalyticAt ℂ (fun w : ℂ => w ^ (ν : ℂ)) z :=
    analyticAt_id.cpow analyticAt_const hz
  exact Complex.imCLM.contDiff.contDiffAt.comp z (h1.contDiffAt.restrict_scalars ℝ)

/-- The separated solution is smooth off the cut. -/
theorem contDiffAt_separated (hν : 0 ≤ ν) {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) {x : Point}
    (hx : planeMap x ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ (separated ν κ b) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y => ((planeMap y) ^ (ν : ℂ)).im) x :=
    (contDiffAt_power hx).comp x planeMap.contDiff.contDiffAt
  have h2 : ContDiff ℝ ∞ fun y => besselProfile ν (κ * ‖planeMap y‖ ^ 2) :=
    (contDiff_besselProfile hν).comp (contDiff_const.mul (planeMap.contDiff.norm_sq ℝ))
  have h3 : ContDiffAt ℝ ∞ (fun y => (planarFactor ν κ (planeMap y) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (h1.mul h2.contDiffAt)
  exact h3.mul (hb.comp axisMap.contDiff).contDiffAt

section Lines

/-- A second derivative along a line computes the second directional derivative. -/
private theorem second_derivative_line {φ : Point → ℂ} {x v : Point}
    (hs : ContDiffAt ℝ ∞ φ x) {g : ℝ → ℂ} {c : ℂ}
    (h1 : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ => φ (x + s • v)) (g t) t)
    (h2 : HasDerivAt g c 0) : fderiv ℝ (fun y => fderiv ℝ φ y v) x v = c := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    have h3 := ((hasDerivAt_id t).smul_const v).const_add x
    rwa [one_smul] at h3
  have h0 : x + (0 : ℝ) • v = x := by rw [zero_smul, add_zero]
  have hcont : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    have h3 := (hline 0).continuousAt.tendsto
    rwa [h0] at h3
  have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y := by
    filter_upwards [(hs.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
    exact hy.differentiableAt (by simp)
  have h3 : (fun t : ℝ => fderiv ℝ φ (x + t • v) v) =ᶠ[𝓝 0] g := by
    filter_upwards [hcont.eventually hdiff, h1] with t h4 h5
    exact (h4.hasFDerivAt.comp_hasDerivAt t (hline t)).unique h5
  have h4 : DifferentiableAt ℝ (fun y => fderiv ℝ φ y v) x :=
    ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const v)
  have h5 : HasFDerivAt (fun y => fderiv ℝ φ y v) (fderiv ℝ (fun y => fderiv ℝ φ y v) x)
      (x + (0 : ℝ) • v) := by
    rw [h0]
    exact h4.hasFDerivAt
  exact ((h5.comp_hasDerivAt (0 : ℝ) (hline 0)).congr_of_eventuallyEq h3.symm).unique h2

private theorem power_line (z w : ℂ) (μ : ℂ) {t : ℝ} (h : z + t * w ∈ Complex.slitPlane) :
    HasDerivAt (fun s : ℝ => (z + s * w) ^ μ) (μ * (z + t * w) ^ (μ - 1) * w) t := by
  have h1 : HasDerivAt (fun s : ℂ => z + s * w) w (t : ℂ) := by
    have h2 := ((hasDerivAt_id (t : ℂ)).mul_const w).const_add z
    rwa [one_mul] at h2
  exact (h1.cpow_const h).comp_ofReal

private theorem im_line {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).im) f'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

/-- The first derivative of the planar factor along a line of unit speed. -/
private def firstLine (ν κ : ℝ) (z w : ℂ) (t : ℝ) : ℝ :=
  ((ν : ℂ) * (z + t * w) ^ ((ν : ℂ) - 1) * w).im * besselProfile ν (κ * ‖z + t * w‖ ^ 2) +
    ((z + t * w) ^ (ν : ℂ)).im * (-besselProfile (ν + 1) (κ * ‖z + t * w‖ ^ 2) *
      (κ * (2 * (z.re * w.re + z.im * w.im) + 2 * t)))

private theorem norm_line {w : ℂ} (hw : w.re ^ 2 + w.im ^ 2 = 1) (z : ℂ) (t : ℝ) :
    ‖z + t * w‖ ^ 2 = ‖z‖ ^ 2 + 2 * t * (z.re * w.re + z.im * w.im) + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linear_combination t ^ 2 * hw

private theorem profile_line {μ : ℝ} (hμ : 0 ≤ μ) (κ : ℝ) {w : ℂ}
    (hw : w.re ^ 2 + w.im ^ 2 = 1) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => besselProfile μ (κ * ‖z + s * w‖ ^ 2))
      (-besselProfile (μ + 1) (κ * ‖z + t * w‖ ^ 2) *
        (κ * (2 * (z.re * w.re + z.im * w.im) + 2 * t))) t := by
  have h1 : HasDerivAt (fun s : ℝ => κ * ‖z + s * w‖ ^ 2)
      (κ * (2 * (z.re * w.re + z.im * w.im) + 2 * t)) t := by
    simp only [norm_line hw]
    have h2 := (((((hasDerivAt_id t).const_mul 2).mul_const
      (z.re * w.re + z.im * w.im)).const_add (‖z‖ ^ 2)).add ((hasDerivAt_id t).pow 2)).const_mul κ
    refine h2.congr_deriv ?_
    simp
  exact (hasDerivAt_besselProfile hμ _).comp t h1

private theorem planar_line (hν : 0 ≤ ν) {w : ℂ} (hw : w.re ^ 2 + w.im ^ 2 = 1) {z : ℂ} {t : ℝ}
    (h : z + t * w ∈ Complex.slitPlane) :
    HasDerivAt (fun s : ℝ => planarFactor ν κ (z + s * w)) (firstLine ν κ z w t) t :=
  (im_line (power_line z w ν h)).mul (profile_line hν κ hw z t)

private theorem firstLine_deriv (hν : 0 ≤ ν) {w : ℂ} (hw : w.re ^ 2 + w.im ^ 2 = 1) {z : ℂ}
    (h : z ∈ Complex.slitPlane) :
    HasDerivAt (firstLine ν κ z w)
      (((ν : ℂ) * (((ν : ℂ) - 1) * z ^ ((ν : ℂ) - 1 - 1) * w) * w).im *
          besselProfile ν (κ * ‖z‖ ^ 2) -
        4 * κ * ((ν : ℂ) * z ^ ((ν : ℂ) - 1) * w).im * (z.re * w.re + z.im * w.im) *
          besselProfile (ν + 1) (κ * ‖z‖ ^ 2) +
        (z ^ (ν : ℂ)).im * (4 * κ ^ 2 * (z.re * w.re + z.im * w.im) ^ 2 *
          besselProfile (ν + 2) (κ * ‖z‖ ^ 2) - 2 * κ * besselProfile (ν + 1) (κ * ‖z‖ ^ 2)))
      0 := by
  have h0 : z + ((0 : ℝ) : ℂ) * w = z := by rw [Complex.ofReal_zero, zero_mul, add_zero]
  have h' : z + ((0 : ℝ) : ℂ) * w ∈ Complex.slitPlane := by rwa [h0]
  have a1 := im_line (((power_line z w ((ν : ℂ) - 1) h').const_mul (ν : ℂ)).mul_const w)
  have a2 := im_line (power_line z w ν h')
  have b1 := profile_line hν κ hw z 0
  have b2 := profile_line (μ := ν + 1) (by linarith) κ hw z 0
  have c1 : HasDerivAt (fun s : ℝ => κ * (2 * (z.re * w.re + z.im * w.im) + 2 * s)) (κ * 2) 0 := by
    have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add
      (2 * (z.re * w.re + z.im * w.im))).const_mul κ
    rwa [mul_one] at h2
  have h3 := (a1.mul b1).add (a2.mul (b2.neg.mul c1))
  have h4 : ν + 1 + 1 = ν + 2 := by ring
  refine h3.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.neg_apply, h0, h4]
  ring

end Lines

private theorem planar_cancellation (hν : 0 ≤ ν) {z : ℂ} (h : z ∈ Complex.slitPlane) :
    (((ν : ℂ) * (((ν : ℂ) - 1) * z ^ ((ν : ℂ) - 1 - 1) * 1) * 1).im *
          besselProfile ν (κ * ‖z‖ ^ 2) -
        4 * κ * ((ν : ℂ) * z ^ ((ν : ℂ) - 1) * 1).im * z.re *
          besselProfile (ν + 1) (κ * ‖z‖ ^ 2) +
        (z ^ (ν : ℂ)).im * (4 * κ ^ 2 * z.re ^ 2 *
          besselProfile (ν + 2) (κ * ‖z‖ ^ 2) - 2 * κ * besselProfile (ν + 1) (κ * ‖z‖ ^ 2))) +
      (((ν : ℂ) * (((ν : ℂ) - 1) * z ^ ((ν : ℂ) - 1 - 1) * Complex.I) * Complex.I).im *
          besselProfile ν (κ * ‖z‖ ^ 2) -
        4 * κ * ((ν : ℂ) * z ^ ((ν : ℂ) - 1) * Complex.I).im * z.im *
          besselProfile (ν + 1) (κ * ‖z‖ ^ 2) +
        (z ^ (ν : ℂ)).im * (4 * κ ^ 2 * z.im ^ 2 *
          besselProfile (ν + 2) (κ * ‖z‖ ^ 2) - 2 * κ * besselProfile (ν + 1) (κ * ‖z‖ ^ 2))) =
      -(4 * κ * planarFactor ν κ z) := by
  have hz : z ≠ 0 := Complex.slitPlane_ne_zero h
  have e1 : ((ν : ℂ) * (((ν : ℂ) - 1) * z ^ ((ν : ℂ) - 1 - 1) * Complex.I) * Complex.I).im =
      -((ν : ℂ) * (((ν : ℂ) - 1) * z ^ ((ν : ℂ) - 1 - 1) * 1) * 1).im := by
    rw [← Complex.neg_im]
    congr 1
    linear_combination (ν : ℂ) * (((ν : ℂ) - 1) * z ^ ((ν : ℂ) - 1 - 1)) * Complex.I_mul_I
  have e2 : ((ν : ℂ) * z ^ ((ν : ℂ) - 1) * 1).im * z.re +
      ((ν : ℂ) * z ^ ((ν : ℂ) - 1) * Complex.I).im * z.im = ν * (z ^ (ν : ℂ)).im := by
    have h1 : (ν : ℂ) * z ^ ((ν : ℂ) - 1) * z = (ν : ℂ) * z ^ (ν : ℂ) := by
      rw [Complex.cpow_sub _ _ hz, Complex.cpow_one, mul_assoc, div_mul_cancel₀ _ hz]
    have h2 := congrArg Complex.im h1
    rw [Complex.im_ofReal_mul, Complex.mul_im ((ν : ℂ) * z ^ ((ν : ℂ) - 1)) z] at h2
    rw [← h2, mul_one, Complex.mul_I_im]
    ring
  have e3 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have e4 := besselProfile_equation hν (κ * ‖z‖ ^ 2)
  rw [e1, planarFactor]
  linear_combination (-4 * κ * besselProfile (ν + 1) (κ * ‖z‖ ^ 2)) * e2 +
    (4 * κ * (z ^ (ν : ℂ)).im) * e4 -
    (4 * κ ^ 2 * (z ^ (ν : ℂ)).im * besselProfile (ν + 2) (κ * ‖z‖ ^ 2)) * e3

private theorem frame_apply (i j : Fin 3) : (frame i : Point) j = if j = i then 1 else 0 := by
  change (EuclideanSpace.basisFun (Fin 3) ℝ i : Point) j = _
  rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- The eigenvalue equation of the separated solution. -/
theorem laplacian_separated (hν : 0 ≤ ν) {ζ : ℝ} {b b' : ℝ → ℂ} (hb : IsAxialFactor ζ b b')
    {x : Point} (hx : planeMap x ∈ Complex.slitPlane) :
    ∑ i, fderiv ℝ (fun y => fderiv ℝ (separated ν κ b) y (frame i)) x (frame i) =
      -(((4 * κ + ζ ^ 2 : ℝ) : ℂ) * separated ν κ b x) := by
  have hs := contDiffAt_separated (κ := κ) hν hb.smooth hx
  have p0 : planeMap (frame 0) = 1 := by
    rw [planeMap_apply, planePart, frame_apply, frame_apply]
    simp
  have p1 : planeMap (frame 1) = Complex.I := by
    rw [planeMap_apply, planePart, frame_apply, frame_apply]
    simp
  have p2 : planeMap (frame 2) = 0 := by
    rw [planeMap_apply, planePart, frame_apply, frame_apply]
    simp
  have q0 : axisMap (frame 0) = 0 := (frame_apply 0 2).trans (by simp)
  have q1 : axisMap (frame 1) = 0 := (frame_apply 1 2).trans (by simp)
  have q2 : axisMap (frame 2) = 1 := (frame_apply 2 2).trans (by simp)
  have hopen (w : ℂ) : ∀ᶠ t : ℝ in 𝓝 0, planeMap x + t * w ∈ Complex.slitPlane := by
    have h1 : Continuous fun t : ℝ => planeMap x + t * w := by fun_prop
    apply h1.continuousAt.eventually_mem
    rw [Complex.ofReal_zero, zero_mul, add_zero]
    exact Complex.isOpen_slitPlane.mem_nhds hx
  have hplanar {i : Fin 3} {w : ℂ} (hw : w.re ^ 2 + w.im ^ 2 = 1)
      (hp : planeMap (frame i) = w) (hq : axisMap (frame i) = 0) {c : ℝ}
      (hc : HasDerivAt (firstLine ν κ (planeMap x) w) c 0) :
      fderiv ℝ (fun y => fderiv ℝ (separated ν κ b) y (frame i)) x (frame i) =
        (c : ℂ) * b (axisMap x) := by
    apply second_derivative_line hs
      (g := fun t => (firstLine ν κ (planeMap x) w t : ℂ) * b (axisMap x))
    · filter_upwards [hopen w] with t ht
      have h1 : (fun s : ℝ => separated ν κ b (x + s • frame i)) = fun s : ℝ =>
          (planarFactor ν κ (planeMap x + s * w) : ℂ) * b (axisMap x) := by
        funext s
        rw [separated, map_add, map_add, map_smul, map_smul, hp, hq, smul_zero, add_zero,
          Complex.real_smul]
      rw [h1]
      exact (planar_line hν hw ht).ofReal_comp.mul_const _
    · exact hc.ofReal_comp.mul_const _
  have r0 := hplanar (w := 1) (by simp) p0 q0 (firstLine_deriv hν (by simp) hx)
  have r1 := hplanar (w := Complex.I) (by simp) p1 q1 (firstLine_deriv hν (by simp) hx)
  have r2 : fderiv ℝ (fun y => fderiv ℝ (separated ν κ b) y (frame 2)) x (frame 2) =
      (planarFactor ν κ (planeMap x) : ℂ) * -((ζ : ℂ) ^ 2 * b (axisMap x)) := by
    have hshift (t : ℝ) : HasDerivAt (fun s : ℝ => axisMap x + s) 1 t :=
      (hasDerivAt_id t).const_add _
    apply second_derivative_line hs
      (g := fun t => (planarFactor ν κ (planeMap x) : ℂ) * b' (axisMap x + t))
    · refine .of_forall fun t => ?_
      have h1 : (fun s : ℝ => separated ν κ b (x + s • frame 2)) = fun s : ℝ =>
          (planarFactor ν κ (planeMap x) : ℂ) * b (axisMap x + s) := by
        funext s
        rw [separated, map_add, map_add, map_smul, map_smul, p2, q2, smul_zero, add_zero,
          smul_eq_mul, mul_one]
      rw [h1]
      have h2 := (hb.deriv_first (axisMap x + t)).scomp t (hshift t)
      rw [one_smul] at h2
      exact h2.const_mul _
    · have h2 := (hb.deriv_second (axisMap x + 0)).scomp (0 : ℝ) (hshift 0)
      rw [one_smul, add_zero] at h2
      exact h2.const_mul _
  rw [Fin.sum_univ_three, r0, r1, r2, ← add_mul, ← Complex.ofReal_add]
  have h1 := planar_cancellation (κ := κ) hν hx
  have h2 : (planeMap x).re * (1 : ℂ).re + (planeMap x).im * (1 : ℂ).im = (planeMap x).re := by
    simp
  have h3 : (planeMap x).re * Complex.I.re + (planeMap x).im * Complex.I.im =
      (planeMap x).im := by simp
  rw [h2, h3, h1, separated]
  push_cast
  ring

/-- Polynomial growth of the separated solution and of its gradient. -/
theorem growth_separated (hν : 1 ≤ ν) (hκ : 0 ≤ κ) {ζ : ℝ} {b b' : ℝ → ℂ}
    (hb : IsAxialFactor ζ b b') : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      (∀ x, ‖separated ν κ b x‖ ≤ C * (1 + ‖x‖) ^ N) ∧
      ∀ x, planeMap x ∈ Complex.slitPlane →
        ‖fderiv ℝ (separated ν κ b) x‖ ≤ C * (1 + ‖x‖) ^ N := by
  have hν0 : 0 ≤ ν := zero_le_one.trans hν
  obtain ⟨K, hK, hbK⟩ := hb.bounded
  let c0 : ℝ := |besselProfile ν 0|
  let c1 : ℝ := |besselProfile (ν + 1) 0|
  let p : ℝ := 1 + ‖planeMap‖
  let N : ℕ := ⌈ν⌉₊
  have hp : 1 ≤ p := le_add_of_nonneg_right (norm_nonneg _)
  have hY (x : Point) : 1 ≤ p * (1 + ‖x‖) :=
    one_le_mul_of_one_le_of_one_le hp (le_add_of_nonneg_right (norm_nonneg _))
  have hz (x : Point) : ‖planeMap x‖ ≤ p * (1 + ‖x‖) := by
    have h1 := planeMap.le_opNorm x
    have h2 := norm_nonneg planeMap
    have h3 := norm_nonneg x
    simp only [p]
    nlinarith
  have hpow {μ : ℝ} (hμ : 0 ≤ μ) (hμν : μ ≤ ν) (x : Point) :
      ‖planeMap x‖ ^ μ ≤ (p * (1 + ‖x‖)) ^ N := by
    refine (Real.rpow_le_rpow (norm_nonneg _) (hz x) hμ).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (hY x) (hμν.trans (Nat.le_ceil ν))
  have hB0 (x : Point) : |besselProfile ν (κ * ‖planeMap x‖ ^ 2)| ≤ c0 :=
    abs_besselProfile_le hν0 (by positivity)
  have hB1 (x : Point) : |besselProfile (ν + 1) (κ * ‖planeMap x‖ ^ 2)| ≤ c1 :=
    abs_besselProfile_le (by linarith) (by positivity)
  have him (x : Point) : |((planeMap x) ^ (ν : ℂ)).im| ≤ (p * (1 + ‖x‖)) ^ N := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [Complex.norm_cpow_real]
    exact hpow hν0 le_rfl x
  have hplanar (x : Point) : |planarFactor ν κ (planeMap x)| ≤ (p * (1 + ‖x‖)) ^ N * c0 := by
    rw [planarFactor, abs_mul]
    exact mul_le_mul (him x) (hB0 x) (abs_nonneg _) (by positivity)
  let D : ℝ := ν * p * c0 + 2 * κ * c1 * p
  let C : ℝ := (c0 * K + D * K + c0 * K * ‖axisMap‖) * p ^ (N + 1)
  have hstep (x : Point) : (p * (1 + ‖x‖)) ^ N ≤ (p * (1 + ‖x‖)) ^ (N + 1) :=
    pow_le_pow_right₀ (hY x) (Nat.le_succ N)
  refine ⟨C, N + 1, by positivity, fun x => ?_, fun x hx => ?_⟩
  · rw [separated, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (p * (1 + ‖x‖)) ^ N * c0 * K :=
        mul_le_mul (hplanar x) (hbK _).1 (norm_nonneg _) (by positivity)
      _ ≤ (p * (1 + ‖x‖)) ^ (N + 1) * c0 * K := by gcongr; exact hY x; exact Nat.le_succ N
      _ = c0 * K * (p ^ (N + 1) * (1 + ‖x‖) ^ (N + 1)) := by
        rw [mul_pow]
        ring
      _ ≤ (c0 * K + D * K + c0 * K * ‖axisMap‖) * (p ^ (N + 1) * (1 + ‖x‖) ^ (N + 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h1 : 0 ≤ D * K := by positivity
        have h2 : 0 ≤ c0 * K * ‖axisMap‖ := by positivity
        linarith
      _ = _ := by ring
  · have hz0 : planeMap x ≠ 0 := Complex.slitPlane_ne_zero hx
    let L1 : Point →L[ℝ] ℂ := ((ν : ℂ) * (planeMap x) ^ ((ν : ℂ) - 1)) • planeMap
    have d1 : HasFDerivAt (fun y => ((planeMap y) ^ (ν : ℂ)).im) (Complex.imCLM.comp L1) x := by
      have h1 : HasDerivAt (fun w : ℂ => w ^ (ν : ℂ))
          ((ν : ℂ) * (planeMap x) ^ ((ν : ℂ) - 1)) (planeMap x) := by
        have h2 := (hasDerivAt_id (planeMap x)).cpow_const (c := (ν : ℂ)) hx
        rwa [mul_one] at h2
      exact Complex.imCLM.hasFDerivAt.comp x (h1.comp_hasFDerivAt x planeMap.hasFDerivAt)
    let L2 : Point →L[ℝ] ℝ := (-besselProfile (ν + 1) (κ * ‖planeMap x‖ ^ 2)) •
      (κ • ((2 : ℝ) • (innerSL ℝ (planeMap x)).comp planeMap))
    have d2 : HasFDerivAt (fun y => besselProfile ν (κ * ‖planeMap y‖ ^ 2)) L2 x := by
      have h1 : HasFDerivAt (fun y => κ * ‖planeMap y‖ ^ 2)
          (κ • ((2 : ℝ) • (innerSL ℝ (planeMap x)).comp planeMap)) x := by
        have h2 := (planeMap.hasFDerivAt (x := x)).norm_sq.const_mul κ
        rwa [← ofNat_smul_eq_nsmul ℝ] at h2
      exact (hasDerivAt_besselProfile hν0 _).comp_hasFDerivAt x h1
    have d3 := Complex.ofRealCLM.hasFDerivAt.comp x (d1.mul d2)
    have d4 : HasFDerivAt (fun y => b (axisMap y))
        (axisMap.smulRight (b' (axisMap x))) x :=
      ((hb.deriv_first (axisMap x)).hasFDerivAt.comp x axisMap.hasFDerivAt).congr_fderiv (by
        ext v
        simp)
    have d5 := (d3.mul d4).fderiv
    have n1 : ‖Complex.imCLM.comp L1‖ ≤ ν * (p * (1 + ‖x‖)) ^ N * p := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [Complex.imCLM_norm, one_mul, norm_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hν0]
      have h1 : ‖(planeMap x) ^ ((ν : ℂ) - 1)‖ ≤ (p * (1 + ‖x‖)) ^ N := by
        have h2 : (ν : ℂ) - 1 = ((ν - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [h2, Complex.norm_cpow_real]
        exact hpow (by linarith) (by linarith) x
      have h3 : ‖planeMap‖ ≤ p := le_add_of_nonneg_left zero_le_one
      gcongr
    have n2 : ‖L2‖ ≤ 2 * κ * c1 * p * (p * (1 + ‖x‖)) := by
      have h1 : ‖(innerSL ℝ (planeMap x)).comp planeMap‖ ≤ p * (1 + ‖x‖) * p := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [innerSL_apply_norm]
        exact mul_le_mul (hz x) (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
          (by positivity)
      simp only [L2, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hκ, abs_two]
      calc
        _ ≤ c1 * (κ * (2 * (p * (1 + ‖x‖) * p))) := by
          gcongr
          exact hB1 x
        _ = _ := by ring
    change ‖fderiv ℝ (fun y => (planarFactor ν κ (planeMap y) : ℂ) * b (axisMap y)) x‖ ≤ _
    have d6 : fderiv ℝ (fun y => (planarFactor ν κ (planeMap y) : ℂ) * b (axisMap y)) x = _ := d5
    rw [d6]
    set Y : ℝ := p * (1 + ‖x‖) with hYdef
    have hY1 : 1 ≤ Y := hY x
    have n3 : ‖Complex.ofRealCLM.comp (((planeMap x) ^ (ν : ℂ)).im • L2 +
        besselProfile ν (κ * ‖planeMap x‖ ^ 2) • Complex.imCLM.comp L1)‖ ≤ D * Y ^ (N + 1) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [Complex.ofRealCLM_norm, one_mul]
      have m1 : ‖((planeMap x) ^ (ν : ℂ)).im • L2‖ ≤ Y ^ N * (2 * κ * c1 * p * Y) :=
        (norm_smul_le _ _).trans (mul_le_mul (him x) n2 (norm_nonneg _) (by positivity))
      have m2 : ‖besselProfile ν (κ * ‖planeMap x‖ ^ 2) • Complex.imCLM.comp L1‖ ≤
          c0 * (ν * Y ^ N * p) :=
        (norm_smul_le _ _).trans (mul_le_mul (hB0 x) n1 (norm_nonneg _) (abs_nonneg _))
      have m3 : c0 * (ν * Y ^ N * p) ≤ c0 * (ν * Y ^ (N + 1) * p) := by
        have := hstep x
        gcongr
      calc
        _ ≤ Y ^ N * (2 * κ * c1 * p * Y) + c0 * (ν * Y ^ (N + 1) * p) :=
          (norm_add_le _ _).trans (add_le_add m1 (m2.trans m3))
        _ = (ν * p * c0 + 2 * κ * c1 * p) * Y ^ (N + 1) := by ring
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have n4 : ‖axisMap.smulRight (b' (axisMap x))‖ ≤ ‖axisMap‖ * K := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_left (hbK _).2 (norm_nonneg _)
    have n5 : ‖((planarFactor ν κ (planeMap x) : ℝ) : ℂ)‖ ≤ Y ^ (N + 1) * c0 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hplanar x).trans (mul_le_mul_of_nonneg_right (hstep x) (abs_nonneg _))
    calc
      _ ≤ Y ^ (N + 1) * c0 * (‖axisMap‖ * K) + K * (D * Y ^ (N + 1)) :=
        add_le_add (mul_le_mul n5 n4 (norm_nonneg _) (by positivity))
          (mul_le_mul (hbK _).1 n3 (norm_nonneg _) hK)
      _ ≤ (c0 * K + D * K + c0 * K * ‖axisMap‖) * Y ^ (N + 1) := by
        have h1 : 0 ≤ c0 * K * Y ^ (N + 1) := by positivity
        nlinarith
      _ = _ := by
        rw [hYdef, mul_pow]
        ring

end HearingTetrahedra.Wave.LocalModel
