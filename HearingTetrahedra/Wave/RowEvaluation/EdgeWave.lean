import HearingTetrahedra.Wave.RowEvaluation.ChainFront
import HearingTetrahedra.Wave.RowEvaluation.CircleRead
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The front kernel as a superposition of plane waves

The square root in the radial component of a direction is replaced by a smooth function that
agrees with it for small transverse components. Then the directions are smooth functions of the
parameters, and the front kernel of a placed wedge is a superposition of plane waves with smooth
phase and density.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A smooth function that agrees with `√(1 - t)` for small `t`. -/
def SmoothCosine (s : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ s ∧ ∀ t : ℝ, |t| < 1 / 2 → s t = Real.sqrt (1 - t)

/-- There is a smooth function that agrees with the square root. -/
theorem exists_smoothCosine : ∃ s : ℝ → ℝ, SmoothCosine s := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  refine ⟨fun t => β t * Real.sqrt (1 - t), contDiff_iff_contDiffAt.mpr fun t => ?_,
    fun t ht => ?_⟩
  · by_cases ht : t < 1
    · exact β.contDiff.contDiffAt.mul (ContDiffAt.sqrt (by fun_prop) (by linarith))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have h1 : Ioi (3 / 4 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds (by linarith [not_lt.mp ht])
      filter_upwards [h1] with v hv
      have h2 : β v = 0 := β.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact (le_of_lt hv).trans (le_abs_self v))
      rw [h2, zero_mul]
  · have h1 : β t = 1 := β.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact ht.le)
    beta_reduce
    rw [h1, one_mul]

/-- The outgoing direction with parameters `d` near the azimuth `φ`. -/
def rayOut (s : ℝ → ℝ) (φ : ℝ) (d : Dir) : Point :=
  !₂[s (d 0 ^ 2 + d 1 ^ 2) * Real.cos φ - d 1 * Real.sin φ,
    s (d 0 ^ 2 + d 1 ^ 2) * Real.sin φ + d 1 * Real.cos φ, d 0]

/-- The covector of the incoming ray with parameters `d` near the azimuth `φ`. -/
def rayIn (s : ℝ → ℝ) (φ : ℝ) (d : Dir) : Point :=
  !₂[s (d 0 ^ 2 + d 2 ^ 2) * Real.cos φ - d 2 * Real.sin φ,
    s (d 0 ^ 2 + d 2 ^ 2) * Real.sin φ + d 2 * Real.cos φ, -d 0]

/-- The outgoing direction in the coordinates of the azimuth. -/
theorem inner_rayOut (s : ℝ → ℝ) (φ : ℝ) (d : Dir) (x : Point) : ⟪rayOut s φ d, x⟫ =
    s (d 0 ^ 2 + d 1 ^ 2) * radialPart φ x + d 1 * angularPart φ x + d 0 * x 2 := by
  simp only [rayOut, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val, radialPart, angularPart]
  ring

/-- The incoming covector in the coordinates of the azimuth. -/
theorem inner_rayIn (s : ℝ → ℝ) (φ : ℝ) (d : Dir) (x : Point) : ⟪rayIn s φ d, x⟫ =
    s (d 0 ^ 2 + d 2 ^ 2) * radialPart φ x + d 2 * angularPart φ x - d 0 * x 2 := by
  simp only [rayIn, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val, radialPart, angularPart]
  ring

/-- The outgoing direction is a unit vector for small parameters. -/
theorem norm_rayOut {s : ℝ → ℝ} (hs : SmoothCosine s) (φ : ℝ) {d : Dir}
    (hd : d 0 ^ 2 + d 1 ^ 2 < 1 / 2) : ‖rayOut s φ d‖ = 1 := by
  have h0 : 0 ≤ d 0 ^ 2 + d 1 ^ 2 := by positivity
  have h1 : s (d 0 ^ 2 + d 1 ^ 2) ^ 2 = 1 - (d 0 ^ 2 + d 1 ^ 2) := by
    rw [hs.2 _ (by rwa [abs_of_nonneg h0]), Real.sq_sqrt (by linarith)]
  have h2 : ‖rayOut s φ d‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [rayOut, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    linear_combination (s (d 0 ^ 2 + d 1 ^ 2) ^ 2 + d 1 ^ 2) * Real.sin_sq_add_cos_sq φ + h1
  nlinarith [norm_nonneg (rayOut s φ d)]

/-- The directions depend smoothly on the parameters. -/
theorem contDiff_rays {s : ℝ → ℝ} (hs : SmoothCosine s) (φ : ℝ) :
    ContDiff ℝ ∞ (rayOut s φ) ∧ ContDiff ℝ ∞ (rayIn s φ) := by
  have h1 (j : Fin 3) : ContDiff ℝ ∞ fun d : Dir => s (d 0 ^ 2 + d j ^ 2) :=
    hs.1.comp (by fun_prop)
  constructor
  · refine (contDiff_piLp 2).mpr fun i => ?_
    fin_cases i
    · exact ((h1 1).mul contDiff_const).sub (by fun_prop)
    · exact ((h1 1).mul contDiff_const).add (by fun_prop)
    · exact contDiff_apply ℝ ℝ 0
  · refine (contDiff_piLp 2).mpr fun i => ?_
    fin_cases i
    · exact ((h1 2).mul contDiff_const).sub (by fun_prop)
    · exact ((h1 2).mul contDiff_const).add (by fun_prop)
    · exact (contDiff_apply ℝ ℝ 0).neg

/-- The outgoing directions of a placed wedge. -/
def edgeDir (e : Point ≃ᵃⁱ[ℝ] Point) (s : ℝ → ℝ) (φ : ℝ) (d : Dir) : Point :=
  e.linearIsometryEquiv.symm (rayOut s φ d)

/-- The part of the phase of a placed wedge that does not depend on the later position. -/
def edgeShift (e : Point ≃ᵃⁱ[ℝ] Point) (s : ℝ → ℝ) (φ : ℝ) (p : Point × Dir) : ℝ :=
  ⟪rayOut s φ p.2, e 0⟫ + ⟪rayIn s φ p.2, e p.1⟫

/-- The phase of a placed wedge. -/
theorem dirPhase_edge (e : Point ≃ᵃⁱ[ℝ] Point) (s : ℝ → ℝ) (φ : ℝ) (y z : Point) (d : Dir) :
    dirPhase (edgeDir e s φ) (edgeShift e s φ) y z d =
      ⟪rayOut s φ d, e y⟫ + ⟪rayIn s φ d, e z⟫ := by
  have h1 : e y = e.linearIsometryEquiv y + e 0 := by simpa using e.map_vadd 0 y
  have h2 : ⟪e.linearIsometryEquiv.symm (rayOut s φ d), y⟫ =
      ⟪rayOut s φ d, e.linearIsometryEquiv y⟫ := by
    rw [← e.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  rw [dirPhase, edgeDir, edgeShift, h2, h1, inner_add_right]
  ring

/-- The data of a placed wedge are smooth. -/
theorem contDiff_edge (e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ} (hs : SmoothCosine s) (φ : ℝ) :
    ContDiff ℝ ∞ (edgeDir e s φ) ∧ ContDiff ℝ ∞ (edgeShift e s φ) := by
  obtain ⟨h1, h2⟩ := contDiff_rays hs φ
  have h3 : ContDiff ℝ ∞ e := by
    have h4 : (e : Point → Point) = fun z => e.linearIsometryEquiv z + e 0 := by
      funext z
      simpa using e.map_vadd 0 z
    rw [h4]
    exact e.linearIsometryEquiv.contDiff.add contDiff_const
  exact ⟨e.linearIsometryEquiv.symm.contDiff.comp h1,
    ((h1.comp contDiff_snd).inner ℝ contDiff_const).add
      ((h2.comp contDiff_snd).inner ℝ (h3.comp contDiff_fst))⟩

/-- The directions are unit vectors for small parameters. -/
theorem norm_edgeDir (e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ} (hs : SmoothCosine s) (φ : ℝ) {d : Dir}
    (hd : d 0 ^ 2 + d 1 ^ 2 < 1 / 2) : ‖edgeDir e s φ d‖ = 1 := by
  rw [edgeDir, LinearIsometryEquiv.norm_map, norm_rayOut hs φ hd]

/-- The density of the front kernel with the cutoff `b`. -/
def edgeDensity (μ φ : ℝ) (b : Dir → ℝ) (d : Dir) : ℂ :=
  Complex.I * ((b d * frontDensity μ φ φ d /
    (radialCosine (d 0) (d 1) * radialCosine (d 0) (d 2)) : ℝ) : ℂ)

/-- The sum of two squares of small parameters is small. -/
theorem sq_add_sq_lt {d : Dir} (hd : ‖d‖ < 1 / 4) (i j : Fin 3) : d i ^ 2 + d j ^ 2 < 1 / 2 := by
  have h (i : Fin 3) : |d i| < 1 / 4 := (norm_le_pi_norm d i).trans_lt hd
  have h1 (i : Fin 3) : d i ^ 2 ≤ (1 / 4) ^ 2 := sq_le_sq' (by linarith [abs_lt.mp (h i)])
    (abs_lt.mp (h i)).2.le
  linarith [h1 i, h1 j]

/-- The smooth function is the radial component for small parameters. -/
theorem smoothCosine_eq {s : ℝ → ℝ} (hs : SmoothCosine s) {d : Dir} (hd : ‖d‖ < 1 / 4)
    (i j : Fin 3) : s (d i ^ 2 + d j ^ 2) = radialCosine (d i) (d j) := by
  rw [hs.2 _ (by rw [abs_of_nonneg (by positivity)]; exact sq_add_sq_lt hd i j), radialCosine,
    sub_sub]

/-- The front kernel of a placed wedge is a superposition of plane waves. -/
theorem frontKernel_edge (e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ} (hs : SmoothCosine s) (μ φ : ℝ)
    {b : Dir → ℝ} (hb : ∀ d, b d ≠ 0 → ‖d‖ < 1 / 4) (l : ℝ) (z : Point × Point) :
    frontKernel μ φ φ b l (e z.1) (e z.2) =
      edgeKernel (edgeDir e s φ) (edgeShift e s φ) (edgeDensity μ φ b) l z := by
  rw [frontKernel, edgeKernel, frontConst, dirWave]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  by_cases hd : b d = 0
  · simp [edgeDensity, hd]
  have h1 : frontPhase φ φ (e z.1) (e z.2) d =
      dirPhase (edgeDir e s φ) (edgeShift e s φ) z.1 z.2 d := by
    rw [dirPhase_edge, inner_rayOut, inner_rayIn, smoothCosine_eq hs (hb d hd),
      smoothCosine_eq hs (hb d hd), frontPhase]
  beta_reduce
  rw [h1, edgeDensity]

/-- The density is smooth with small support if the cutoff has small support and the frozen
angle is no pole. -/
theorem exists_edgeDensity {μ φ : ℝ} (h0 : 1 ≠ Real.cos (Real.pi * μ))
    (h1 : Real.cos (μ * (2 * φ)) ≠ Real.cos (Real.pi * μ)) : ∃ ε : ℝ, 0 < ε ∧
      ∀ b : Dir → ℝ, ContDiff ℝ ∞ b → tsupport b ⊆ Metric.ball 0 ε →
        ContDiff ℝ ∞ (edgeDensity μ φ b) ∧ tsupport (edgeDensity μ φ b) ⊆ tsupport b := by
  let g : Dir → ℝ := fun d => frontDensity μ φ φ d /
    (radialCosine (d 0) (d 1) * radialCosine (d 0) (d 2))
  have hrc (j : Fin 3) : ContDiffAt ℝ ω (fun d : Dir => radialCosine (d 0) (d j)) 0 := by
    unfold radialCosine
    exact ContDiffAt.sqrt (by fun_prop) (by simp)
  have haz (j : Fin 3) : ContDiffAt ℝ ω (fun d : Dir => rayAzimuth φ (d 0) (d j)) 0 := by
    unfold rayAzimuth
    refine contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp 0 ?_)
    exact ContDiffAt.div (by fun_prop) (hrc j) (by simp [radialCosine])
  have hz (j : Fin 3) : rayAzimuth φ ((0 : Dir) 0) ((0 : Dir) j) = φ := by simp [rayAzimuth]
  have hg : ContDiffAt ℝ ω g 0 := by
    refine ContDiffAt.div ?_ ((hrc 1).mul (hrc 2)) (by simp [radialCosine])
    unfold frontDensity angularKernel
    refine ContDiffAt.sub ?_ ?_
    · refine contDiffAt_const.div
        ((contDiffAt_const.mul ((haz 1).sub (haz 2))).cos.sub contDiffAt_const) ?_
      simp only [hz, sub_self, mul_zero, Real.cos_zero]
      exact sub_ne_zero.mpr h0
    · refine contDiffAt_const.div
        ((contDiffAt_const.mul ((haz 1).add (haz 2))).cos.sub contDiffAt_const) ?_
      simp only [hz, ← two_mul]
      exact sub_ne_zero.mpr h1
  obtain ⟨ε, hε, hball⟩ := exists_contDiffOn_ball hg
  refine ⟨ε, hε, fun b hb hbs => ⟨?_, ?_⟩⟩
  · have h2 : ContDiff ℝ ∞ fun d => b d * g d := by
      refine contDiff_iff_contDiffAt.mpr fun d => ?_
      by_cases hd : d ∈ tsupport b
      · exact hb.contDiffAt.mul (hball.contDiffAt (Metric.isOpen_ball.mem_nhds (hbs hd)))
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hd] with v hv
        simp [hv]
    have h3 : edgeDensity μ φ b = fun d => Complex.I * ((b d * g d : ℝ) : ℂ) := by
      funext d
      rw [edgeDensity, mul_div_assoc]
    rw [h3]
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h2)
  · exact closure_mono fun d hd => mem_support.mpr fun h => hd (by simp [edgeDensity, h])

end HearingTetrahedra.Wave.RowEvaluation
