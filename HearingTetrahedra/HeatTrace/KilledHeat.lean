import HearingTetrahedra.HeatTrace.Averaging
import HearingTetrahedra.HeatTrace.StrongLimit
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The free heat operator compressed to an open set

The closure of the smooth compactly supported tests of an open set `U` in ambient L² is the space
of square-integrable functions that vanish almost everywhere outside `U`. The orthogonal
projection onto it is multiplication by the indicator of `U`. The killed heat operator at time `s`
is free heat flow for time `s` followed by this projection. It is a self-adjoint contraction, and
its loss form increases when the time step is halved.
-/

noncomputable section
namespace HearingTetrahedra.HeatTrace

open TetraGram hiding volume
open MeasureTheory Dirichlet Filter TopologicalSpace
open scoped ENNReal Topology Distributions ContDiff

/-- A complex test function represents its class in ambient L². -/
theorem testLp_coeFn {U : Opens Point} (f : 𝓓(U, ℂ)) :
    (testLp U f : Point → ℂ) =ᵐ[volume] f :=
  MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)

/-- The class of an indicator function vanishes outside its set. -/
theorem ae_zero_of_mem_physical {U : Opens Point} {f : Ambient ℂ}
    (hf : f ∈ (testLp (V := ℂ) U).range.topologicalClosure) :
    ∀ᵐ x ∂(volume : Measure Point), x ∉ U → f x = 0 := by
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.mp hf
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hz : ∀ᵐ x ∂(volume : Measure Point), ∀ n, x ∉ U → g n x = 0 := by
    rw [ae_all_iff]
    intro n
    obtain ⟨φ, hφ⟩ := hg n
    rw [← hφ]
    filter_upwards [testLp_coeFn φ] with x hx hxU
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport fun h => hxU (φ.tsupport_subset h)
  filter_upwards [hns, hz] with x h1 h2 hxU
  refine tendsto_nhds_unique h1 ?_
  simp only [h2 _ hxU]
  exact tendsto_const_nhds

/-- A square-integrable function vanishing outside `U` and orthogonal to all tests is zero. -/
theorem eq_zero_of_inner_test_eq_zero {U : Opens Point} {f : Ambient ℂ}
    (h0 : ∀ᵐ x ∂(volume : Measure Point), x ∉ U → f x = 0)
    (h : ∀ φ : 𝓓(U, ℂ), inner ℂ (testLp U φ) f = 0) : f = 0 := by
  have hU : ∀ᵐ x ∂(volume : Measure Point), x ∈ (U : Set Point) → f x = 0 := by
    apply U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact ((Lp.memLp f).locallyIntegrable one_le_two).locallyIntegrableOn _
    · intro g hg hgc hgU
      let φ : 𝓓(U, ℂ) := ⟨fun x => (g x : ℂ), Complex.ofRealCLM.contDiff.comp hg,
        hgc.comp_left (g := Complex.ofReal) Complex.ofReal_zero,
        (closure_mono fun x hx => by
          intro h
          exact hx (by simp [h])).trans hgU⟩
      have h1 := h φ
      rw [L2.inner_def] at h1
      rw [← h1]
      apply integral_congr_ae
      filter_upwards [testLp_coeFn φ] with x hx
      rw [hx, RCLike.inner_apply']
      change g x • f x = starRingEnd ℂ (g x : ℂ) * f x
      rw [Complex.conj_ofReal, Complex.real_smul]
  apply Lp.ext
  filter_upwards [h0, hU, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure Point))]
    with x h1 h2 h3
  rw [h3, Pi.zero_apply]
  by_cases hx : x ∈ U
  · exact h2 hx
  · exact h1 hx

/-- Physical L² consists of the square-integrable functions vanishing outside `U`. -/
theorem mem_physical_iff {U : Opens Point} {f : Ambient ℂ} :
    f ∈ (testLp (V := ℂ) U).range.topologicalClosure ↔
      ∀ᵐ x ∂(volume : Measure Point), x ∉ U → f x = 0 := by
  refine ⟨ae_zero_of_mem_physical, fun h0 => ?_⟩
  let K := (testLp (V := ℂ) U).range.topologicalClosure
  have hz : f - K.starProjection f = 0 := by
    apply eq_zero_of_inner_test_eq_zero (U := U)
    · filter_upwards [h0, ae_zero_of_mem_physical (K.starProjection_apply_mem f),
        Lp.coeFn_sub f (K.starProjection f)] with x h1 h2 h3 hx
      rw [h3, Pi.sub_apply, h1 hx, h2 hx, sub_zero]
    · intro φ
      exact (K.sub_starProjection_mem_orthogonal f) _
        ((testLp (V := ℂ) U).range.le_topologicalClosure (LinearMap.mem_range_self _ φ))
  rw [sub_eq_zero.mp hz]
  exact K.starProjection_apply_mem f

/-- The orthogonal projection of ambient L² onto physical L². -/
def restrictTo (U : Opens Point) : Ambient ℂ →L[ℂ] Physical U :=
  (testLp (V := ℂ) U).range.topologicalClosure.orthogonalProjectionOnto

/-- Pairing a restriction with a physical function is pairing the original function. -/
theorem restrictTo_inner_left (U : Opens Point) (f : Ambient ℂ) (v : Physical U) :
    inner ℂ (restrictTo U f) v = inner ℂ f (v : Ambient ℂ) :=
  (testLp (V := ℂ) U).range.topologicalClosure.inner_orthogonalProjectionOnto_eq_of_mem_right v f

/-- Restriction does not increase the norm. -/
theorem norm_restrictTo_le (U : Opens Point) (f : Ambient ℂ) : ‖restrictTo U f‖ ≤ ‖f‖ :=
  (testLp (V := ℂ) U).range.topologicalClosure.norm_orthogonalProjectionOnto_apply_le f

/-- Restriction fixes physical functions. -/
theorem restrictTo_coe (U : Opens Point) (u : Physical U) : restrictTo U (u : Ambient ℂ) = u :=
  (testLp (V := ℂ) U).range.topologicalClosure.orthogonalProjectionOnto_mem_subspace_eq_self u

/-- The projection onto physical L² is multiplication by the indicator of the open set. -/
theorem restrictTo_coeFn (U : Opens Point) (f : Ambient ℂ) :
    (restrictTo U f : Point → ℂ) =ᵐ[volume] (U : Set Point).indicator f := by
  let K := (testLp (V := ℂ) U).range.topologicalClosure
  have hm : MemLp ((U : Set Point).indicator f) 2 (volume : Measure Point) :=
    (Lp.memLp f).indicator U.isOpen.measurableSet
  have hin : hm.toLp ∈ K := by
    rw [mem_physical_iff]
    filter_upwards [hm.coeFn_toLp] with x hx hxU
    rw [hx]
    exact Set.indicator_of_notMem hxU _
  have he : K.starProjection f = hm.toLp := by
    apply K.eq_starProjection_of_mem_of_inner_eq_zero hin
    intro w hw
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [mem_physical_iff.mp hw, hm.coeFn_toLp, Lp.coeFn_sub f hm.toLp] with x h1 h2 h3
    rw [h3, Pi.sub_apply, h2, Pi.zero_apply]
    by_cases hx : x ∈ (U : Set Point)
    · rw [Set.indicator_of_mem hx, sub_self, inner_zero_left]
    · rw [h1 hx, inner_zero_right]
  change (K.starProjection f : Point → ℂ) =ᵐ[volume] _
  rw [he]
  exact hm.coeFn_toLp

/-- Free heat flow for time `s` followed by restriction to `U`. -/
def killedHeat (U : Opens Point) (s : ℝ) (hs : 0 < s) : Physical U →L[ℂ] Physical U :=
  (restrictTo U).comp ((freeHeat s hs).comp (testLp (V := ℂ) U).range.topologicalClosure.subtypeL)

/-- Restricting the increment of the free flow of a physical function gives its killed
increment. -/
theorem restrictTo_freeHeat_sub (U : Opens Point) {s : ℝ} (hs : 0 < s) (p : Physical U) :
    restrictTo U (freeHeat s hs (p : Ambient ℂ) - (p : Ambient ℂ)) = killedHeat U s hs p - p :=
  (map_sub (restrictTo U) _ _).trans
    (congrArg (fun z => killedHeat U s hs p - z) (restrictTo_coe U p))

/-- The killed heat operator is represented by the averaging integral on `U`. -/
theorem killedHeat_coeFn (U : Opens Point) {s : ℝ} (hs : 0 < s) (u : Physical U) :
    (killedHeat U s hs u : Point → ℂ) =ᵐ[volume]
      (U : Set Point).indicator (average (gaussian s) u) := by
  have h1 := restrictTo_coeFn U (freeHeat s hs u)
  have h2 : (freeHeat s hs u : Point → ℂ) =ᵐ[volume] average (gaussian s) u :=
    averaging_coeFn (isAveragingDensity_gaussian hs) u
  refine h1.trans ?_
  filter_upwards [h2] with x hx
  by_cases hxU : x ∈ (U : Set Point)
  · rw [Set.indicator_of_mem hxU, Set.indicator_of_mem hxU, hx]
  · rw [Set.indicator_of_notMem hxU, Set.indicator_of_notMem hxU]

/-- Pairing the killed heat operator with a physical function is pairing the free one. -/
theorem killedHeat_inner_left (U : Opens Point) {s : ℝ} (hs : 0 < s) (u v : Physical U) :
    inner ℂ (killedHeat U s hs u) v = inner ℂ (freeHeat s hs u) (v : Ambient ℂ) :=
  restrictTo_inner_left U (freeHeat s hs u) v

/-- The killed heat operator is symmetric. -/
theorem killedHeat_symmetric (U : Opens Point) {s : ℝ} (hs : 0 < s) (u v : Physical U) :
    inner ℂ (killedHeat U s hs u) v = inner ℂ u (killedHeat U s hs v) := by
  rw [killedHeat_inner_left, ← inner_conj_symm u, killedHeat_inner_left, inner_conj_symm]
  exact averaging_inner_left (isAveragingDensity_gaussian hs) u v

/-- The killed heat operator applied to a function has norm at most that of the free one. -/
theorem norm_killedHeat_apply_le (U : Opens Point) {s : ℝ} (hs : 0 < s) (u : Physical U) :
    ‖killedHeat U s hs u‖ ≤ ‖freeHeat s hs (u : Ambient ℂ)‖ :=
  norm_restrictTo_le U (freeHeat s hs u)

/-- The killed heat operator is a contraction. -/
theorem norm_killedHeat_le (U : Opens Point) {s : ℝ} (hs : 0 < s) : ‖killedHeat U s hs‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  exact (norm_killedHeat_apply_le U hs u).trans
    ((freeHeat s hs).le_of_opNorm_le (norm_averaging_le (isAveragingDensity_gaussian hs)) _)

/-- The real part of the pairing of a vector with itself is its squared norm. -/
theorem re_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (inner ℂ x x).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Halving the time step increases the loss form of the killed heat operator. -/
theorem lossForm_killedHeat_le (U : Opens Point) {s : ℝ} (hs : 0 < s) (h2 : 0 < 2 * s)
    (u : Physical U) :
    lossForm (killedHeat U (2 * s) h2) (2 * s) u ≤ lossForm (killedHeat U s hs) s u := by
  have h1 : (inner ℂ (killedHeat U (2 * s) h2 u) u).re = ‖freeHeat s hs (u : Ambient ℂ)‖ ^ 2 := by
    rw [killedHeat_inner_left, ← freeHeat_freeHeat hs h2, ← re_inner_self]
    exact congrArg Complex.re (averaging_inner_left (isAveragingDensity_gaussian hs) _ _)
  have h3 : ‖killedHeat U s hs u‖ ^ 2 ≤ ‖freeHeat s hs (u : Ambient ℂ)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_killedHeat_apply_le U hs u) 2
  have h4 := @norm_sub_sq ℂ _ _ _ _ (killedHeat U s hs u) u
  have h5 := sq_nonneg ‖killedHeat U s hs u - u‖
  rw [h4] at h5
  change 0 ≤ _ - 2 * (inner ℂ (killedHeat U s hs u) u).re + _ at h5
  simp only [lossForm, inner_sub_left, Complex.sub_re, re_inner_self, h1]
  rw [div_le_div_iff₀ h2 hs]
  nlinarith

end HearingTetrahedra.HeatTrace
