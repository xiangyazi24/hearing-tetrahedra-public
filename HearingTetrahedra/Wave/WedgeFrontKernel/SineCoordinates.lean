import HearingTetrahedra.Wave.WedgeFrontKernel.TimeDirections

/-!
# Spherical coordinates for the directions of the front kernel

The common component along the edge and the two angular components are the sines of a latitude
and of two longitudes. In these coordinates the density of the front kernel is the difference of
two angular kernels with the weight `cos θ`.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The substitution of a sine in an integral of a function that vanishes beyond the
amplitude of the sine. -/
theorem integral_sine {G : ℝ → ℂ} {c : ℝ} (hc : 0 < c) (h : ∀ x, c ≤ |x| → G x = 0) :
    ∫ x, G x = ∫ α in Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ((c * Real.cos α : ℝ) : ℂ) * G (c * Real.sin α) := by
  have hd : ∀ α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivWithinAt (fun α => c * Real.sin α) (c * Real.cos α)
        (Ioo (-(Real.pi / 2)) (Real.pi / 2)) α := fun α _ =>
    ((Real.hasDerivAt_sin α).const_mul c).hasDerivWithinAt
  have hi : InjOn (fun α => c * Real.sin α) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro a ha b hb hab
    exact Real.injOn_sin (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)
      (mul_left_cancel₀ hc.ne' hab)
  have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi G
  have h2 : ∀ x, x ∉ (fun α => c * Real.sin α) '' Ioo (-(Real.pi / 2)) (Real.pi / 2) →
      G x = 0 := by
    intro x hx
    apply h
    by_contra! hlt
    have h3 : |x / c| < 1 := by rwa [abs_div, abs_of_pos hc, div_lt_one hc]
    obtain ⟨h4, h5⟩ := abs_lt.mp h3
    refine hx ⟨Real.arcsin (x / c),
      ⟨Real.neg_pi_div_two_lt_arcsin.mpr h4, Real.arcsin_lt_pi_div_two.mpr h5⟩, ?_⟩
    beta_reduce
    rw [Real.sin_arcsin h4.le h5.le]
    field_simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h2] at h1
  rw [h1]
  refine setIntegral_congr_fun measurableSet_Ioo fun α hα => ?_
  rw [abs_of_pos (mul_pos hc (Real.cos_pos_of_mem_Ioo hα)), Complex.real_smul]

/-- The iterated form of an integral over the coordinates of a pair of directions. -/
theorem integral_triple {F : (Fin 3 → ℝ) → ℂ} (hF : Continuous F) (hc : HasCompactSupport F) :
    ∫ d, F d = ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, F ![a, b, c] := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h2 := (volume_preserving_finTwoArrow ℝ).symm
  have h3 : MeasurePreserving (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ)).symm)
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    (MeasurePreserving.id volume).prod h2
  have h4 : ∫ d, F d = ∫ w : ℝ × (Fin 2 → ℝ),
      F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm w) :=
    (h1.integral_comp (MeasurableEquiv.measurableEmbedding _) F).symm
  have h5 : ∫ w : ℝ × (Fin 2 → ℝ),
      F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm w) =
        ∫ q : ℝ × (ℝ × ℝ), F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
          (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ)).symm q)) :=
    (h3.integral_comp ((MeasurableEmbedding.id).prodMap
      (MeasurableEquiv.measurableEmbedding _)) fun w =>
        F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm w)).symm
  have h6 (q : ℝ × (ℝ × ℝ)) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
      (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ)).symm q) = ![q.1, q.2.1, q.2.2] := by
    funext i
    fin_cases i <;> rfl
  have h7 : Continuous fun q : ℝ × (ℝ × ℝ) => (![q.1, q.2.1, q.2.2] : Fin 3 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  have h8 : HasCompactSupport fun q : ℝ × (ℝ × ℝ) => F ![q.1, q.2.1, q.2.2] := by
    have h9 : Continuous fun d : Fin 3 → ℝ => (d 0, d 1, d 2) := by fun_prop
    refine HasCompactSupport.intro (hc.isCompact.image h9) fun q hq => ?_
    refine image_eq_zero_of_notMem_tsupport fun h => hq ⟨_, h, ?_⟩
    simp
  rw [h4, h5]
  simp only [h6]
  exact integral_direction (D := fun q => F ![q.1, q.2.1, q.2.2]) (hF.comp h7) h8

/-- The coordinates of a pair of directions with common latitude `θ` and longitudes `α`
and `α'`. -/
def sinePoint (θ α α' : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ, Real.cos θ * Real.sin α, Real.cos θ * Real.sin α']

/-- The regular pairs of directions for the front kernel. -/
def frontRegion (ν ψ φ : ℝ) : Set (Fin 3 → ℝ) :=
  {d | 0 < 1 - d 0 ^ 2 - d 1 ^ 2 ∧ 0 < 1 - d 0 ^ 2 - d 2 ^ 2 ∧
    RegularAzimuth ν (rayAzimuth ψ (d 0) (d 1) - rayAzimuth φ (d 0) (d 2)) ∧
    RegularAzimuth ν (rayAzimuth ψ (d 0) (d 1) + rayAzimuth φ (d 0) (d 2))}

/-- The integrand of the front kernel. -/
def frontPiece (ν ψ φ : ℝ) (b : (Fin 3 → ℝ) → ℝ) (K : ℝ) (x y : Point) (d : Fin 3 → ℝ) : ℂ :=
  wave K (frontPhase ψ φ x y d) *
    (Complex.I * ((b d * frontDensity ν ψ φ d /
      (radialCosine (d 0) (d 1) * radialCosine (d 0) (d 2)) : ℝ) : ℂ))

/-- The azimuth of a direction is continuous where its radial component is positive. -/
theorem continuousAt_rayAzimuth (ψ : ℝ) (i j : Fin 3) {d : Fin 3 → ℝ}
    (h : 0 < 1 - d i ^ 2 - d j ^ 2) :
    ContinuousAt (fun d : Fin 3 → ℝ => rayAzimuth ψ (d i) (d j)) d := by
  have h1 : ContinuousAt (fun d : Fin 3 → ℝ => radialCosine (d i) (d j)) d := by
    unfold radialCosine
    fun_prop
  have h2 : radialCosine (d i) (d j) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have h3 : ContinuousAt (fun d : Fin 3 → ℝ => d j) d := (continuous_apply j).continuousAt
  exact continuousAt_const.add ((Real.continuous_arctan.continuousAt).comp (h3.div h1 h2))

/-- The integrand of the front kernel is continuous with compact support. -/
theorem continuous_frontPiece {ν ψ φ : ℝ} {b : (Fin 3 → ℝ) → ℝ} (hb : Continuous b)
    (hs : tsupport b ⊆ frontRegion ν ψ φ) (K : ℝ) (x y : Point) :
    Continuous (frontPiece ν ψ φ b K x y) := by
  refine continuous_iff_continuousAt.mpr fun d => ?_
  by_cases hd : d ∈ tsupport b
  · obtain ⟨h1, h2, h3, h4⟩ := hs hd
    have a1 := continuousAt_rayAzimuth ψ 0 1 h1
    have a2 := continuousAt_rayAzimuth φ 0 2 h2
    have hK (t : ℝ) (ht : RegularAzimuth ν t) : ContinuousAt (angularKernel ν) t :=
      (contDiffOn_angularKernel ν).continuousOn.continuousAt
        ((isOpen_regularAzimuth ν).mem_nhds ht)
    have a3 : ContinuousAt (frontDensity ν ψ φ) d :=
      (ContinuousAt.comp (f := fun d : Fin 3 → ℝ =>
        rayAzimuth ψ (d 0) (d 1) - rayAzimuth φ (d 0) (d 2)) (hK _ h3) (a1.sub a2)).sub
        (ContinuousAt.comp (f := fun d : Fin 3 → ℝ =>
          rayAzimuth ψ (d 0) (d 1) + rayAzimuth φ (d 0) (d 2)) (hK _ h4) (a1.add a2))
    have c1 : Continuous fun d : Fin 3 → ℝ => radialCosine (d 0) (d 1) := by
      unfold radialCosine
      fun_prop
    have c2 : Continuous fun d : Fin 3 → ℝ => radialCosine (d 0) (d 2) := by
      unfold radialCosine
      fun_prop
    have c3 : Continuous (frontPhase ψ φ x y) := by
      unfold frontPhase
      fun_prop
    have h5 : radialCosine (d 0) (d 1) * radialCosine (d 0) (d 2) ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr h1).ne' (Real.sqrt_pos.mpr h2).ne'
    exact (((contDiff_wave K).continuous.comp c3).continuousAt).mul (continuousAt_const.mul
      (Complex.continuous_ofReal.continuousAt.comp
        ((hb.continuousAt.mul a3).div (c1.mul c2).continuousAt h5)))
  · have h1 : frontPiece ν ψ φ b K x y =ᶠ[𝓝 d] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hd] with y hy
      rw [frontPiece, hy]
      simp
    exact continuousAt_const.congr h1.symm

/-- The integrand of the front kernel vanishes off the support of the cutoff. -/
theorem frontPiece_eq_zero {ν ψ φ : ℝ} {b : (Fin 3 → ℝ) → ℝ} (K : ℝ) (x y : Point)
    {d : Fin 3 → ℝ} (hd : d ∉ tsupport b) : frontPiece ν ψ φ b K x y d = 0 := by
  rw [frontPiece, image_eq_zero_of_notMem_tsupport hd]
  simp

/-- The front kernel in spherical coordinates. -/
theorem integral_frontPiece {ν ψ φ : ℝ} {b : (Fin 3 → ℝ) → ℝ} (hb : Continuous b)
    (hc : HasCompactSupport b) (hs : tsupport b ⊆ frontRegion ν ψ φ) (K : ℝ) (x y : Point) :
    ∫ d, frontPiece ν ψ φ b K x y d = ∫ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ∫ α in Ioo (-(Real.pi / 2)) (Real.pi / 2), ∫ α' in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        ((Real.cos θ * (Real.cos θ * Real.cos α) * (Real.cos θ * Real.cos α') : ℝ) : ℂ) *
          frontPiece ν ψ φ b K x y (sinePoint θ α α') := by
  have hsupp : HasCompactSupport (frontPiece ν ψ φ b K x y) :=
    HasCompactSupport.intro hc.isCompact fun d hd => frontPiece_eq_zero K x y hd
  rw [integral_triple (continuous_frontPiece hb hs K x y) hsupp]
  have hz (s t u : ℝ) (h : ¬(0 < 1 - s ^ 2 - t ^ 2 ∧ 0 < 1 - s ^ 2 - u ^ 2)) :
      frontPiece ν ψ φ b K x y ![s, t, u] = 0 := by
    refine frontPiece_eq_zero K x y fun hd => h ?_
    have h1 := hs hd
    exact ⟨by simpa using h1.1, by simpa using h1.2.1⟩
  rw [integral_sine one_pos fun s hs1 => ?_]
  · refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    have hsq := Real.sin_sq_add_cos_sq θ
    have hout (t : ℝ) (ht : Real.cos θ ≤ |t|) : ¬0 < 1 - Real.sin θ ^ 2 - t ^ 2 := by
      have h1 : Real.cos θ ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ hcos.le ht 2
      linarith
    simp only [one_mul]
    rw [integral_sine hcos fun t ht => ?_, ← integral_const_mul]
    · refine setIntegral_congr_fun measurableSet_Ioo fun α _ => ?_
      rw [integral_sine hcos fun u hu => hz _ _ _ fun h => hout u hu h.2,
        ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun α' _ => ?_
      simp only [sinePoint]
      push_cast
      ring
    · have h2 (u : ℝ) : frontPiece ν ψ φ b K x y ![Real.sin θ, t, u] = 0 :=
        hz _ _ _ fun h => hout t ht h.1
      simp only [h2, integral_zero]
  · have h2 (t u : ℝ) : frontPiece ν ψ φ b K x y ![s, t, u] = 0 := by
      refine hz _ _ _ fun h => ?_
      have h3 : 1 ≤ s ^ 2 := by
        rw [← sq_abs s]
        nlinarith
      nlinarith [h.1, sq_nonneg t]
    simp only [h2, integral_zero]

/-- The radial component in spherical coordinates. -/
theorem radialCosine_sine {θ α : ℝ} (hθ : 0 < Real.cos θ) (hα : 0 < Real.cos α) :
    radialCosine (Real.sin θ) (Real.cos θ * Real.sin α) = Real.cos θ * Real.cos α := by
  have h1 : 1 - Real.sin θ ^ 2 - (Real.cos θ * Real.sin α) ^ 2 =
      (Real.cos θ * Real.cos α) ^ 2 := by
    linear_combination -Real.sin_sq_add_cos_sq θ - Real.cos θ ^ 2 * Real.sin_sq_add_cos_sq α
  rw [radialCosine, h1, Real.sqrt_sq (mul_pos hθ hα).le]

/-- The azimuth in spherical coordinates. -/
theorem rayAzimuth_sine (ψ : ℝ) {θ α : ℝ} (hθ : 0 < Real.cos θ)
    (hα : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    rayAzimuth ψ (Real.sin θ) (Real.cos θ * Real.sin α) = ψ + α := by
  have h1 := Real.cos_pos_of_mem_Ioo hα
  rw [rayAzimuth, radialCosine_sine hθ h1, mul_div_mul_left _ _ hθ.ne', ← Real.tan_eq_sin_div_cos,
    Real.arctan_tan hα.1 hα.2]

/-- The components of a point relative to a reference azimuth in polar coordinates. -/
theorem radialPart_eq (ψ : ℝ) (x : Point) :
    radialPart ψ x = ‖planePart x‖ * Real.cos (Complex.arg (planePart x) - ψ) ∧
      angularPart ψ x = ‖planePart x‖ * Real.sin (Complex.arg (planePart x) - ψ) := by
  have h1 : ‖planePart x‖ * Real.cos (Complex.arg (planePart x)) = x 0 := by
    rw [Complex.norm_mul_cos_arg]
    simp [planePart]
  have h2 : ‖planePart x‖ * Real.sin (Complex.arg (planePart x)) = x 1 := by
    rw [Complex.norm_mul_sin_arg]
    simp [planePart]
  constructor
  · rw [radialPart, Real.cos_sub]
    linear_combination -Real.cos ψ * h1 - Real.sin ψ * h2
  · rw [angularPart, Real.sin_sub]
    linear_combination Real.sin ψ * h1 - Real.cos ψ * h2

/-- The phase of the front kernel in spherical coordinates. -/
theorem frontPhase_sine (ψ φ : ℝ) (x y : Point) {θ α α' : ℝ} (hθ : 0 < Real.cos θ)
    (hα : 0 < Real.cos α) (hα' : 0 < Real.cos α') :
    frontPhase ψ φ x y (sinePoint θ α α') = Real.cos θ *
      (‖planePart x‖ * Real.cos (α - (Complex.arg (planePart x) - ψ)) +
        ‖planePart y‖ * Real.cos (α' - (Complex.arg (planePart y) - φ))) +
          (x 2 - y 2) * Real.sin θ := by
  have e0 : sinePoint θ α α' 0 = Real.sin θ := rfl
  have e1 : sinePoint θ α α' 1 = Real.cos θ * Real.sin α := rfl
  have e2 : sinePoint θ α α' 2 = Real.cos θ * Real.sin α' := rfl
  rw [frontPhase, e0, e1, e2, radialCosine_sine hθ hα, radialCosine_sine hθ hα',
    (radialPart_eq ψ x).1, (radialPart_eq ψ x).2, (radialPart_eq φ y).1, (radialPart_eq φ y).2,
    Real.cos_sub α, Real.cos_sub α']
  ring

/-- One of the two sheets of the front kernel in spherical coordinates, for a sign `σ`. -/
def frontSheet (ν ψ φ σ : ℝ) (b : (Fin 3 → ℝ) → ℝ) (K : ℝ) (x y : Point) (θ α α' : ℝ) : ℂ :=
  wave K (Real.cos θ * (‖planePart x‖ * Real.cos (α - (Complex.arg (planePart x) - ψ)) +
    ‖planePart y‖ * Real.cos (α' - (Complex.arg (planePart y) - φ))) + (x 2 - y 2) * Real.sin θ) *
      ((Real.cos θ * angularKernel ν (ψ + α - σ * (φ + α')) * b (sinePoint θ α α') : ℝ) : ℂ)

/-- The integrand of the front kernel in spherical coordinates is the difference of the two
sheets. -/
theorem frontPiece_sine {ν ψ φ : ℝ} (b : (Fin 3 → ℝ) → ℝ) (K : ℝ) (x y : Point) {θ α α' : ℝ}
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hα : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hα' : α' ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ((Real.cos θ * (Real.cos θ * Real.cos α) * (Real.cos θ * Real.cos α') : ℝ) : ℂ) *
      frontPiece ν ψ φ b K x y (sinePoint θ α α') =
        Complex.I * (frontSheet ν ψ φ 1 b K x y θ α α' - frontSheet ν ψ φ (-1) b K x y θ α α') := by
  have c0 := Real.cos_pos_of_mem_Ioo hθ
  have c1 := Real.cos_pos_of_mem_Ioo hα
  have c2 := Real.cos_pos_of_mem_Ioo hα'
  have e0 : sinePoint θ α α' 0 = Real.sin θ := rfl
  have e1 : sinePoint θ α α' 1 = Real.cos θ * Real.sin α := rfl
  have e2 : sinePoint θ α α' 2 = Real.cos θ * Real.sin α' := rfl
  have h1 : frontDensity ν ψ φ (sinePoint θ α α') =
      angularKernel ν (ψ + α - 1 * (φ + α')) - angularKernel ν (ψ + α - -1 * (φ + α')) := by
    rw [frontDensity, e0, e1, e2, rayAzimuth_sine ψ c0 hα, rayAzimuth_sine φ c0 hα']
    congr 2 <;> ring
  rw [frontPiece, frontPhase_sine ψ φ x y c0 c1 c2, h1, e0, e1, e2, radialCosine_sine c0 c1,
    radialCosine_sine c0 c2]
  have h2 : ((Real.cos θ * (Real.cos θ * Real.cos α) * (Real.cos θ * Real.cos α') : ℝ) : ℂ) *
      (((b (sinePoint θ α α') * (angularKernel ν (ψ + α - 1 * (φ + α')) -
        angularKernel ν (ψ + α - -1 * (φ + α'))) /
          (Real.cos θ * Real.cos α * (Real.cos θ * Real.cos α')) : ℝ) : ℂ)) =
      ((Real.cos θ * angularKernel ν (ψ + α - 1 * (φ + α')) * b (sinePoint θ α α') : ℝ) : ℂ) -
        ((Real.cos θ * angularKernel ν (ψ + α - -1 * (φ + α')) * b (sinePoint θ α α') : ℝ)
          : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1
    field_simp
  simp only [frontSheet]
  linear_combination (Complex.I * wave K (Real.cos θ *
    (‖planePart x‖ * Real.cos (α - (Complex.arg (planePart x) - ψ)) +
      ‖planePart y‖ * Real.cos (α' - (Complex.arg (planePart y) - φ))) +
        (x 2 - y 2) * Real.sin θ)) * h2

end HearingTetrahedra.Wave.WedgeFrontKernel
