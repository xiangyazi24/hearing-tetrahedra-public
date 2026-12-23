import HearingTetrahedra.Dirichlet.CellPoincare.AffineIntegral

/-!
# Cube mean Poincaré inequality

A local mean-zero Poincaré estimate on coordinate cubes in three-dimensional Euclidean space.
For a smooth complex function on a cube of side `h`, the squared `L²` distance to its cube
average is bounded by `9 h²` times the squared `L²` norm of the gradient (equivalently, the
`L²` distance is bounded by `3 h` times the gradient norm).
-/

noncomputable section
namespace HearingTetrahedra.Dirichlet.CellPoincare
open TetraGram MeasureTheory Set TopologicalSpace Filter
open scoped ContDiff Topology InnerProductSpace BigOperators

/-- Fubini reordering of a continuous integrand over two cubes and the unit interval. -/
theorem cube_interval_integral_swap (a : Fin 3 → ℝ) (h : ℝ)
    {H : Point → Point → ℝ → ℝ}
    (hH : Continuous (fun p : (Point × Point) × ℝ => H p.1.1 p.1.2 p.2)) :
    ∫ x in cube a h, ∫ y in cube a h, ∫ t in (0 : ℝ)..1, H x y t =
      ∫ t in (0 : ℝ)..1, ∫ x in cube a h, ∫ y in cube a h, H x y t := by
  let Q : Set Point := cube a h
  let J : Set ℝ := Set.Ioc (0 : ℝ) 1
  let μQ : Measure Point := volume.restrict Q
  let μQQ : Measure (Point × Point) := μQ.prod μQ
  let μJ : Measure ℝ := volume.restrict J
  let K : (Point × Point) → ℝ → ℝ := fun z t => H z.1 z.2 t
  have hQmeas : MeasurableSet Q := measurableSet_cube a h
  have hQfinite : IsFiniteMeasure μQ := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (isCompact_cube a h).measure_lt_top
  have hJfinite : IsFiniteMeasure μJ := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    simp
  have hKcont : Continuous (Function.uncurry K) := hH
  have hKint : Integrable (Function.uncurry K) (μQQ.prod μJ) := by
    obtain ⟨C, hC⟩ := (((isCompact_cube a h).prod (isCompact_cube a h)).prod
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))).exists_bound_of_continuousOn
      hH.continuousOn
    let C' : ℝ := max C 0
    have hbound : ∀ p ∈ (Q ×ˢ Q) ×ˢ J, ‖Function.uncurry K p‖ ≤ C' := by
      intro p hp
      refine le_trans (hC p ?_) (le_max_left C 0)
      rcases hp with ⟨hp1, hp2⟩
      exact ⟨by simpa [Q] using hp1, ⟨le_of_lt hp2.1, hp2.2⟩⟩
    have hμ3 : μQQ.prod μJ = (volume : Measure ((Point × Point) × ℝ)).restrict
        ((Q ×ˢ Q) ×ˢ J) := by
      simp only [μQQ, μQ, μJ, Measure.volume_eq_prod (Point × Point) ℝ,
        Measure.volume_eq_prod Point Point, Measure.prod_restrict]
    refine ⟨hKcont.stronglyMeasurable.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := C') ?_⟩
    rw [hμ3]
    filter_upwards [ae_restrict_mem ((hQmeas.prod hQmeas).prod measurableSet_Ioc)] with p hp
    exact hbound p hp
  have hslice : ∀ᵐ t ∂μJ, Integrable (fun z : Point × Point => K z t) μQQ :=
    hKint.swap.prod_right_ae
  have hleft : ∫ x in cube a h, ∫ y in cube a h, ∫ t in (0 : ℝ)..1, H x y t =
      ∫ p : (Point × Point) × ℝ, Function.uncurry K p ∂(μQQ.prod μJ) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    change ∫ x, ∫ y, ∫ t, H x y t ∂μJ ∂μQ ∂μQ =
      ∫ p : (Point × Point) × ℝ, Function.uncurry K p ∂(μQQ.prod μJ)
    rw [integral_prod (Function.uncurry K) hKint]
    change ∫ x, ∫ y, ∫ t, H x y t ∂μJ ∂μQ ∂μQ =
      ∫ z : Point × Point, ∫ t, K z t ∂μJ ∂μQQ
    have hG : Integrable (fun z : Point × Point => ∫ t, K z t ∂μJ) μQQ :=
      hKint.integral_prod_left
    rw [integral_prod (fun z : Point × Point => ∫ t, K z t ∂μJ) hG]
  have hright : ∫ t in (0 : ℝ)..1, ∫ x in cube a h, ∫ y in cube a h, H x y t =
      ∫ p : (Point × Point) × ℝ, Function.uncurry K p ∂(μQQ.prod μJ) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    calc
      ∫ t, ∫ x, ∫ y, H x y t ∂μQ ∂μQ ∂μJ
          = ∫ t, ∫ z : Point × Point, K z t ∂μQQ ∂μJ := by
            apply integral_congr_ae
            filter_upwards [hslice] with t ht
            exact (integral_prod (f := fun z : Point × Point => K z t) ht).symm
      _ = ∫ z : Point × Point, ∫ t, K z t ∂μJ ∂μQQ :=
            (integral_integral_swap hKint).symm
      _ = ∫ p : (Point × Point) × ℝ, Function.uncurry K p ∂(μQQ.prod μJ) :=
            (integral_prod (Function.uncurry K) hKint).symm
  exact hleft.trans hright.symm

/-- The squared diameter of a cube of side `h` is at most `3 h²`. -/
theorem norm_sub_sq_le_cube {a : Fin 3 → ℝ} {h : ℝ} {x y : Point}
    (hx : x ∈ cube a h) (hy : y ∈ cube a h) :
    ‖x - y‖ ^ 2 ≤ 3 * h ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hcoord : ∀ i : Fin 3, (x - y) i ^ 2 ≤ h ^ 2 := by
    intro i
    have hx' := hx i
    have hy' := hy i
    have habs : |x i - y i| ≤ h := by
      rw [abs_le]
      constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]
    have := pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa [PiLp.sub_apply, sq_abs] using this
  calc
    ∑ i : Fin 3, (x - y) i ^ 2 ≤ ∑ _i : Fin 3, h ^ 2 :=
      Finset.sum_le_sum fun i _ => hcoord i
    _ = 3 * h ^ 2 := by simp [Finset.sum_const]

/-- Variance bound by the double integral of pairwise differences. -/
theorem variance_le_double_integral (a : Fin 3 → ℝ) {h : ℝ} (hh : 0 < h)
    {f : Point → ℂ} (hf : Continuous f) :
    ∫ x in cube a h, ‖f x - ⨍ y in cube a h, f y‖ ^ 2 ≤
      ((volume : Measure Point).real (cube a h))⁻¹ *
        ∫ x in cube a h, ∫ y in cube a h, ‖f x - f y‖ ^ 2 := by
  let Q : Set Point := cube a h
  let V : ℝ := (volume : Measure Point).real Q
  let m : ℂ := ⨍ y in Q, f y
  have hVeq : V = h ^ 3 := by simp [V, Q, realVolume_cube a hh.le]
  have hVpos : 0 < V := by rw [hVeq]; positivity
  have hVne : V ≠ 0 := ne_of_gt hVpos
  have hvolQ : (volume : Measure Point) Q ≠ 0 := volume_cube_ne_zero a hh
  have hvolQtop : (volume : Measure Point) Q ≠ ⊤ := (isCompact_cube a h).measure_lt_top.ne
  have hQmeas : MeasurableSet Q := measurableSet_cube a h
  have hfI : IntegrableOn f Q volume :=
    hf.continuousOn.integrableOn_compact (isCompact_cube a h)
  have hmean : ∀ x : Point, ⨍ y in Q, (f x - f y) = f x - m := by
    intro x
    have hfx : IntegrableOn (fun _ : Point => f x) Q volume :=
      integrableOn_const (μ := volume) (s := Q) (C := f x)
        (by simpa [Q] using (isCompact_cube a h).measure_lt_top.ne)
    have h1 : ∫ y in Q, (f x - f y) = (volume : Measure Point).real Q • f x - ∫ y in Q, f y := by
      rw [integral_sub hfx hfI, integral_const, measureReal_restrict_apply_univ]
    have hVne' : (volume : Measure Point).real Q ≠ 0 := by simpa [V, Q] using hVne
    have hm : m = ((volume : Measure Point).real Q)⁻¹ • ∫ y in Q, f y := by
      dsimp [m]
      rw [setAverage_eq]
      simp [Complex.real_smul]
    rw [setAverage_eq, h1, hm]
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hVne', one_smul]
  have hjensen : ∀ x ∈ Q, ‖f x - m‖ ^ 2 ≤ ⨍ y in Q, ‖f x - f y‖ ^ 2 := by
    intro x _
    have hfx : IntegrableOn (fun _ : Point => f x) Q volume :=
      integrableOn_const (μ := volume) (s := Q) (C := f x)
        (by simpa [Q] using (isCompact_cube a h).measure_lt_top.ne)
    have hv : IntegrableOn (fun y : Point => f x - f y) Q volume := hfx.sub hfI
    have hnorm : IntegrableOn (fun y : Point => ‖f x - f y‖ ^ 2) Q volume := by
      have hc : Continuous (fun y : Point => ‖f x - f y‖ ^ 2) := by
        fun_prop
      exact hc.continuousOn.integrableOn_compact (isCompact_cube a h)
    have hJ := sq_norm_setAverage_le (μ := volume) (s := Q) hvolQ hvolQtop hv hnorm
    rwa [hmean x] at hJ
  have hleftint : IntegrableOn (fun x : Point => ‖f x - m‖ ^ 2) Q volume := by
    have hc : Continuous (fun x : Point => ‖f x - m‖ ^ 2) := by fun_prop
    exact hc.continuousOn.integrableOn_compact (isCompact_cube a h)
  have hinnerInt : IntegrableOn (fun x : Point => ∫ y in Q, ‖f x - f y‖ ^ 2) Q volume := by
    apply integrableOn_cube_integral_of_continuous a h
    have hc : Continuous (Function.uncurry (fun x y : Point => ‖f x - f y‖ ^ 2)) := by
      fun_prop
    exact hc
  have havg_eq : ∀ x : Point, ⨍ y in Q, ‖f x - f y‖ ^ 2 =
      V⁻¹ * ∫ y in Q, ‖f x - f y‖ ^ 2 := by
    intro x
    rw [setAverage_eq]
    simp [V, smul_eq_mul]
  have hrightint : IntegrableOn (fun x : Point => ⨍ y in Q, ‖f x - f y‖ ^ 2) Q volume :=
    IntegrableOn.congr_fun (hinnerInt.const_mul V⁻¹)
      (fun x _ => (havg_eq x).symm) hQmeas
  have hmono := setIntegral_mono_on (μ := volume) (s := Q)
    (f := fun x : Point => ‖f x - m‖ ^ 2)
    (g := fun x : Point => ⨍ y in Q, ‖f x - f y‖ ^ 2)
    hleftint hrightint hQmeas hjensen
  have hR : ∫ x in Q, ⨍ y in Q, ‖f x - f y‖ ^ 2 =
      V⁻¹ * ∫ x in Q, ∫ y in Q, ‖f x - f y‖ ^ 2 := by
    have heq : (fun x : Point => ⨍ y in Q, ‖f x - f y‖ ^ 2) =
        fun x : Point => V⁻¹ * ∫ y in Q, ‖f x - f y‖ ^ 2 := funext havg_eq
    rw [heq, integral_const_mul]
  calc
    ∫ x in cube a h, ‖f x - ⨍ y in cube a h, f y‖ ^ 2
        = ∫ x in Q, ‖f x - m‖ ^ 2 := rfl
    _ ≤ ∫ x in Q, ⨍ y in Q, ‖f x - f y‖ ^ 2 := hmono
    _ = V⁻¹ * ∫ x in Q, ∫ y in Q, ‖f x - f y‖ ^ 2 := hR

/-- Mean-zero Poincaré inequality on a coordinate cube with constant `3 h`. -/
theorem integral_cube_sub_setAverage_sq_le (a : Fin 3 → ℝ) {h : ℝ} (hh : 0 < h)
    {f : Point → ℂ} (hf : ContDiff ℝ 1 f) :
    ∫ x in cube a h, ‖f x - ⨍ y in cube a h, f y‖ ^ 2 ≤
      9 * h ^ 2 * ∫ x in cube a h, ‖fderiv ℝ f x‖ ^ 2 := by
  let Q : Set Point := cube a h
  let V : ℝ := (volume : Measure Point).real Q
  let G : ℝ := ∫ z in Q, ‖fderiv ℝ f z‖ ^ 2
  have hVeq : V = h ^ 3 := by simp [V, Q, realVolume_cube a hh.le]
  have hVpos : 0 < V := by rw [hVeq]; positivity
  have hVne : V ≠ 0 := ne_of_gt hVpos
  have hfd : Continuous (fun z : Point => fderiv ℝ f z) := hf.continuous_fderiv one_ne_zero
  have hHcont : Continuous (fun p : (Point × Point) × ℝ =>
      ‖fderiv ℝ f (AffineMap.lineMap p.1.2 p.1.1 p.2)‖ ^ 2) := by
    have hline : Continuous (fun p : (Point × Point) × ℝ =>
        AffineMap.lineMap p.1.2 p.1.1 p.2) := by fun_prop
    exact (hfd.comp hline).norm.pow 2
  have hpoint : ∀ z ∈ cube a h ×ˢ cube a h,
      ‖f z.1 - f z.2‖ ^ 2 ≤
        3 * h ^ 2 * ∫ t in (0 : ℝ)..1,
          ‖fderiv ℝ f (AffineMap.lineMap z.2 z.1 t)‖ ^ 2 := by
    intro z hz
    have h1 := line_norm_sub_sq_le hf z.1 z.2
    have h2 := norm_sub_sq_le_cube hz.1 hz.2
    have hI : 0 ≤ ∫ t in (0 : ℝ)..1,
        ‖fderiv ℝ f (AffineMap.lineMap z.2 z.1 t)‖ ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one (fun t => sq_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hI)
  have hPint : IntegrableOn (fun z : Point × Point => ‖f z.1 - f z.2‖ ^ 2)
      (cube a h ×ˢ cube a h) (volume.prod volume) := by
    have hc : Continuous (fun z : Point × Point => ‖f z.1 - f z.2‖ ^ 2) := by
      fun_prop
    exact hc.continuousOn.integrableOn_compact
      ((isCompact_cube a h).prod (isCompact_cube a h))
  have hRint : IntegrableOn (fun z : Point × Point => ∫ t in (0 : ℝ)..1,
      ‖fderiv ℝ f (AffineMap.lineMap z.2 z.1 t)‖ ^ 2)
      (cube a h ×ˢ cube a h) (volume.prod volume) :=
    integrableOn_compact_intervalIntegral (μ := (volume : Measure (Point × Point)))
      (K := cube a h ×ˢ cube a h) ((isCompact_cube a h).prod (isCompact_cube a h)) hHcont
  have hmonoProd := setIntegral_mono_on (μ := (volume.prod volume))
    (s := cube a h ×ˢ cube a h)
    (f := fun z : Point × Point => ‖f z.1 - f z.2‖ ^ 2)
    (g := fun z : Point × Point => 3 * h ^ 2 * ∫ t in (0 : ℝ)..1,
      ‖fderiv ℝ f (AffineMap.lineMap z.2 z.1 t)‖ ^ 2)
    hPint (hRint.const_mul (3 * h ^ 2))
    ((measurableSet_cube a h).prod (measurableSet_cube a h)) hpoint
  have hPprod : ∫ z in cube a h ×ˢ cube a h, ‖f z.1 - f z.2‖ ^ 2
      ∂(volume.prod volume) =
      ∫ x in cube a h, ∫ y in cube a h, ‖f x - f y‖ ^ 2 :=
    setIntegral_prod (fun z : Point × Point => ‖f z.1 - f z.2‖ ^ 2) hPint
  have hRprod : ∫ z in cube a h ×ˢ cube a h,
      (3 * h ^ 2 * ∫ t in (0 : ℝ)..1,
        ‖fderiv ℝ f (AffineMap.lineMap z.2 z.1 t)‖ ^ 2) ∂(volume.prod volume) =
      3 * h ^ 2 * ∫ t in (0 : ℝ)..1, ∫ x in cube a h, ∫ y in cube a h,
        ‖fderiv ℝ f (AffineMap.lineMap y x t)‖ ^ 2 := by
    rw [integral_const_mul]
    congr 1
    rw [setIntegral_prod (fun z : Point × Point => ∫ t in (0 : ℝ)..1,
      ‖fderiv ℝ f (AffineMap.lineMap z.2 z.1 t)‖ ^ 2) hRint]
    exact cube_interval_integral_swap a h hHcont
  have htriple := cube_line_triple_integral_le a h
    (g := fun z : Point => ‖fderiv ℝ f z‖ ^ 2)
    ((hfd.norm.pow 2)) (fun z => sq_nonneg _)
  have hD : ∫ x in Q, ∫ y in Q, ‖f x - f y‖ ^ 2 ≤ 9 * h ^ 2 * V * G := by
    calc
      ∫ x in Q, ∫ y in Q, ‖f x - f y‖ ^ 2
          = ∫ z in Q ×ˢ Q, ‖f z.1 - f z.2‖ ^ 2 ∂(volume.prod volume) :=
            hPprod.symm
      _ ≤ ∫ z in Q ×ˢ Q, (3 * h ^ 2 * ∫ t in (0 : ℝ)..1,
            ‖fderiv ℝ f (AffineMap.lineMap z.2 z.1 t)‖ ^ 2) ∂(volume.prod volume) :=
            hmonoProd
      _ = 3 * h ^ 2 * ∫ t in (0 : ℝ)..1, ∫ x in Q, ∫ y in Q,
            ‖fderiv ℝ f (AffineMap.lineMap y x t)‖ ^ 2 := hRprod
      _ ≤ 3 * h ^ 2 * (3 * V * G) :=
            mul_le_mul_of_nonneg_left htriple (by positivity)
      _ = 9 * h ^ 2 * V * G := by ring
  have hv := variance_le_double_integral a hh hf.continuous
  calc
    ∫ x in cube a h, ‖f x - ⨍ y in cube a h, f y‖ ^ 2
        = ∫ x in Q, ‖f x - ⨍ y in Q, f y‖ ^ 2 := rfl
    _ ≤ V⁻¹ * ∫ x in Q, ∫ y in Q, ‖f x - f y‖ ^ 2 := hv
    _ ≤ V⁻¹ * (9 * h ^ 2 * V * G) :=
          mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr hVpos.le)
    _ = 9 * h ^ 2 * ∫ x in cube a h, ‖fderiv ℝ f x‖ ^ 2 := by
          change V⁻¹ * (9 * h ^ 2 * V * G) = 9 * h ^ 2 * G
          field_simp [hVne]

end HearingTetrahedra.Dirichlet.CellPoincare
