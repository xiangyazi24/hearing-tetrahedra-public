import HearingTetrahedra.TetraGram.Geometry
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Analytic lemmas for the cube mean Poincaré inequality

Cube geometry, the line fundamental theorem of calculus, affine scaling bounds, and the
iterated line-integral estimates used in `HearingTetrahedra.Dirichlet.CellPoincare`.
-/

noncomputable section
namespace HearingTetrahedra.Dirichlet.CellPoincare
open TetraGram MeasureTheory Set TopologicalSpace Filter
open scoped ContDiff Topology InnerProductSpace BigOperators

/-- The closed coordinate cube of side `h` with lower-left corner `a`. -/
def cube (a : Fin 3 → ℝ) (h : ℝ) : Set Point :=
  {x : Point | ∀ i : Fin 3, x i ∈ Set.Icc (a i) (a i + h)}

/-- Membership in a coordinate cube is coordinatewise inclusion in closed intervals. -/
@[simp] theorem mem_cube {a : Fin 3 → ℝ} {h : ℝ} {x : Point} :
    x ∈ cube a h ↔ ∀ i : Fin 3, x i ∈ Set.Icc (a i) (a i + h) :=
  Iff.rfl

/-- A coordinate cube is measurable. -/
theorem measurableSet_cube (a : Fin 3 → ℝ) (h : ℝ) : MeasurableSet (cube a h) := by
  have hset : cube a h = ⋂ i : Fin 3,
      (fun x : Point => x i) ⁻¹' Set.Icc (a i) (a i + h) := by
    ext x
    simp [cube]
  rw [hset]
  exact MeasurableSet.iInter fun i =>
    (by fun_prop : Continuous (fun x : Point => x i)).measurable measurableSet_Icc

/-- A coordinate cube is compact. -/
theorem isCompact_cube (a : Fin 3 → ℝ) (h : ℝ) : IsCompact (cube a h) := by
  have hprod : IsCompact (Set.pi Set.univ
      (fun i : Fin 3 => Set.Icc (a i) (a i + h))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have himg : IsCompact ((fun y : Fin 3 → ℝ => WithLp.toLp 2 y) ''
      Set.pi Set.univ (fun i : Fin 3 => Set.Icc (a i) (a i + h))) :=
    hprod.image (by fun_prop)
  convert himg using 1
  ext x
  constructor
  · intro hx
    refine ⟨WithLp.ofLp x, ?_, ?_⟩
    · intro i _
      simpa using hx i
    · rfl
  · rintro ⟨y, hy, rfl⟩
    intro i
    simpa using hy i (Set.mem_univ i)

/-- A coordinate cube is convex. -/
theorem convex_cube (a : Fin 3 → ℝ) (h : ℝ) : Convex ℝ (cube a h) := by
  intro x hx y hy u v hu hv huv i
  have hmem := convex_Icc (a i) (a i + h) (hx i) (hy i) hu hv huv
  simpa using hmem

/-- The volume of a coordinate cube of side `h ≥ 0` is `h³`. -/
theorem volume_cube (a : Fin 3 → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    (volume : Measure Point) (cube a h) = ENNReal.ofReal (h ^ 3) := by
  have hpre : (@WithLp.toLp 2 (Fin 3 → ℝ)) ⁻¹' cube a h =
      Set.pi Set.univ (fun i : Fin 3 => Set.Icc (a i) (a i + h)) := by
    ext x
    rw [Set.mem_preimage, cube, Set.mem_pi]
    constructor
    · intro hx i _
      simpa using hx i
    · intro hx i
      simpa using hx i (Set.mem_univ i)
  have hmeas := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
    (μa := (MeasureTheory.volume : Measure (Fin 3 → ℝ)))
    (μb := (MeasureTheory.volume : Measure Point))
    (measurableSet_cube a h).nullMeasurableSet
  rw [← hmeas, hpre]
  have hpi : Set.pi Set.univ (fun i : Fin 3 => Set.Icc (a i) (a i + h)) =
      Set.Icc a (fun i : Fin 3 => a i + h) := by
    ext x
    constructor
    · intro hx
      constructor
      · intro i
        exact (hx i (Set.mem_univ i)).1
      · intro i
        exact (hx i (Set.mem_univ i)).2
    · intro hx i _
      exact ⟨hx.1 i, hx.2 i⟩
  rw [hpi, Real.volume_Icc_pi]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow hh 3).symm

/-- The real volume of a coordinate cube of side `h ≥ 0` is `h³`. -/
theorem realVolume_cube (a : Fin 3 → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    (volume : Measure Point).real (cube a h) = h ^ 3 := by
  rw [measureReal_def, volume_cube a hh, ENNReal.toReal_ofReal (by positivity)]

/-- A cube of positive side has nonzero and finite volume. -/
theorem volume_cube_ne_zero (a : Fin 3 → ℝ) {h : ℝ} (hh : 0 < h) :
    (volume : Measure Point) (cube a h) ≠ 0 := by
  rw [volume_cube a hh.le]
  exact (ENNReal.ofReal_pos.mpr (pow_pos hh 3)).ne'

/-- The squared norm on `ℂ` is convex. -/
theorem convexOn_norm_sq_complex :
    ConvexOn ℝ (Set.univ : Set ℂ) (fun z : ℂ => ‖z‖ ^ 2) := by
  have hrange : (norm : ℂ → ℝ) '' (Set.univ : Set ℂ) = Set.Ici (0 : ℝ) := by
    ext t
    constructor
    · rintro ⟨z, -, rfl⟩
      exact norm_nonneg z
    · intro ht
      have ht0 : 0 ≤ t := ht
      refine ⟨(t : ℂ), Set.mem_univ _, ?_⟩
      simp [Real.norm_eq_abs, abs_of_nonneg ht0]
  have hg : ConvexOn ℝ (norm '' (Set.univ : Set ℂ)) (fun t : ℝ => t ^ 2) := by
    rw [hrange]
    exact convexOn_pow 2
  have hmono : MonotoneOn (fun t : ℝ => t ^ 2) (norm '' (Set.univ : Set ℂ)) := by
    intro a ha b hb hab
    rcases ha with ⟨za, -, rfl⟩
    rcases hb with ⟨zb, -, rfl⟩
    have hna : 0 ≤ ‖za‖ := norm_nonneg _
    have hnb : 0 ≤ ‖zb‖ := norm_nonneg _
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg hnb hna)]
  exact hg.comp (convexOn_univ_norm (E := ℂ)) hmono

/-- Jensen's inequality for the squared norm of a complex set average. -/
theorem sq_norm_setAverage_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs0 : μ s ≠ 0) (hst : μ s ≠ ⊤)
    {v : α → ℂ} (hv : IntegrableOn v s μ)
    (hv2 : IntegrableOn (fun x => ‖v x‖ ^ 2) s μ) :
    ‖⨍ x in s, v x ∂μ‖ ^ 2 ≤ ⨍ x in s, ‖v x‖ ^ 2 ∂μ := by
  have hcont : ContinuousOn (fun z : ℂ => ‖z‖ ^ 2) (Set.univ : Set ℂ) :=
    (continuous_norm.pow 2).continuousOn
  exact convexOn_norm_sq_complex.map_set_average_le hcont isClosed_univ hs0 hst
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hv hv2

/-- Jensen's inequality for the squared norm of an integral over the unit interval. -/
theorem sq_norm_intervalIntegral_le {v : ℝ → ℂ} (hv : Continuous v) :
    ‖∫ t in (0 : ℝ)..1, v t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  have hμ0 : (volume : Measure ℝ) (Set.Ioc (0 : ℝ) 1) ≠ 0 := by
    rw [Real.volume_Ioc]
    simp
  have hμtop : (volume : Measure ℝ) (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    simp
  have hvI : IntegrableOn v (Set.Ioc (0 : ℝ) 1) volume := hv.integrableOn_Ioc
  have hv2I : IntegrableOn (fun t : ℝ => ‖v t‖ ^ 2) (Set.Ioc (0 : ℝ) 1) volume :=
    (by fun_prop : Continuous (fun t : ℝ => ‖v t‖ ^ 2)).integrableOn_Ioc
  have h := convexOn_norm_sq_complex.map_set_average_le
    (f := v) (s := Set.univ) (t := Set.Ioc (0 : ℝ) 1)
    (continuous_norm.pow 2).continuousOn isClosed_univ hμ0 hμtop
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hvI hv2I
  simpa [setAverage_eq, measureReal_def, Real.volume_Ioc] using h

/-- The fundamental theorem of calculus along the line from `y` to `x`. -/
theorem line_fundamental_theorem {f : Point → ℂ} (hf : ContDiff ℝ 1 f) (x y : Point) :
    f x - f y =
      ∫ t in (0 : ℝ)..1, fderiv ℝ f (AffineMap.lineMap y x t) (x - y) := by
  let γ : ℝ → Point := AffineMap.lineMap y x
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => f (γ t)) (fderiv ℝ f (γ t) (x - y)) t := by
    intro t _
    have hf' : HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
      ((hf.contDiffAt).differentiableAt one_ne_zero).hasFDerivAt
    have hγ : HasDerivAt γ (x - y) t := AffineMap.hasDerivAt_lineMap
    simpa [γ, Function.comp_def] using hf'.comp_hasDerivAt t hγ
  have hint : IntervalIntegrable
      (fun t : ℝ => fderiv ℝ f (γ t) (x - y)) volume 0 1 := by
    have hfd : Continuous (fun z : Point => fderiv ℝ f z) :=
      hf.continuous_fderiv one_ne_zero
    have hcont : Continuous (fun t : ℝ => fderiv ℝ f (γ t) (x - y)) := by
      exact (hfd.comp AffineMap.lineMap_continuous).clm_apply continuous_const
    exact hcont.intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h0 : γ 0 = y := by simp [γ]
  have h1 : γ 1 = x := by simp [γ]
  simpa [γ, h0, h1] using h.symm

/-- Squared difference of two values is controlled by the integrated squared derivative
along the connecting segment. -/
theorem line_norm_sub_sq_le {f : Point → ℂ} (hf : ContDiff ℝ 1 f) (x y : Point) :
    ‖f x - f y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 * ∫ t in (0 : ℝ)..1,
        ‖fderiv ℝ f (AffineMap.lineMap y x t)‖ ^ 2 := by
  let v : ℝ → ℂ := fun t =>
    fderiv ℝ f (AffineMap.lineMap y x t) (x - y)
  have hv : Continuous v := by
    have hfd : Continuous (fun z : Point => fderiv ℝ f z) :=
      hf.continuous_fderiv one_ne_zero
    exact (hfd.comp AffineMap.lineMap_continuous).clm_apply continuous_const
  have hJ := sq_norm_intervalIntegral_le hv
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖v t‖ ^ 2 ≤
      ‖x - y‖ ^ 2 * ‖fderiv ℝ f (AffineMap.lineMap y x t)‖ ^ 2 := by
    intro t _
    calc
      ‖v t‖ ^ 2 ≤ (‖fderiv ℝ f (AffineMap.lineMap y x t)‖ * ‖x - y‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _)
          (ContinuousLinearMap.le_opNorm _ _) 2
      _ = ‖x - y‖ ^ 2 * ‖fderiv ℝ f (AffineMap.lineMap y x t)‖ ^ 2 := by ring
  have hintL : IntervalIntegrable (fun t : ℝ => ‖v t‖ ^ 2) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => ‖v t‖ ^ 2)).intervalIntegrable 0 1
  have hintR : IntervalIntegrable (fun t : ℝ =>
      ‖x - y‖ ^ 2 * ‖fderiv ℝ f (AffineMap.lineMap y x t)‖ ^ 2) volume 0 1 := by
    have hfd : Continuous (fun z : Point => fderiv ℝ f z) :=
      hf.continuous_fderiv one_ne_zero
    have hc : Continuous (fun t : ℝ =>
        ‖x - y‖ ^ 2 * ‖fderiv ℝ f (AffineMap.lineMap y x t)‖ ^ 2) := by
      fun_prop
    exact hc.intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
    zero_le_one hintL hintR hpt
  calc
    ‖f x - f y‖ ^ 2 = ‖∫ t in (0 : ℝ)..1, v t‖ ^ 2 := by
      rw [line_fundamental_theorem hf x y]
    _ ≤ ∫ t in (0 : ℝ)..1, ‖v t‖ ^ 2 := hJ
    _ ≤ ∫ t in (0 : ℝ)..1,
        ‖x - y‖ ^ 2 * ‖fderiv ℝ f (AffineMap.lineMap y x t)‖ ^ 2 := hmono
    _ = ‖x - y‖ ^ 2 * ∫ t in (0 : ℝ)..1,
        ‖fderiv ℝ f (AffineMap.lineMap y x t)‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul]

/-- Affine scaling bound: integrating a function along the segment from a fixed point of a
convex set into the set is bounded by the inverse volume scaling times its full integral. -/
theorem integral_affine_le {Q : Set Point} (hQcompact : IsCompact Q)
    (hQconv : Convex ℝ Q) {x : Point} (hx : x ∈ Q)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {g : Point → ℝ} (hgcont : Continuous g) (hgnonneg : ∀ z, 0 ≤ g z) :
    ∫ y in Q, g ((1 - r) • x + r • y) ≤ (r ^ 3)⁻¹ * ∫ z in Q, g z := by
  let a : Point := (1 - r) • x
  let h : Point → ℝ := Q.indicator g
  have hQmeas : MeasurableSet Q := hQcompact.measurableSet
  have hmem : ∀ y ∈ Q, a + r • y ∈ Q := by
    intro y hy
    have := hQconv hx hy (a := 1 - r) (b := r) (by linarith) hr0.le (by ring)
    simpa [a] using this
  have hseteq : ∫ y in Q, g (a + r • y) = ∫ y in Q, h (a + r • y) := by
    apply setIntegral_congr_fun hQmeas
    intro y hy
    simp [h, Set.indicator_of_mem (hmem y hy)]
  have hh : Integrable h volume := by
    simpa [h] using (integrable_indicator_iff hQmeas).2
      (hgcont.continuousOn.integrableOn_compact hQcompact)
  have hint : Integrable (fun y : Point => h (a + r • y)) volume := by
    exact (hh.comp_add_left a).comp_smul hr0.ne'
  have hle : ∫ y in Q, h (a + r • y) ≤ ∫ y, h (a + r • y) := by
    apply setIntegral_le_integral hint
    refine Filter.Eventually.of_forall fun y => ?_
    by_cases hy : a + r • y ∈ Q
    · simp [h, Set.indicator_of_mem hy, hgnonneg]
    · simp [h, Set.indicator_of_notMem hy]
  have hscale : ∫ y : Point, h (r • y) = (r ^ 3)⁻¹ * ∫ z : Point, h z := by
    have hcomp := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure Point)) h r
    have hfr : Module.finrank ℝ Point = 3 := finrank_euclideanSpace_fin
    have hr3 : 0 ≤ (r ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg hr0.le 3)
    rw [hfr] at hcomp
    simpa [hr3, abs_of_nonneg] using hcomp
  have hglobal : ∫ y : Point, h (a + r • y) = (r ^ 3)⁻¹ * ∫ z : Point, h z := by
    let b : Point := r⁻¹ • a
    have htrans : ∫ y : Point, h (a + r • y) =
        ∫ y : Point, (fun z : Point => h (r • z)) (b + y) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      simp [b, smul_add, smul_smul, hr0.ne', add_comm]
    rw [htrans]
    have hshift := integral_add_left_eq_self (μ := (volume : Measure Point))
      (fun z : Point => h (r • z)) b
    rw [hshift]
    exact hscale
  have hIntQ : ∫ z : Point, h z = ∫ z in Q, g z := by
    simpa [h] using integral_indicator (μ := (volume : Measure Point)) hQmeas (f := g)
  calc
    ∫ y in Q, g ((1 - r) • x + r • y)
        = ∫ y in Q, g (a + r • y) := by simp [a]
    _ = ∫ y in Q, h (a + r • y) := hseteq
    _ ≤ ∫ y, h (a + r • y) := hle
    _ = (r ^ 3)⁻¹ * ∫ z, h z := hglobal
    _ = (r ^ 3)⁻¹ * ∫ z in Q, g z := by rw [hIntQ]

/-- The iterated line integral over a cube is strongly measurable in the line parameter. -/
theorem stronglyMeasurable_cube_line_integral (a : Fin 3 → ℝ) (h : ℝ)
    {g : Point → ℝ} (hg : Continuous g) :
    StronglyMeasurable (fun t : ℝ =>
      ∫ x in cube a h, ∫ y in cube a h, g (AffineMap.lineMap y x t)) := by
  let Q : Set Point := cube a h
  have hjoint : StronglyMeasurable (fun p : (ℝ × Point) × Point =>
      g (AffineMap.lineMap p.2 p.1.2 p.1.1)) := by
    have hc : Continuous (fun p : (ℝ × Point) × Point =>
        g (AffineMap.lineMap p.2 p.1.2 p.1.1)) := by
      fun_prop
    exact hc.stronglyMeasurable
  have hG : StronglyMeasurable (fun p : ℝ × Point =>
      ∫ y, g (AffineMap.lineMap y p.2 p.1) ∂(volume.restrict Q)) := by
    exact StronglyMeasurable.integral_prod_right
      (f := fun p : ℝ × Point => fun y : Point =>
        g (AffineMap.lineMap y p.2 p.1)) hjoint
  have hG' : StronglyMeasurable (Function.uncurry (fun t : ℝ => fun x : Point =>
      ∫ y, g (AffineMap.lineMap y x t) ∂(volume.restrict Q))) := by
    change StronglyMeasurable (fun p : ℝ × Point =>
      ∫ y, g (AffineMap.lineMap y p.2 p.1) ∂(volume.restrict Q))
    exact hG
  have hfin : StronglyMeasurable (fun t : ℝ =>
      ∫ x, (∫ y, g (AffineMap.lineMap y x t) ∂(volume.restrict Q))
        ∂(volume.restrict Q)) := by
    exact StronglyMeasurable.integral_prod_right (ν := volume.restrict Q)
      (f := fun t : ℝ => fun x : Point =>
        ∫ y, g (AffineMap.lineMap y x t) ∂(volume.restrict Q)) hG'
  simpa [Q] using hfin

/-- The cube line integral is interval integrable on any subinterval of `[0,1]`. -/
theorem intervalIntegrable_cube_line_integral (a : Fin 3 → ℝ) (h : ℝ)
    {g : Point → ℝ} (hg : Continuous g) {c d : ℝ}
    (hcd : c ≤ d) (hc : 0 ≤ c) (hd : d ≤ 1) :
    IntervalIntegrable (fun t : ℝ =>
      ∫ x in cube a h, ∫ y in cube a h, g (AffineMap.lineMap y x t)) volume c d := by
  let Q : Set Point := cube a h
  let V : ℝ := (volume : Measure Point).real Q
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
  obtain ⟨C, hC⟩ := (isCompact_cube a h).exists_bound_of_continuousOn hg.continuousOn
  let C' : ℝ := max C 0
  have hC' : ∀ z ∈ Q, ‖g z‖ ≤ C' := fun z hz => le_trans (hC z hz) (le_max_left C 0)
  have hC'nonneg : 0 ≤ C' := le_max_right C 0
  have hVnonneg : 0 ≤ V := measureReal_nonneg
  have hFsm : StronglyMeasurable (fun t : ℝ =>
      ∫ x in Q, ∫ y in Q, g (AffineMap.lineMap y x t)) := by
    simpa [Q] using stronglyMeasurable_cube_line_integral a h hg
  have hbound : ∀ t ∈ Set.Ioc c d,
      ‖∫ x in Q, ∫ y in Q, g (AffineMap.lineMap y x t)‖ ≤ C' * V * V := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hc ht.1.le
    have ht1 : t ≤ 1 := le_trans ht.2 hd
    have hinner : ∀ x ∈ Q, ‖∫ y in Q, g (AffineMap.lineMap y x t)‖ ≤ C' * V := by
      intro x hx
      apply norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Q)
        ((isCompact_cube a h).measure_lt_top)
      intro y hy
      have hline : AffineMap.lineMap y x t ∈ Q := by
        have hx' : x ∈ cube a h := by simpa [Q] using hx
        have hy' : y ∈ cube a h := by simpa [Q] using hy
        have := (convex_iff_add_mem.mp (convex_cube a h)) hy' hx'
          (a := 1 - t) (b := t) (by linarith) ht0 (by ring)
        simpa [Q, AffineMap.lineMap_apply_module] using this
      exact hC' _ hline
    calc
      ‖∫ x in Q, ∫ y in Q, g (AffineMap.lineMap y x t)‖
          ≤ (C' * V) * V := by
            apply norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Q)
              ((isCompact_cube a h).measure_lt_top)
            exact hinner
      _ = C' * V * V := by ring
  have hFasm : AEStronglyMeasurable (fun t : ℝ =>
      ∫ x in cube a h, ∫ y in cube a h, g (AffineMap.lineMap y x t))
      (volume.restrict (Set.Ioc c d)) :=
    hFsm.aestronglyMeasurable
  refine ⟨hFasm, HasFiniteIntegral.of_bounded (C := C' * V * V) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hbound t ht

/-- Integrability over a compact set of a continuous parameter integral over `[0,1]`. -/
theorem integrableOn_compact_intervalIntegral
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {K : Set X} (hK : IsCompact K) {g : X → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) :
    IntegrableOn (fun x : X => ∫ t in (0 : ℝ)..1, g x t) K μ := by
  let J : Set ℝ := Set.Ioc (0 : ℝ) 1
  have hJmeas : MeasurableSet J := measurableSet_Ioc
  have : IsFiniteMeasure (μ.restrict K) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top
  have hsmJ : StronglyMeasurable (fun x : X => ∫ t, g x t ∂(volume.restrict J)) := by
    have hcont : Continuous (fun p : X × ℝ => g p.1 p.2) := hg
    exact StronglyMeasurable.integral_prod_right (ν := volume.restrict J)
      (f := fun x : X => fun t : ℝ => g x t) hcont.stronglyMeasurable
  have hsm : StronglyMeasurable (fun x : X => ∫ t in (0 : ℝ)..1, g x t) := by
    have heq : (fun x : X => ∫ t in (0 : ℝ)..1, g x t) =
        fun x : X => ∫ t, g x t ∂(volume.restrict J) := by
      funext x
      rw [intervalIntegral.integral_of_le zero_le_one]
    rw [heq]
    exact hsmJ
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
    |>.exists_bound_of_continuousOn (hg.continuousOn.mono (Set.subset_univ _))
  let C' : ℝ := max C 0
  have hC' : ∀ p ∈ K ×ˢ Set.Icc (0 : ℝ) 1, ‖g p.1 p.2‖ ≤ C' :=
    fun p hp => le_trans (hC p hp) (le_max_left C 0)
  have hbound : ∀ x ∈ K, ‖∫ t in (0 : ℝ)..1, g x t‖ ≤ C' := by
    intro x hx
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hmeas : (volume : Measure ℝ) J < ⊤ := by
      rw [Real.volume_Ioc]
      simp
    have hle := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ)) (s := J)
      (f := fun t : ℝ => g x t) hmeas (fun t ht => by
        have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, ht.2⟩
        exact hC' (x, t) ⟨hx, htI⟩)
    have hJreal : (volume : Measure ℝ).real J = 1 := by
      simp [J, measureReal_def, Real.volume_Ioc]
    simpa [hJreal] using hle
  refine ⟨hsm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C') ?_⟩
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact hbound x hx

/-- Fubini symmetry for continuous functions on a product of cubes. -/
theorem integral_integral_cube_swap (a : Fin 3 → ℝ) (h : ℝ)
    {f : Point → Point → ℝ} (hf : Continuous (Function.uncurry f)) :
    ∫ x in cube a h, ∫ y in cube a h, f x y =
      ∫ y in cube a h, ∫ x in cube a h, f x y := by
  let Q : Set Point := cube a h
  have hK : IsCompact Q := isCompact_cube a h
  have hcont : ContinuousOn (Function.uncurry f) (Q ×ˢ Q) :=
    hf.continuousOn.mono (Set.subset_univ _)
  have hint : IntegrableOn (Function.uncurry f) (Q ×ˢ Q) (volume.prod volume) :=
    hcont.integrableOn_compact (hK.prod hK)
  rw [IntegrableOn] at hint
  rw [← Measure.prod_restrict Q Q] at hint
  have hswap := integral_integral_swap (μ := (volume.restrict Q))
    (ν := (volume.restrict Q)) hint
  simpa [Q] using hswap

/-- An antiderivative of `(1 - t)⁻³` on `[0, 1/2]`. -/
theorem integral_one_sub_cube_inv :
    ∫ t in (0 : ℝ)..(1 / 2), ((1 - t) ^ 3)⁻¹ = 3 / 2 := by
  let F : ℝ → ℝ := fun t => (1 / 2) * (1 - t) ^ (-2 : ℤ)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt F ((1 - t) ^ 3)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    have hne : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
    have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id' (x := t)).const_sub (1 : ℝ)
    have hzpow : HasDerivAt (fun u : ℝ => u ^ (-2 : ℤ))
        (((-2 : ℤ) : ℝ) * (1 - t) ^ ((-2 : ℤ) - 1)) (1 - t) :=
      hasDerivAt_zpow (-2) (1 - t) (Or.inl hne)
    have hcomp := hzpow.comp t hlin
    have hcm : HasDerivAt F
        ((1 / 2 : ℝ) * ((((-2 : ℤ) : ℝ) * (1 - t) ^ ((-2 : ℤ) - 1)) * (-1))) t := by
      simpa only [Function.comp_apply, F] using hcomp.const_mul (1 / 2)
    have hder : (1 / 2 : ℝ) * ((((-2 : ℤ) : ℝ) * (1 - t) ^ ((-2 : ℤ) - 1)) * (-1)) =
        ((1 - t) ^ 3)⁻¹ := by
      have h3 : ((-2 : ℤ) - 1) = -3 := by norm_num
      rw [h3]
      have hz : (1 - t : ℝ) ^ (-3 : ℤ) = ((1 - t) ^ 3)⁻¹ := by
        rw [zpow_neg, zpow_ofNat]
      rw [hz]
      have hc : ((-2 : ℤ) : ℝ) = -2 := by norm_num
      rw [hc]
      ring
    rwa [hder] at hcm
  have hint : IntervalIntegrable (fun t : ℝ => ((1 - t) ^ 3)⁻¹) volume 0 (1 / 2) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    exact ((by fun_prop : Continuous (fun t : ℝ => (1 - t) ^ 3)).continuousOn).inv₀
      (fun t ht => pow_ne_zero 3 (by linarith [ht.2]))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h0 : F 0 = 1 / 2 := by simp [F]
  have h1 : F (1 / 2) = 2 := by
    simp [F]
    norm_num [zpow_neg]
  rw [h, h1, h0]
  norm_num

/-- An antiderivative of `t⁻³` on `[1/2, 1]`. -/
theorem integral_cube_inv_half :
    ∫ t in (1 / 2 : ℝ)..1, (t ^ 3)⁻¹ = 3 / 2 := by
  let F : ℝ → ℝ := fun t => (-1 / 2) * t ^ (-2 : ℤ)
  have hderiv : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt F ((t ^ 3)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
    have hne : t ≠ 0 := by linarith [ht.1]
    have hzpow : HasDerivAt (fun u : ℝ => u ^ (-2 : ℤ))
        (((-2 : ℤ) : ℝ) * t ^ ((-2 : ℤ) - 1)) t :=
      hasDerivAt_zpow (-2) t (Or.inl hne)
    have hcm : HasDerivAt F
        ((-1 / 2 : ℝ) * ((((-2 : ℤ) : ℝ) * t ^ ((-2 : ℤ) - 1)))) t := by
      simpa only [F] using hzpow.const_mul (-1 / 2)
    have hder : (-1 / 2 : ℝ) * ((((-2 : ℤ) : ℝ) * t ^ ((-2 : ℤ) - 1))) =
        (t ^ 3)⁻¹ := by
      have h3 : ((-2 : ℤ) - 1) = -3 := by norm_num
      rw [h3]
      have hz : (t : ℝ) ^ (-3 : ℤ) = (t ^ 3)⁻¹ := by
        rw [zpow_neg, zpow_ofNat]
      rw [hz]
      have hc : ((-2 : ℤ) : ℝ) = -2 := by norm_num
      rw [hc]
      ring
    rwa [hder] at hcm
  have hint : IntervalIntegrable (fun t : ℝ => (t ^ 3)⁻¹) volume (1 / 2) 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    exact ((by fun_prop : Continuous (fun t : ℝ => t ^ 3)).continuousOn).inv₀
      (fun t ht => pow_ne_zero 3 (by linarith [ht.1]))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h0 : F (1 / 2) = -2 := by
    simp [F]
    norm_num [zpow_neg]
  have h1 : F 1 = -1 / 2 := by simp [F]
  rw [h, h1, h0]
  norm_num

/-- Integrability over a cube of an integral over a second variable. -/
theorem integrableOn_cube_integral_of_continuous (a : Fin 3 → ℝ) (h : ℝ)
    {p : Point → Point → ℝ} (hp : Continuous (Function.uncurry p)) :
    IntegrableOn (fun x : Point => ∫ y in cube a h, p x y) (cube a h) volume := by
  let Q : Set Point := cube a h
  let V : ℝ := (volume : Measure Point).real Q
  have hK : IsCompact Q := isCompact_cube a h
  have : IsFiniteMeasure (volume.restrict Q) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top
  have hsm : StronglyMeasurable (fun x : Point => ∫ y in cube a h, p x y) := by
    have hsmJ : StronglyMeasurable (fun x : Point => ∫ y, p x y ∂(volume.restrict Q)) := by
      exact StronglyMeasurable.integral_prod_right (ν := volume.restrict Q)
        (f := fun x y : Point => p x y) hp.stronglyMeasurable
    simpa [Q] using hsmJ
  obtain ⟨C, hC⟩ := (hK.prod hK).exists_bound_of_continuousOn
    (hp.continuousOn.mono (Set.subset_univ _))
  let C' : ℝ := max C 0
  have hC' : ∀ z ∈ Q ×ˢ Q, ‖p z.1 z.2‖ ≤ C' :=
    fun z hz => le_trans (hC z hz) (le_max_left C 0)
  have hbound : ∀ x ∈ Q, ‖∫ y in Q, p x y‖ ≤ C' * V := by
    intro x hx
    apply norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Q)
      (hK.measure_lt_top)
      (f := fun y : Point => p x y)
    intro y hy
    exact hC' (x, y) ⟨hx, hy⟩
  refine ⟨hsm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C' * V) ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_cube a h)] with x hx
  exact hbound x hx

/-- Integrability over a cube of the inner line integral. -/
theorem integrableOn_cube_line_inner (a : Fin 3 → ℝ) (h : ℝ)
    {g : Point → ℝ} (hg : Continuous g) (t : ℝ) :
    IntegrableOn (fun x : Point =>
      ∫ y in cube a h, g (AffineMap.lineMap y x t)) (cube a h) volume := by
  apply integrableOn_cube_integral_of_continuous a h
  have hcont : Continuous (Function.uncurry (fun x y : Point =>
      g (AffineMap.lineMap y x t))) := by
    fun_prop
  exact hcont

/-- First half of the double-average gradient bound. -/
theorem cube_line_triple_integral_left (a : Fin 3 → ℝ) (h : ℝ)
    {g : Point → ℝ} (hg : Continuous g) (hgnonneg : ∀ z, 0 ≤ g z) :
    ∫ t in (0 : ℝ)..(1 / 2), ∫ x in cube a h, ∫ y in cube a h,
        g (AffineMap.lineMap y x t) ≤
      (3 / 2 : ℝ) * ((volume : Measure Point).real (cube a h)) *
        ∫ z in cube a h, g z := by
  let Q : Set Point := cube a h
  let V : ℝ := (volume : Measure Point).real Q
  let G : ℝ := ∫ z in Q, g z
  have hinner : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      ∫ x in Q, ∫ y in Q, g (AffineMap.lineMap y x t) ≤
        V * ((1 - t) ^ 3)⁻¹ * G := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hr0 : 0 < 1 - t := by linarith [ht.2]
    have hr1 : 1 - t ≤ 1 := by linarith [ht.2]
    have hpoint : ∀ x ∈ Q, ∫ y in Q, g (AffineMap.lineMap y x t) ≤
        ((1 - t) ^ 3)⁻¹ * G := by
      intro x hx
      have haff := integral_affine_le (Q := Q) (isCompact_cube a h) (convex_cube a h)
        (x := x) hx (r := 1 - t) hr0 hr1 hg hgnonneg
      have hform : ∀ y : Point,
          (1 - (1 - t)) • x + (1 - t) • y = AffineMap.lineMap y x t := by
        intro y
        rw [AffineMap.lineMap_apply_module]
        simp only [sub_sub_cancel]
        exact add_comm _ _
      simp_rw [hform] at haff
      exact haff
    have hint_x := integrableOn_cube_line_inner a h hg t
    have hconst : IntegrableOn (fun _ : Point => ((1 - t) ^ 3)⁻¹ * G) Q volume :=
      integrableOn_const (μ := volume) (s := Q) (C := ((1 - t) ^ 3)⁻¹ * G)
        (by simpa [Q] using (isCompact_cube a h).measure_lt_top.ne)
    have hmono := setIntegral_mono_on (μ := volume) (s := Q)
      (f := fun x : Point => ∫ y in Q, g (AffineMap.lineMap y x t))
      (g := fun _ : Point => ((1 - t) ^ 3)⁻¹ * G)
      hint_x hconst (measurableSet_cube a h) hpoint
    calc
      ∫ x in Q, ∫ y in Q, g (AffineMap.lineMap y x t)
          ≤ ∫ x in Q, (((1 - t) ^ 3)⁻¹ * G) := hmono
      _ = V * (((1 - t) ^ 3)⁻¹ * G) := by
        rw [setIntegral_const]
        simp [V, smul_eq_mul]
      _ = V * ((1 - t) ^ 3)⁻¹ * G := by ring
  let F : ℝ → ℝ := fun t => ∫ x in Q, ∫ y in Q, g (AffineMap.lineMap y x t)
  let Cfun : ℝ → ℝ := fun t => V * ((1 - t) ^ 3)⁻¹ * G
  have hFint : IntervalIntegrable F volume 0 (1 / 2) := by
    simpa [F, Q] using intervalIntegrable_cube_line_integral a h hg
      (c := 0) (d := 1 / 2) (by norm_num) (le_refl 0) (by norm_num)
  have hCint : IntervalIntegrable Cfun volume 0 (1 / 2) := by
    have hbase : ContinuousOn (fun t : ℝ => (1 - t) ^ 3) (Set.Icc (0 : ℝ) (1 / 2)) := by
      fun_prop
    have hne : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), (1 - t) ^ 3 ≠ 0 := by
      intro t ht
      exact pow_ne_zero 3 (by linarith [ht.2])
    have hinv := hbase.inv₀ hne
    exact ((continuousOn_const.mul hinv).mul continuousOn_const).intervalIntegrable_of_Icc
      (by norm_num)
  have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1 / 2)
    (by norm_num) hFint hCint (fun t ht => hinner t ht)
  have hCval : ∫ t in (0 : ℝ)..(1 / 2), Cfun t = V * G * (3 / 2) := by
    have hfac : ∫ t in (0 : ℝ)..(1 / 2), Cfun t =
        V * G * ∫ t in (0 : ℝ)..(1 / 2), ((1 - t) ^ 3)⁻¹ := by
      have hEq : Cfun = fun t : ℝ => (V * G) * ((1 - t) ^ 3)⁻¹ := by
        funext t
        simp [Cfun]
        ring
      rw [hEq, intervalIntegral.integral_const_mul]
    rw [hfac, integral_one_sub_cube_inv]
  calc
    ∫ t in (0 : ℝ)..(1 / 2), ∫ x in cube a h, ∫ y in cube a h,
        g (AffineMap.lineMap y x t)
        = ∫ t in (0 : ℝ)..(1 / 2), F t := rfl
    _ ≤ ∫ t in (0 : ℝ)..(1 / 2), Cfun t := hmono
    _ = V * G * (3 / 2) := hCval
    _ = (3 / 2 : ℝ) * V * G := by ring

/-- Second half of the double-average gradient bound. -/
theorem cube_line_triple_integral_right (a : Fin 3 → ℝ) (h : ℝ)
    {g : Point → ℝ} (hg : Continuous g) (hgnonneg : ∀ z, 0 ≤ g z) :
    ∫ t in (1 / 2 : ℝ)..1, ∫ x in cube a h, ∫ y in cube a h,
        g (AffineMap.lineMap y x t) ≤
      (3 / 2 : ℝ) * ((volume : Measure Point).real (cube a h)) *
        ∫ z in cube a h, g z := by
  let Q : Set Point := cube a h
  let V : ℝ := (volume : Measure Point).real Q
  let G : ℝ := ∫ z in Q, g z
  have hinner : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
      ∫ x in Q, ∫ y in Q, g (AffineMap.lineMap y x t) ≤
        V * (t ^ 3)⁻¹ * G := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : t ≤ 1 := ht.2
    have hswap : ∫ x in Q, ∫ y in Q, g (AffineMap.lineMap y x t) =
        ∫ y in Q, ∫ x in Q, g (AffineMap.lineMap y x t) := by
      have hcont : Continuous (Function.uncurry (fun x y : Point =>
          g (AffineMap.lineMap y x t))) := by
        fun_prop
      simpa [Q] using integral_integral_cube_swap a h hcont
    have hpoint : ∀ y ∈ Q, ∫ x in Q, g (AffineMap.lineMap y x t) ≤
        (t ^ 3)⁻¹ * G := by
      intro y hy
      have haff := integral_affine_le (Q := Q) (isCompact_cube a h) (convex_cube a h)
        (x := y) hy (r := t) ht0 ht1 hg hgnonneg
      have hform : ∀ x : Point,
          (1 - t) • y + t • x = AffineMap.lineMap y x t := by
        intro x
        rw [AffineMap.lineMap_apply_module]
      simp_rw [hform] at haff
      exact haff
    have hint_y : IntegrableOn (fun y : Point =>
        ∫ x in Q, g (AffineMap.lineMap y x t)) Q volume := by
      apply integrableOn_cube_integral_of_continuous a h
      have hcont : Continuous (Function.uncurry (fun y x : Point =>
          g (AffineMap.lineMap y x t))) := by
        fun_prop
      exact hcont
    have hconst : IntegrableOn (fun _ : Point => (t ^ 3)⁻¹ * G) Q volume :=
      integrableOn_const (μ := volume) (s := Q) (C := (t ^ 3)⁻¹ * G)
        (by simpa [Q] using (isCompact_cube a h).measure_lt_top.ne)
    have hmono := setIntegral_mono_on (μ := volume) (s := Q)
      (f := fun y : Point => ∫ x in Q, g (AffineMap.lineMap y x t))
      (g := fun _ : Point => (t ^ 3)⁻¹ * G)
      hint_y hconst (measurableSet_cube a h) hpoint
    rw [hswap]
    calc
      ∫ y in Q, ∫ x in Q, g (AffineMap.lineMap y x t)
          ≤ ∫ y in Q, ((t ^ 3)⁻¹ * G) := hmono
      _ = V * ((t ^ 3)⁻¹ * G) := by
        rw [setIntegral_const]
        simp [V, smul_eq_mul]
      _ = V * (t ^ 3)⁻¹ * G := by ring
  let F : ℝ → ℝ := fun t => ∫ x in Q, ∫ y in Q, g (AffineMap.lineMap y x t)
  let Cfun : ℝ → ℝ := fun t => V * (t ^ 3)⁻¹ * G
  have hFint : IntervalIntegrable F volume (1 / 2) 1 := by
    simpa [F, Q] using intervalIntegrable_cube_line_integral a h hg
      (c := 1 / 2) (d := 1) (by norm_num) (by norm_num) (le_refl 1)
  have hCint : IntervalIntegrable Cfun volume (1 / 2) 1 := by
    have hbase : ContinuousOn (fun t : ℝ => t ^ 3) (Set.Icc (1 / 2 : ℝ) 1) := by
      fun_prop
    have hne : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, t ^ 3 ≠ 0 := by
      intro t ht
      exact pow_ne_zero 3 (by linarith [ht.1])
    have hinv := hbase.inv₀ hne
    exact ((continuousOn_const.mul hinv).mul continuousOn_const).intervalIntegrable_of_Icc
      (by norm_num)
  have hmono := intervalIntegral.integral_mono_on (a := (1 / 2 : ℝ)) (b := 1)
    (by norm_num) hFint hCint (fun t ht => hinner t ht)
  have hCval : ∫ t in (1 / 2 : ℝ)..1, Cfun t = V * G * (3 / 2) := by
    have hfac : ∫ t in (1 / 2 : ℝ)..1, Cfun t =
        V * G * ∫ t in (1 / 2 : ℝ)..1, (t ^ 3)⁻¹ := by
      have hEq : Cfun = fun t : ℝ => (V * G) * (t ^ 3)⁻¹ := by
        funext t
        simp [Cfun]
        ring
      rw [hEq, intervalIntegral.integral_const_mul]
    rw [hfac, integral_cube_inv_half]
  calc
    ∫ t in (1 / 2 : ℝ)..1, ∫ x in cube a h, ∫ y in cube a h,
        g (AffineMap.lineMap y x t)
        = ∫ t in (1 / 2 : ℝ)..1, F t := rfl
    _ ≤ ∫ t in (1 / 2 : ℝ)..1, Cfun t := hmono
    _ = V * G * (3 / 2) := hCval
    _ = (3 / 2 : ℝ) * V * G := by ring

/-- The full parameter integral of the squared gradient along cube segments. -/
theorem cube_line_triple_integral_le (a : Fin 3 → ℝ) (h : ℝ)
    {g : Point → ℝ} (hg : Continuous g) (hgnonneg : ∀ z, 0 ≤ g z) :
    ∫ t in (0 : ℝ)..1, ∫ x in cube a h, ∫ y in cube a h,
        g (AffineMap.lineMap y x t) ≤
      3 * ((volume : Measure Point).real (cube a h)) * ∫ z in cube a h, g z := by
  let Q : Set Point := cube a h
  let V : ℝ := (volume : Measure Point).real Q
  let G : ℝ := ∫ z in Q, g z
  let F : ℝ → ℝ := fun t => ∫ x in Q, ∫ y in Q, g (AffineMap.lineMap y x t)
  have hL : IntervalIntegrable F volume 0 (1 / 2) := by
    simpa [F, Q] using intervalIntegrable_cube_line_integral a h hg
      (c := 0) (d := 1 / 2) (by norm_num) (le_refl 0) (by norm_num)
  have hR : IntervalIntegrable F volume (1 / 2) 1 := by
    simpa [F, Q] using intervalIntegrable_cube_line_integral a h hg
      (c := 1 / 2) (d := 1) (by norm_num) (by norm_num) (le_refl 1)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hL hR
  have hleft := cube_line_triple_integral_left a h hg hgnonneg
  have hright := cube_line_triple_integral_right a h hg hgnonneg
  calc
    ∫ t in (0 : ℝ)..1, ∫ x in cube a h, ∫ y in cube a h,
        g (AffineMap.lineMap y x t)
        = (∫ t in (0 : ℝ)..(1 / 2), F t) + ∫ t in (1 / 2 : ℝ)..1, F t :=
          hsplit.symm
    _ ≤ (3 / 2 : ℝ) * V * G + (3 / 2 : ℝ) * V * G := by
          exact add_le_add hleft hright
    _ = 3 * V * G := by ring

end HearingTetrahedra.Dirichlet.CellPoincare
