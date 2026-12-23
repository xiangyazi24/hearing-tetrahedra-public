import HearingTetrahedra.CrossMoment.OUEigenDensity
import HearingTetrahedra.CrossMoment.SineDensity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Completeness of the scalar OU wedge modes

Use `x = r²/2`; the common radial measure is `gammaWeight 0`.
A mode of order `m` uses multiplication by `x^(m/2)`, **not**
polynomial density directly in the common unweighted radial space.
-/

noncomputable section
namespace HearingTetrahedra.CrossMoment.OUProductDensity
open MeasureTheory Set Filter Polynomial
open scoped ENNReal Real
open OUPolynomial

private abbrev positiveAxis := (volume : Measure ℝ).restrict (Ioi 0)

private theorem density_nonzero (m : ℝ) : ∀ᵐ x ∂positiveAxis,
    ENNReal.ofReal (x^m * Real.exp (-x)) ≠ 0 := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  exact (ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos hx m) (Real.exp_pos _))).ne'

private theorem gamma_ac (m b : ℝ) : gammaWeight m ≪ gammaWeight b := by
  exact (withDensity_absolutelyContinuous positiveAxis _).trans
    (withDensity_absolutelyContinuous' (by fun_prop) (density_nonzero b))

private theorem gamma_pos (m : ℝ) : ∀ᵐ x ∂gammaWeight m, 0 < x :=
  (withDensity_absolutelyContinuous positiveAxis _).ae_le
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi)

private theorem gamma_integrable_iff (m : ℝ) (g : ℝ → ℝ) :
    Integrable g (gammaWeight m) ↔
      Integrable (fun x => g x * (x^m * Real.exp (-x))) positiveAxis := by
  unfold gammaWeight
  rw [integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (show 0 ≤ x from le_of_lt hx) _) (Real.exp_pos _).le)]

private theorem gamma_integral (m : ℝ) (g : ℝ → ℝ) :
    (∫ x, g x ∂gammaWeight m) = ∫ x, (x^m * Real.exp (-x))*g x ∂positiveAxis := by
  unfold gammaWeight
  rw [integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (show 0 ≤ x from le_of_lt hx) _) (Real.exp_pos _).le), smul_eq_mul]

/-- Cancelling the square of the half-power with the change of Gamma weight.
No value of the function at zero enters this statement. -/
theorem weighted_memLp {m a b : ℝ} (hab : m + (a+a) = b) {g : ℝ → ℝ}
    (hg : MemLp g 2 (gammaWeight b)) :
    MemLp (fun x => x^a * g x) 2 (gammaWeight m) := by
  have hm : AEStronglyMeasurable (fun x : ℝ => x^a * g x) (gammaWeight m) :=
    (show Measurable (fun x : ℝ => x^a) by fun_prop).aestronglyMeasurable.mul
      (hg.1.mono_ac (gamma_ac m b))
  apply (memLp_two_iff_integrable_sq hm).2
  apply (gamma_integrable_iff m _).2
  apply ((gamma_integrable_iff b _).1 ((memLp_two_iff_integrable_sq hg.1).1 hg)).congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  have hx' : 0 < x := hx
  have e : x^b = x^m * (x^a * x^a) := by
    rw [← hab, Real.rpow_add hx' m, Real.rpow_add hx' a a]
  rw [e]; ring

/-- Transport of the unsquared radial pairing, with opposite half-powers. -/
theorem radial_pairing (m : ℝ) (g p : ℝ → ℝ) :
    (∫ x, (x^(-(m/2)) * g x)*p x ∂gammaWeight m) =
      ∫ x, g x * (x^(m/2) * p x) ∂gammaWeight 0 := by
  rw [gamma_integral, gamma_integral]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  have e : x^m * x^(-(m/2)) = x^(m/2) := by
    rw [← Real.rpow_add (show 0 < x from hx)]
    congr 1; ring
  simp only [Real.rpow_zero,one_mul]
  linear_combination Real.exp (-x)*g x*p x*e

private theorem toLp_inner {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    inner ℝ (hu.toLp u) (hv.toLp v) = ∫ x, u x*v x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x hx hy
  rw [hx,hy]; simp [RCLike.inner_apply,mul_comm]

/-- The radial factor in the `x` variable. In `r` this differs by
one nonzero scalar `2^(m/2)` because `r²=2x`; it does not change a span. -/
def radialPart (m : ℝ) (j : ℕ) (x : ℝ) : ℝ := x^(m/2) * (eigenpoly m j).eval x

theorem radialPart_memLp {m : ℝ} (hm : -1 < m) (j : ℕ) :
    MemLp (radialPart m j) 2 (gammaWeight 0) :=
  weighted_memLp (show 0 + (m/2 + m/2) = m by ring) (polynomial_eval_memLp hm _)

/-- Each mode has its own Gamma exponent, but its annihilator is tested in the
same unweighted radial space in which the product kernel acts. -/
theorem weighted_radial_annihilator {m : ℝ} (hm : -1 < m) {g : ℝ → ℝ}
    (hg : MemLp g 2 (gammaWeight 0))
    (h : ∀ j, (∫ x, g x * radialPart m j x ∂gammaWeight 0) = 0) :
    g =ᵐ[gammaWeight 0] 0 := by
  let u : ℝ → ℝ := fun x => x^(-(m/2)) * g x
  have hu : MemLp u 2 (gammaWeight m) :=
    weighted_memLp (show m + (-(m/2) + -(m/2)) = 0 by ring) hg
  let U := hu.toLp u
  let E := fun j => gammaEvalLp m hm (eigenpoly m j)
  let K := Submodule.span ℝ (Set.range E)
  have hj (j : ℕ) : inner ℝ (E j) U = 0 := by
    calc
      _ = ∫ x, u x*(eigenpoly m j).eval x ∂gammaWeight m := by
        rw [L2.inner_def]; apply integral_congr_ae
        filter_upwards [gammaEvalLp_ae hm (eigenpoly m j),hu.coeFn_toLp] with x hx hy
        change E j x = _ at hx
        change U x = _ at hy
        rw [hx,hy]; simp [RCLike.inner_apply]
      _ = _ := (radial_pairing m g ((eigenpoly m j).eval ·)).trans (h j)
  have hsub : K ≤ (Submodule.span ℝ ({U} : Set (Lp ℝ 2 (gammaWeight m))))ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hj j)
  have hU : U ∈ Kᗮ := (K.mem_orthogonal U).2 (fun v hv =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hsub hv))
  have hbot : Kᗮ = ⊥ := (Submodule.topologicalClosure_eq_top_iff (K := K)).1 (radial_eigenpolys_dense m hm)
  have hU0 : U = 0 := by simpa [hbot] using hU
  have hu0 : u =ᵐ[gammaWeight m] 0 :=
    hu.coeFn_toLp.symm.trans ((Lp.eq_zero_iff_ae_eq_zero).1 hU0)
  filter_upwards [(gamma_ac 0 m).ae_eq hu0, gamma_pos 0] with x hx hxpos
  exact (mul_eq_zero.mp (show x^(-(m/2)) * g x = 0 from hx)).resolve_left
    (Real.rpow_pos_of_pos hxpos _).ne'

private theorem gamma_finite {m : ℝ} (hm : -1 < m) : IsFiniteMeasure (gammaWeight m) := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
  simpa using gammaWeight_exp (t:=0) hm (by norm_num)

/-- The angular base measure is ordinary length, not normalized Haar. -/
abbrev angle (θ : ℝ) : Measure ℝ := volume.restrict (Ioo 0 θ)

private theorem angle_finite (θ : ℝ) : IsFiniteMeasure (angle θ) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩

/-- Positive Dirichlet frequencies (`k=0` is the first nonzero mode). -/
def order (θ : ℝ) (k : ℕ) : ℝ := Real.pi * ((k+1:ℕ):ℝ) / θ

def angularPart (θ : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  Real.sin (Real.pi * ((k+1:ℕ):ℝ) * y / θ)

private theorem angularPart_memLp (θ : ℝ) (k : ℕ) : MemLp (angularPart θ k) 2 (angle θ) := by
  let := angle_finite θ
  apply (memLp_const (1:ℝ)).mono' (by unfold angularPart; fun_prop)
  refine ae_of_all _ (fun y => ?_)
  simpa only [angularPart,Real.norm_eq_abs] using Real.abs_sin_le_one (Real.pi*((k+1:ℕ):ℝ)*y/θ)

private theorem sections_memLp {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {F : ℝ × ℝ → ℝ} (hF : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => F (x,y)) 2 ν := by
  filter_upwards [hF.1.prodMk_left,hF.integrable_sq.prod_right_ae] with x hx hy
  exact (memLp_two_iff_integrable_sq hx).2 hy

private theorem real_integral_mul_sq_le {ν : Measure ℝ} {s g : ℝ → ℝ}
    (hs : MemLp s 2 ν) (hg : MemLp g 2 ν) :
    (∫ y, s y*g y ∂ν)^2 ≤ (∫ y, (s y)^2 ∂ν) * (∫ y, (g y)^2 ∂ν) := by
  have h := real_inner_mul_inner_self_le (hs.toLp s) (hg.toLp g)
  rw [toLp_inner hs hg,toLp_inner hs hs,toLp_inner hg hg] at h
  simpa only [pow_two] using h

/-- Project an arbitrary product L² function onto one angular test. -/
def coeff (ν : Measure ℝ) (s : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, s y * F (x,y) ∂ν

theorem coeff_memLp {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {F : ℝ × ℝ → ℝ} (hF : MemLp F 2 (μ.prod ν)) {s : ℝ → ℝ}
    (hs : MemLp s 2 ν) : MemLp (coeff ν s F) 2 μ := by
  have hprod : AEStronglyMeasurable (fun z : ℝ×ℝ => s z.2 * F z) (μ.prod ν) :=
    hs.1.comp_snd.mul hF.1
  have hc : AEStronglyMeasurable (coeff ν s F) μ := hprod.integral_prod_right'
  apply (memLp_two_iff_integrable_sq hc).2
  apply (hF.integrable_sq.integral_prod_left.const_mul (∫ y, (s y)^2 ∂ν)).mono'
    (hc.pow 2)
  filter_upwards [sections_memLp hF] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact real_integral_mul_sq_le hs hx

private theorem tensor_memLp {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {r s : ℝ → ℝ} (hr : MemLp r 2 μ) (hs : MemLp s 2 ν) :
    MemLp (fun z : ℝ×ℝ => r z.1 * s z.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq (hr.1.comp_fst.mul hs.1.comp_snd)).2
  apply (hr.integrable_sq.mul_prod hs.integrable_sq).congr
  exact ae_of_all _ (fun z => by change (r z.1)^2*(s z.2)^2 = (r z.1*s z.2)^2; ring)

private theorem coeff_pairing {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {F : ℝ×ℝ → ℝ} (hF : MemLp F 2 (μ.prod ν)) {r s : ℝ → ℝ}
    (hr : MemLp r 2 μ) (hs : MemLp s 2 ν) :
    (∫ x, coeff ν s F x * r x ∂μ) = ∫ z, F z * (r z.1*s z.2) ∂(μ.prod ν) := by
  have hI : Integrable (fun z => F z * (r z.1*s z.2)) (μ.prod ν) :=
    hF.integrable_mul (tensor_memLp hr hs)
  rw [integral_prod _ hI]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (∫ y, s y * F (x,y) ∂ν) * r x = ∫ y, F (x,y) * (r x * s y) ∂ν
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by ring)

/-- Scalar product measure after the polar change `x=r²/2`. -/
abbrev wedgeMeasure (θ : ℝ) : Measure (ℝ×ℝ) := (gammaWeight 0).prod (angle θ)

/-- One separated killed-OU mode, omitting the nonzero mode-dependent constant. -/
def mode (θ : ℝ) (k j : ℕ) (z : ℝ×ℝ) : ℝ :=
  radialPart (order θ k) j z.1 * angularPart θ k z.2

private theorem order_gt {θ : ℝ} (hθ : 0 < θ) (k : ℕ) : -1 < order θ k := by
  have : 0 < order θ k := by unfold order; positivity
  linarith

theorem mode_memLp {θ : ℝ} (hθ : 0 < θ) (k j : ℕ) :
    MemLp (mode θ k j) 2 (wedgeMeasure θ) := by
  let := gamma_finite (m:=0) (by norm_num)
  let := angle_finite θ
  exact tensor_memLp (radialPart_memLp (order_gt hθ k) j) (angularPart_memLp θ k)

/-- Countably many radial null sets are removed *before* using completeness of
all positive sine modes on one and the same angular section. -/
theorem product_annihilator {θ : ℝ} (hθ : 0 < θ) {F : ℝ×ℝ → ℝ}
    (hF : MemLp F 2 (wedgeMeasure θ))
    (orth : ∀ k j : ℕ, (∫ z, F z * mode θ k j z ∂wedgeMeasure θ) = 0) :
    F =ᵐ[wedgeMeasure θ] 0 := by
  let := gamma_finite (m:=0) (by norm_num)
  let := angle_finite θ
  have hcoeff (k : ℕ) : coeff (angle θ) (angularPart θ k) F =ᵐ[gammaWeight 0] 0 := by
    apply weighted_radial_annihilator (order_gt hθ k)
      (coeff_memLp hF (angularPart_memLp θ k))
    intro j
    exact (coeff_pairing hF (radialPart_memLp (order_gt hθ k) j) (angularPart_memLp θ k)).trans (orth k j)
  have hall : ∀ᵐ x ∂gammaWeight 0, ∀ k : ℕ, coeff (angle θ) (angularPart θ k) F x = 0 :=
    ae_all_iff.mpr hcoeff
  have hsec : ∀ᵐ x ∂gammaWeight 0, (fun y => F (x,y)) =ᵐ[angle θ] 0 := by
    filter_upwards [hall, sections_memLp hF] with x hx hs
    apply SineDensity.real_interval_sine_unique hθ _ hs
    intro k
    rw [intervalIntegral.integral_of_le hθ.le,
      ← Measure.restrict_congr_set (μ := (volume : Measure ℝ)) (Ioo_ae_eq_Ioc (a:=0) (b:=θ))]
    exact hx k
  have hsquare : (∫ z, (F z)^2 ∂wedgeMeasure θ) = 0 := by
    rw [integral_prod _ hF.integrable_sq]
    apply integral_eq_zero_of_ae
    filter_upwards [hsec] with x hx
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with y hy
    change F (x,y) = 0 at hy
    simp [hy]
  have hz := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (F z)) hF.integrable_sq).1 hsquare
  filter_upwards [hz] with z hz'
  change (F z)^2 = 0 at hz'
  change F z = 0
  exact (pow_eq_zero_iff two_ne_zero).1 hz'

/-- The corresponding vector in the common product Hilbert space. -/
def modeLp {θ : ℝ} (hθ : 0 < θ) (kj : ℕ×ℕ) : Lp ℝ 2 (wedgeMeasure θ) :=
  (mode_memLp hθ kj.1 kj.2).toLp _

theorem modes_dense {θ : ℝ} (hθ : 0 < θ) :
    (Submodule.span ℝ (Set.range (modeLp hθ))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro G hG
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  apply product_annihilator hθ (Lp.memLp G)
  intro k j
  have hv : modeLp hθ (k,j) ∈ Submodule.span ℝ (Set.range (modeLp hθ)) :=
    Submodule.subset_span (Set.mem_range_self (k,j))
  have he : inner ℝ (modeLp hθ (k,j)) G = 0 := Submodule.inner_right_of_mem_orthogonal hv hG
  rw [L2.inner_def] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [(mode_memLp hθ k j).coeFn_toLp] with z hz
  change modeLp hθ (k,j) z = mode θ k j z at hz
  rw [hz]; simp [RCLike.inner_apply]

end HearingTetrahedra.CrossMoment.OUProductDensity
