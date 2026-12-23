import HearingTetrahedra.CrossMoment.OUProductDensity
import HearingTetrahedra.CrossMoment.OUEigenNonzero
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The separated radial and angular Hilbert basis

The product measure uses unnormalized angular length and gammaWeight 0,
in radial-first coordinates. The positive angular mode has integer
index k+1, while j starts at zero. -/

noncomputable section
namespace HearingTetrahedra.CrossMoment.OUProductBasis
open MeasureTheory Set Filter Polynomial OUPolynomial OUProductDensity

private def freq (θ : ℝ) (n : ℤ) : ℝ := Real.pi * (n:ℝ) / θ

private theorem cosine_cycle {θ : ℝ} (hθ : 0 < θ) (n : ℤ) :
    (∫ y in (0:ℝ)..θ, Real.cos (freq θ n*y)) = if n=0 then θ else 0 := by
  by_cases hn : n=0
  · subst n
    simp [freq]
  · have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    have hc : freq θ n ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_pos.ne' hnr) hθ.ne'
    have he : freq θ n*θ = (n:ℝ)*Real.pi := by
      unfold freq
      rw [div_mul_cancel₀ _ hθ.ne',mul_comm]
    rw [if_neg hn,intervalIntegral.integral_comp_mul_left Real.cos hc,integral_cos,he,
      Real.sin_int_mul_pi]
    simp

/-- Angular orthogonality for ordinary length; the diagonal weight is θ/2. -/
theorem angular_pair {θ : ℝ} (hθ : 0 < θ) (k l : ℕ) :
    (∫ y, angularPart θ k y * angularPart θ l y ∂OUProductDensity.angle θ) =
      if k=l then θ/2 else 0 := by
  let p : ℤ := (k:ℤ)+1
  let q : ℤ := (l:ℤ)+1
  have hk (y : ℝ) : angularPart θ k y = Real.sin (freq θ p*y) := by
    unfold angularPart
    congr 1
    dsimp only [freq,p]
    push_cast
    ring
  have hl (y : ℝ) : angularPart θ l y = Real.sin (freq θ q*y) := by
    unfold angularPart
    congr 1
    dsimp only [freq,q]
    push_cast
    ring
  have hm (y : ℝ) : freq θ (p-q)*y = freq θ p*y - freq θ q*y := by
    simp only [freq,Int.cast_sub]; ring
  have hp (y : ℝ) : freq θ (p+q)*y = freq θ p*y + freq θ q*y := by
    simp only [freq,Int.cast_add]; ring
  have hsum : p+q ≠ 0 := by dsimp [p,q]; omega
  have hc (n : ℤ) : IntervalIntegrable (fun y => Real.cos (freq θ n*y)) volume 0 θ :=
    (show Continuous (fun y => Real.cos (freq θ n*y)) by fun_prop).intervalIntegrable _ _
  have hform (y : ℝ) : angularPart θ k y * angularPart θ l y =
      (Real.cos (freq θ (p-q)*y) - Real.cos (freq θ (p+q)*y))/2 := by
    rw [hk,hl,hm,hp,Real.cos_sub,Real.cos_add]; ring
  calc
    _ = ∫ y in (0:ℝ)..θ, angularPart θ k y * angularPart θ l y := by
      rw [intervalIntegral.integral_of_le hθ.le]
      change (∫ y in Ioo (0:ℝ) θ, _) = _
      rw [Measure.restrict_congr_set (μ := (volume : Measure ℝ)) (Ioo_ae_eq_Ioc (a:=0) (b:=θ))]
    _ = ∫ y in (0:ℝ)..θ, (Real.cos (freq θ (p-q)*y) - Real.cos (freq θ (p+q)*y))/2 := by
      apply intervalIntegral.integral_congr
      exact fun y _ => hform y
    _ = _ := by
      rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (hc _) (hc _),
        cosine_cycle hθ,cosine_cycle hθ,if_neg hsum]
      by_cases he : k=l
      · have h : p-q=0 := by dsimp [p,q]; omega
        simp [h,he]
      · have h : p-q≠0 := by dsimp [p,q]; omega
        simp [h,he]

/-- Every positive angular mode has an integrable radial Gamma weight. -/
theorem order_admissible {θ : ℝ} (hθ : 0 < θ) (k : ℕ) : -1 < order θ k := by
  have h : 0 < order θ k := by unfold order; positivity
  linarith

/-- The tensor product orthogonality computation uses the two distinct
radial factors even in the off-angular case. -/
theorem mode_inner_factor {θ : ℝ} (hθ : 0 < θ) (s t : ℕ×ℕ) :
    inner ℝ (modeLp hθ s) (modeLp hθ t) =
      (∫ x, radialPart (order θ s.1) s.2 x * radialPart (order θ t.1) t.2 x ∂gammaWeight 0) *
      (∫ y, angularPart θ s.1 y * angularPart θ t.1 y ∂OUProductDensity.angle θ) := by
  let : IsFiniteMeasure (gammaWeight 0) := by
    apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
    simpa using gammaWeight_exp (m:=0) (t:=0) (by norm_num) (by norm_num)
  let : IsFiniteMeasure (OUProductDensity.angle θ) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (integral_prod_mul _ _)
  filter_upwards [(mode_memLp hθ s.1 s.2).coeFn_toLp,(mode_memLp hθ t.1 t.2).coeFn_toLp]
    with z hs ht
  change modeLp hθ s z = mode θ s.1 s.2 z at hs
  change modeLp hθ t z = mode θ t.1 t.2 z at ht
  rw [hs,ht]
  simp only [mode,RCLike.inner_apply,conj_trivial]
  ring

/-- Removing both half powers changes gammaWeight 0 to gammaWeight m. -/
theorem radial_equal_order {m : ℝ} (hm : -1 < m) (i j : ℕ) :
    (∫ x, radialPart m i x * radialPart m j x ∂gammaWeight 0) =
      inner ℝ (gammaEvalLp m hm (eigenpoly m i)) (gammaEvalLp m hm (eigenpoly m j)) := by
  have hp : ∀ᵐ x ∂gammaWeight m, 0 < x := by
    unfold gammaWeight
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi)
  rw [L2.inner_def]
  refine (radial_pairing m (radialPart m i) ((eigenpoly m j).eval ·)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hp,gammaEvalLp_ae hm (eigenpoly m i),gammaEvalLp_ae hm (eigenpoly m j)]
    with x hx hi hj
  have hmul : x^(-(m/2)) * x^(m/2) = (1:ℝ) := by
    rw [← Real.rpow_add hx,neg_add_cancel,Real.rpow_zero]
  rw [hi,hj]
  simp only [radialPart,← mul_assoc,hmul,one_mul,RCLike.inner_apply,conj_trivial]
  ring

/-- Distinct mode indices are orthogonal even if their decay rates coincide. -/
theorem modes_pairwise {θ : ℝ} (hθ : 0 < θ) :
    Pairwise (fun i j => inner ℝ (modeLp hθ i) (modeLp hθ j) = 0) := by
  rintro ⟨k,i⟩ ⟨l,j⟩ hne
  by_cases hkl : k=l
  · subst l
    have hij : i ≠ j := fun e => hne (by rw [e])
    rw [mode_inner_factor hθ,angular_pair hθ]
    change (∫ x, radialPart (order θ k) i x * radialPart (order θ k) j x ∂gammaWeight 0) * _ = 0
    rw [radial_equal_order (order_admissible hθ k),radial_eigenpolys_orthogonal _ _ hij,zero_mul]
  · rw [mode_inner_factor hθ,angular_pair hθ]
    simp [hkl]

/-- The diagonal angular mass is exactly θ/2. -/
theorem mode_norm_sq {θ : ℝ} (hθ : 0 < θ) (k j : ℕ) :
    ‖modeLp hθ (k,j)‖^2 =
      ‖gammaEvalLp (order θ k) (order_admissible hθ k) (eigenpoly (order θ k) j)‖^2 * (θ/2) := by
  rw [← real_inner_self_eq_norm_sq,mode_inner_factor hθ,angular_pair hθ]
  change (∫ x, radialPart (order θ k) j x * radialPart (order θ k) j x ∂gammaWeight 0) *
    (if k=k then θ/2 else 0) = _
  rw [if_pos rfl,radial_equal_order (order_admissible hθ k),real_inner_self_eq_norm_sq]

/-- No product mode represents the zero L² vector. -/
theorem mode_ne_zero {θ : ℝ} (hθ : 0 < θ) (s : ℕ×ℕ) : modeLp hθ s ≠ 0 := by
  rcases s with ⟨k,j⟩
  have hn := norm_pos_iff.mpr (gamma_eigenpoly_ne_zero (order θ k) (order_admissible hθ k) j)
  have hp : 0 < ‖modeLp hθ (k,j)‖^2 := by
    rw [mode_norm_sq]; exact mul_pos (sq_pos_of_pos hn) (half_pos hθ)
  intro h
  simp [h] at hp

/-- Unit vector for the product L² norm. -/
def normalizedMode {θ : ℝ} (hθ : 0 < θ) (s : ℕ×ℕ) : Lp ℝ 2 (wedgeMeasure θ) :=
  (‖modeLp hθ s‖ : ℝ)⁻¹ • modeLp hθ s

/-- The normalized separated modes are orthonormal. -/
theorem normalizedMode_orthonormal {θ : ℝ} (hθ : 0 < θ) :
    Orthonormal ℝ (normalizedMode hθ) := by
  constructor
  · intro i
    have h := norm_pos_iff.mpr (mode_ne_zero hθ i)
    rw [normalizedMode,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr h.le),
      inv_mul_cancel₀ h.ne']
  · intro i j hij
    simp only [normalizedMode,real_inner_smul_left,real_inner_smul_right,modes_pairwise hθ hij,
      mul_zero]

/-- Nonzero normalization preserves the dense span. -/
theorem normalizedMode_dense {θ : ℝ} (hθ : 0 < θ) :
    (Submodule.span ℝ (Set.range (normalizedMode hθ))).topologicalClosure = ⊤ := by
  have hle : Submodule.span ℝ (Set.range (modeLp hθ)) ≤
      Submodule.span ℝ (Set.range (normalizedMode hθ)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi := (Submodule.span ℝ (Set.range (normalizedMode hθ))).smul_mem
      ‖modeLp hθ i‖ (Submodule.subset_span (Set.mem_range_self i))
    simp only [normalizedMode,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (mode_ne_zero hθ i)),
      one_smul] at hi
    exact hi
  apply top_unique
  rw [← modes_dense hθ]
  exact Submodule.topologicalClosure_mono hle

/-- Hilbert basis of the physical product space. The pair (k,j) means
angular order (k+1)π/θ and radial degree j. -/
def wedgeHilbertBasis {θ : ℝ} (hθ : 0 < θ) :
    HilbertBasis (ℕ×ℕ) ℝ (Lp ℝ 2 (wedgeMeasure θ)) :=
  HilbertBasis.mk (normalizedMode_orthonormal hθ) (normalizedMode_dense hθ).ge

@[simp] theorem wedgeHilbertBasis_apply {θ : ℝ} (hθ : 0 < θ) (s : ℕ×ℕ) :
    wedgeHilbertBasis hθ s = normalizedMode hθ s :=
  congrFun (HilbertBasis.coe_mk (normalizedMode_orthonormal hθ) (normalizedMode_dense hθ).ge) s

/-- Positive decay exponent, not a kernel-action assumption. -/
def modeRate (θ : ℝ) (s : ℕ×ℕ) : ℝ := order θ s.1 + 2*(s.2:ℝ)

theorem modeRate_index (θ : ℝ) (k j : ℕ) :
    modeRate θ (k,j) = Real.pi * ((k+1:ℕ):ℝ)/θ + 2*(j:ℝ) := rfl

/-- Squaring the half-time spectral factor yields its full-time value. -/
theorem modeRate_half (θ t : ℝ) (s : ℕ×ℕ) :
    Real.exp (-(t/2)*modeRate θ s)^2 = Real.exp (-t*modeRate θ s) := by
  rw [pow_two,← Real.exp_add]
  congr 1
  ring

end HearingTetrahedra.CrossMoment.OUProductBasis
