import HearingTetrahedra.HeatTrace.Regularization
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Bounded loss forms on a convex open set imply finite Dirichlet energy

Let `U` be a bounded convex open set and let `u` be square-integrable and supported in `U`. If the
loss forms of the killed heat operators at `u` stay bounded as the time step tends to zero, then
`u` belongs to the Friedrichs energy space of `U`. Convexity enters through the contraction towards
an interior point: it supplies tests of `U` with bounded gradients which converge weakly to `u`.
-/

noncomputable section
namespace HearingTetrahedra.HeatTrace

open TetraGram hiding volume
open MeasureTheory Dirichlet Filter TopologicalSpace
open scoped ENNReal Topology Distributions ContDiff Convolution

/-- A bounded operator between Hilbert spaces sends a bounded sequence whose images converge
weakly against a separating family to a sequence with limit in the range. -/
theorem exists_preimage_of_bounded {E K ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : E →L[ℂ] K) (t : ι → K) (ht : ∀ w, (∀ i, inner ℂ (t i) w = 0) → w = 0) {x : ℕ → E} {C : ℝ}
    (hx : ∀ n, ‖x n‖ ≤ C) {u : K}
    (hu : ∀ i, Tendsto (fun n => inner ℂ (t i) (J (x n))) atTop (𝓝 (inner ℂ (t i) u))) :
    ∃ v, J v = u := by
  let D : ℕ → WeakDual ℂ E := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℂ E (x n))
  let F : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hF : (F : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Filter.hyperfilter_le_cofinite
  obtain ⟨ℓ, -, hℓ⟩ := (WeakDual.isCompact_closedBall (𝕜 := ℂ) (0 : StrongDual ℂ E)
    C).ultrafilter_le_nhds (F.map D) (by
      rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
      refine Filter.univ_mem' fun n => ?_
      change InnerProductSpace.toDual ℂ E (x n) ∈ Metric.closedBall 0 C
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact hx n)
  have hlim (z : E) : Tendsto (fun n => inner ℂ (x n) z) F (𝓝 (ℓ z)) :=
    ((WeakDual.eval_continuous z).tendsto ℓ).comp hℓ
  let v : E := (InnerProductSpace.toDual ℂ E).symm (WeakDual.toStrongDual ℓ)
  have hv (z : E) : inner ℂ v z = ℓ z := InnerProductSpace.toDual_symm_apply
  refine ⟨v, ?_⟩
  rw [← sub_eq_zero]
  apply ht
  intro i
  have h1 : Tendsto (fun n => inner ℂ (J (x n)) (t i)) F (𝓝 (inner ℂ (J v) (t i))) := by
    have h := hlim (J.adjoint (t i))
    rw [← hv, ContinuousLinearMap.adjoint_inner_right] at h
    exact h.congr fun n => ContinuousLinearMap.adjoint_inner_right _ _ _
  have h2 : Tendsto (fun n => inner ℂ (J (x n)) (t i)) F (𝓝 (inner ℂ u (t i))) := by
    have h := ((Complex.continuous_conj.tendsto _).comp (hu i)).mono_left hF
    rw [inner_conj_symm] at h
    exact h.congr fun n => inner_conj_symm _ _
  have h3 := tendsto_nhds_unique h1 h2
  rw [inner_sub_right, ← inner_conj_symm, h3, inner_conj_symm, sub_self]

/-- A physical function on a bounded open set is integrable. -/
theorem integrable_of_mem_physical {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    (u : Physical U) : Integrable (u : Ambient ℂ) volume := by
  have hfin : IsFiniteMeasure ((volume : Measure Point).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU.measure_lt_top⟩
  have h1 : IntegrableOn (u : Ambient ℂ) U volume :=
    ((Lp.memLp (u : Ambient ℂ)).restrict (U : Set Point)).integrable one_le_two
  refine ((integrable_indicator_iff U.isOpen.measurableSet).mpr h1).congr ?_
  filter_upwards [ae_zero_of_mem_physical u.2] with x hx
  by_cases hxU : x ∈ (U : Set Point)
  · rw [Set.indicator_of_mem hxU]
  · rw [Set.indicator_of_notMem hxU, hx hxU]

/-- The difference quotients of the free heat flow of a test converge in norm, on every bounded
open set, to the Laplacian of the test. -/
theorem tendsto_restrictTo_generator {U V : Opens Point}
    (hV : Bornology.IsBounded (V : Set Point)) (f : 𝓓(U, ℂ)) {s : ℕ → ℝ} (hs : ∀ j, 0 < s j)
    (hs0 : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun j => (s j : ℂ)⁻¹ • restrictTo V
      (freeHeat (s j) (hs j) (testLp U f) - testLp U f)) atTop
      (𝓝 (restrictTo V (testLp U (testLaplacian U f)))) := by
  obtain ⟨C, -, hb⟩ := exists_norm_projection_generator_le hV f
  exact tendsto_quotient_of_norm_le (restrictTo V)
    (g := fun j => freeHeat (s j) (hs j) (testLp U f)) (f := testLp U f)
    (l := testLp U (testLaplacian U f)) (C := C) hs hs0 fun j => hb (s j) (hs j)

/-- Bounded loss forms at `u` control the pairing of `u` with the Laplacian of a test of the whole
space by the gradient norm of the test. -/
theorem neg_two_mul_re_inner_laplacian_le {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) {s : ℕ → ℝ} (hs : ∀ j, 0 < s j)
    (hs0 : Tendsto s atTop (𝓝 0)) {u : Physical U} {M : ℝ}
    (hM : ∀ j, lossForm (killedHeat U (s j) (hs j)) (s j) u ≤ M) (ψ : 𝓓((⊤ : Opens Point), ℂ)) :
    -2 * (inner ℂ (testLp ⊤ (testLaplacian ⊤ ψ)) (u : Ambient ℂ)).re ≤
      ‖testEnergy ⊤ ψ‖ ^ 2 + M := by
  obtain ⟨R, hR⟩ := (hU.union ψ.hasCompactSupport.isCompact.isBounded).subset_ball 0
  let V : Opens Point := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hV : Bornology.IsBounded (V : Set Point) := Metric.isBounded_ball
  have hu : (u : Ambient ℂ) ∈ (testLp (V := ℂ) V).range.topologicalClosure :=
    mem_physical_iff.mpr (by
      filter_upwards [ae_zero_of_mem_physical u.2] with x hx hxV
      exact hx fun h => hxV (hR (Or.inl h)))
  have hp : testLp ⊤ ψ ∈ (testLp (V := ℂ) V).range.topologicalClosure :=
    mem_physical_iff.mpr (by
      filter_upwards [testLp_coeFn ψ] with x hx hxV
      rw [hx]
      exact image_eq_zero_of_notMem_tsupport fun h => hxV (hR (Or.inr h)))
  have hlim := tendsto_restrictTo_generator hV ψ hs hs0
  have h1 (w : Physical V) : Tendsto (fun j => (inner ℂ ((s j : ℂ)⁻¹ •
      (freeHeat (s j) (hs j) (testLp ⊤ ψ) - testLp ⊤ ψ)) (w : Ambient ℂ)).re) atTop
      (𝓝 (inner ℂ (testLp ⊤ (testLaplacian ⊤ ψ)) (w : Ambient ℂ)).re) := by
    have h := (Complex.continuous_re.tendsto _).comp
      (((innerSLFlip ℂ w).continuous.tendsto _).comp hlim)
    have e1 (z : Ambient ℂ) : innerSLFlip ℂ w (restrictTo V z) = inner ℂ z (w : Ambient ℂ) :=
      restrictTo_inner_left V z w
    rw [e1] at h
    refine h.congr fun j => ?_
    simp only [Function.comp_apply]
    rw [← map_smul, e1]
  have h2 := ((h1 ⟨u, hu⟩).const_mul (-2)).add (h1 ⟨testLp ⊤ ψ, hp⟩)
  have h3 := le_of_tendsto' h2 (b := M) fun j => by
    have hk := isAveragingDensity_gaussian (hs j)
    refine (re_inner_quotient_le (norm_averaging_le hk) (averaging_inner_left hk) (hs j)
      (testLp ⊤ ψ) (u : Ambient ℂ)).trans ?_
    have h4 := hM j
    rw [lossForm, inner_sub_left, killedHeat_inner_left] at h4
    rw [lossForm, inner_sub_left]
    exact h4
  have h5 := norm_sq_testEnergy ψ
  simp only at h3
  linarith

/-- The normalized smooth bump of outer radius `ε` is an averaging density. -/
theorem isAveragingDensity_bump (b : ContDiffBump (0 : Point)) :
    IsAveragingDensity (b.normed volume) := by
  refine ⟨b.continuous_normed, b.nonneg_normed, b.integral_normed, ?_, b.normed_neg⟩
  obtain ⟨C, hC⟩ := b.continuous_normed.bounded_above_of_compact_support
    (b.hasCompactSupport_normed (μ := (volume : Measure Point)))
  exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

/-- An average of a bounded function is bounded by the same constant. -/
theorem norm_average_le {k : Point → ℝ} (hk : IsAveragingDensity k) {f : Point → ℂ} {C : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ C) (x : Point) : ‖average k f x‖ ≤ C := by
  have hi : Integrable (fun y => k (x - y)) volume := hk.integrable.comp_sub_left x
  have h1 := norm_integral_le_of_norm_le (hi.mul_const C) (f := fun y => (k (x - y) : ℂ) * f y)
    (Eventually.of_forall fun y => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hk.nonneg _)]
      exact mul_le_mul_of_nonneg_left (hf y) (hk.nonneg _))
  rwa [integral_mul_const, integral_sub_left_eq_self k volume x, hk.integral_eq_one, one_mul] at h1

/-- The arithmetic that closes the gradient bound for the regularization. -/
private theorem le_of_scaled_bounds {c M g G x : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hM : 0 ≤ M)
    (h1 : g = -(c ^ 3 * x)) (h2 : -2 * (c ^ 2 * x) ≤ G + M) (h3 : c * G ≤ g) : g ≤ M := by
  have h4 := mul_le_mul_of_nonneg_left h2 hc.le
  have h5 : c * M ≤ M := mul_le_of_le_one_left hM hc1
  linarith

/-- The gradient norm of a regularized test, through the Laplacian of its pullback. -/
theorem norm_sq_testEnergy_eq_pullback {U : Opens Point} {u : Ambient ℂ} {k : Point → ℝ}
    (hk : IsAveragingDensity k) (hks : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k) {c : ℝ}
    (hc : 0 < c) (a : Point) {φ : 𝓓(U, ℂ)} (hφ : testLp U φ = averaging k hk (dilate hc a u)) :
    ‖testEnergy U φ‖ ^ 2 =
      -(c ^ 3 * (inner ℂ (testLp ⊤ (pullback hks hkc hc a (testLaplacian U φ))) u).re) := by
  have h2 : inner ℂ (testLp U (testLaplacian U φ)) (testLp U φ) = ((c ^ 3 : ℝ) : ℂ) *
      inner ℂ (testLp ⊤ (pullback hks hkc hc a (testLaplacian U φ))) u :=
    (congrArg (fun z : Ambient ℂ => inner ℂ (testLp U (testLaplacian U φ)) z) hφ).trans
      ((averaging_inner_left hk _ _).symm.trans
        (inner_averaging_dilate hk hks hkc hc a (testLaplacian U φ) u))
  refine (norm_sq_testEnergy φ).trans (congrArg Neg.neg ?_)
  exact (congrArg Complex.re h2).trans (Complex.re_ofReal_mul _ _)

/-- The pairing with the Laplacian of a pullback. -/
theorem re_inner_laplacian_pullback {U : Opens Point} (u : Ambient ℂ) {k : Point → ℝ}
    (hk : IsAveragingDensity k) (hks : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k) {c : ℝ}
    (hc : 0 < c) (a : Point) (φ : 𝓓(U, ℂ)) :
    (inner ℂ (testLp ⊤ (testLaplacian ⊤ (pullback hks hkc hc a φ))) u).re =
      c ^ 2 * (inner ℂ (testLp ⊤ (pullback hks hkc hc a (testLaplacian U φ))) u).re := by
  have h1 : testLp ⊤ (testLaplacian ⊤ (pullback hks hkc hc a φ)) =
      ((c ^ 2 : ℝ) : ℂ) • testLp ⊤ (pullback hks hkc hc a (testLaplacian U φ)) :=
    (congrArg (testLp ⊤) (testLaplacian_pullback hk hks hkc hc a φ)).trans (map_smul _ _ _)
  rw [h1, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

/-- The gradient norm of the regularization of a function with bounded loss forms. -/
theorem norm_sq_gradient_regularization_le {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) {s : ℕ → ℝ} (hs : ∀ j, 0 < s j)
    (hs0 : Tendsto s atTop (𝓝 0)) {u : Physical U} {M : ℝ}
    (hM : ∀ j, lossForm (killedHeat U (s j) (hs j)) (s j) u ≤ M) {k : Point → ℝ}
    (hk : IsAveragingDensity k) (hks : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (a : Point) {φ : 𝓓(U, ℂ)}
    (hφ : testLp U φ = averaging k hk (dilate hc a u)) : ‖testEnergy U φ‖ ^ 2 ≤ M := by
  have hM0 : 0 ≤ M := (lossForm_nonneg (norm_killedHeat_le U (hs 0)) (hs 0) u).trans (hM 0)
  have h4 := neg_two_mul_re_inner_laplacian_le hU hs hs0 hM (pullback hks hkc hc a φ)
  rw [re_inner_laplacian_pullback (u : Ambient ℂ) hk hks hkc hc a φ] at h4
  exact le_of_scaled_bounds hc hc1 hM0 (norm_sq_testEnergy_eq_pullback hk hks hkc hc a hφ) h4
    (norm_sq_gradient_pullback_le hk hks hkc hc a φ)

/-- A physical function on a bounded convex open set whose killed heat loss forms stay bounded
belongs to the Friedrichs energy space. -/
theorem exists_energy_of_lossForm_le {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    (hconv : Convex ℝ (U : Set Point)) (hne : (U : Set Point).Nonempty) {s : ℕ → ℝ}
    (hs : ∀ j, 0 < s j) (hs0 : Tendsto s atTop (𝓝 0)) {u : Physical U} {M : ℝ}
    (hM : ∀ j, lossForm (killedHeat U (s j) (hs j)) (s j) u ≤ M) :
    ∃ v : Energy U, inclusion U v = u := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hx₀)
  let c : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hd (n : ℕ) : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have hd1 (n : ℕ) : 1 / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hc (n : ℕ) : 0 < c n := by have := hd1 n; simp only [c]; linarith
  have hc1 (n : ℕ) : c n < 1 := by have := hd n; simp only [c]; linarith
  have hdlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop 1
  have hclim : Tendsto c atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hdlim
    rwa [sub_zero] at h
  let b : ℕ → ContDiffBump (0 : Point) := fun n =>
    ⟨(1 - c n) * r / 2, (1 - c n) * r, by
      have := mul_pos (sub_pos.mpr (hc1 n)) hr; linarith, by
      have := mul_pos (sub_pos.mpr (hc1 n)) hr; linarith⟩
  have hblim : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hclim).mul_const r
  let k : ℕ → Point → ℝ := fun n => (b n).normed volume
  have hk (n : ℕ) : IsAveragingDensity (k n) := isAveragingDensity_bump (b n)
  have hks (n : ℕ) : ContDiff ℝ ∞ (k n) := (b n).contDiff_normed (n := ⊤)
  have hkc (n : ℕ) : HasCompactSupport (k n) := (b n).hasCompactSupport_normed
  have hsupp (n : ℕ) (x : Point) (hx : k n x ≠ 0) : ‖x‖ ≤ (1 - c n) * r := by
    have h : x ∈ Metric.ball (0 : Point) (b n).rOut := by
      rw [← (b n).support_normed_eq (μ := (volume : Measure Point))]
      exact hx
    rw [mem_ball_zero_iff] at h
    exact h.le
  choose φ hφ using fun n =>
    exists_test_eq_averaging_dilate hU hconv (hk n) (hks n) (hkc n) (hc n) (hc1 n) hball
      (hsupp n) u
  have hbound (n : ℕ) : ‖testEnergy U (φ n)‖ ≤ Real.sqrt M :=
    Real.le_sqrt_of_sq_le (norm_sq_gradient_regularization_le hU hs hs0 hM (hk n) (hks n) (hkc n)
      (hc n) (hc1 n).le _ (hφ n))
  have hweak (f : 𝓓(U, ℂ)) : Tendsto (fun n => inner ℂ (testLp U f) (testLp U (φ n))) atTop
      (𝓝 (inner ℂ (testLp U f) (u : Ambient ℂ))) := by
    have h1 (n : ℕ) : inner ℂ (testLp U f) (testLp U (φ n)) = ((c n ^ 3 : ℝ) : ℂ) *
        ∫ x, starRingEnd ℂ (average (k n) f (c n • x + (1 - c n) • x₀)) * (u : Ambient ℂ) x := by
      rw [hφ, ← averaging_inner_left (hk n), inner_averaging_dilate (hk n) (hks n) (hkc n),
        L2.inner_def]
      congr 1
      apply integral_congr_ae
      filter_upwards [testLp_coeFn (pullback (hks n) (hkc n) (hc n) ((1 - c n) • x₀) f)] with x hx
      rw [hx, RCLike.inner_apply', pullback_apply]
    have h2 : inner ℂ (testLp U f) (u : Ambient ℂ) =
        ((1 ^ 3 : ℝ) : ℂ) * ∫ x, starRingEnd ℂ (f x) * (u : Ambient ℂ) x := by
      rw [L2.inner_def, one_pow, Complex.ofReal_one, one_mul]
      apply integral_congr_ae
      filter_upwards [testLp_coeFn f] with x hx
      rw [hx, RCLike.inner_apply']
    obtain ⟨C, hC⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
    simp only [h1]
    rw [h2]
    apply ((Complex.continuous_ofReal.tendsto _).comp (hclim.pow 3)).mul
    apply tendsto_integral_of_dominated_convergence fun x => C * ‖(u : Ambient ℂ) x‖
    · intro n
      exact (Complex.continuous_conj.comp
        (pullback (hks n) (hkc n) (hc n) ((1 - c n) • x₀) f).continuous).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)
    · exact (integrable_of_mem_physical hU u).norm.const_mul C
    · intro n
      filter_upwards with x
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (norm_average_le (hk n) hC _) (norm_nonneg _)
    · filter_upwards with x
      apply Tendsto.mul_const
      apply (Complex.continuous_conj.tendsto _).comp
      simp only [average_eq_convolution]
      have hx : Tendsto (fun n => c n • x + (1 - c n) • x₀) atTop (𝓝 x) := by
        have h := (hclim.smul_const x).add
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hclim).smul_const x₀)
        simpa using h
      exact ContDiffBump.convolution_tendsto_right hblim
        (Eventually.of_forall fun _ => f.continuous.aestronglyMeasurable)
        ((f.continuous.tendsto x).comp tendsto_snd) hx
  refine exists_preimage_of_bounded (inclusion U) (testValue U) (fun w hw => ?_)
    (x := fun n => testEnergy U (φ n)) hbound fun f => ?_
  · apply Subtype.ext
    exact eq_zero_of_inner_test_eq_zero (ae_zero_of_mem_physical w.2) fun f => hw f
  · refine (hweak f).congr fun n => ?_
    exact congrArg (fun y : Physical U => inner ℂ (testValue U f) y)
      (inclusion_on_test hU (φ n)).symm

end HearingTetrahedra.HeatTrace
