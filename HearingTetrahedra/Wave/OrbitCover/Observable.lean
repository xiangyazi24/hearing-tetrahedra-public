import HearingTetrahedra.CompressedRays
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local observables along compressed rays

A smooth function on phase space that is invariant under compression over an open set of
positions can be evaluated along a compressed ray while the ray is in this set. It is continuous
along the ray, and it has the Hamilton derivative except at the countably many times at which
the ray is hyperbolic. If the Hamilton derivative is again such a function, then the derivative
exists at all times.
-/

noncomputable section

open Filter Set MeasureTheory
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open scoped Topology RealInnerProductSpace ContDiff

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {W : Set Point} {Φ Ψ : Ambient → ℝ} {Γ : ℝ → Phase v}

/-- A characteristic covector over a compressed point. -/
def lift (p : Phase v) : Shell v := Quotient.out p

/-- The chosen covector lies over the point. -/
theorem piChar_lift (p : Phase v) : piChar (lift p) = p := Quotient.out_eq p

/-- The position of the chosen covector. -/
theorem lift_space (p : Phase v) : (lift p).val.1.1 = space p :=
  congrArg space (piChar_lift p)

/-- The frequency of the chosen covector. -/
theorem lift_freq (p : Phase v) : (lift p).val.2.2 = freq p :=
  congrArg freq (piChar_lift p)

/-- Characteristic covectors are not zero. -/
theorem punctured_shell (z : Shell v) : punctured z.val := fun h =>
  z.property.2.1 (congrArg Prod.snd h)

/-- The velocity of the straight motion in physical time. -/
def flow (a : Ambient) : Ambient := ((a.2.1, -a.2.2), (0, 0))

/-- The Hamilton field is minus twice the velocity. -/
theorem hp_eq_flow (a : Ambient) : hp a = (-2 : ℝ) • flow a := by
  simp [hp, flow]

/-- A function that is smooth and invariant under compression at the positions in `W`. -/
structure LocalObservable (v : Tet) (W : Set Point) (Φ : Ambient → ℝ) : Prop where
  /-- Smoothness off the zero section. -/
  smooth : ∀ a : Ambient, Inside v a.1.1 → a.1.1 ∈ W → punctured a → ContDiffAt ℝ ∞ Φ a
  /-- Dependence on the tangential part of the covector only. -/
  invariant : ∀ a b : Ambient, Inside v a.1.1 → a.1.1 ∈ W → punctured a → punctured b →
    Same v a b → Φ a = Φ b

/-- Near a point of `W` a local observable agrees with a global test function. -/
theorem LocalObservable.exists_test (h : LocalObservable v W Φ) (hW : IsOpen W) {x : Point}
    (hx : x ∈ W) : ∃ F : Test v, ∀ᶠ y in 𝓝 x, ∀ a : Ambient, a.1.1 = y → F.fn a = Φ a := by
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW x hx
  let χ : ContDiffBump x := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hsupp (y : Point) (hy : y ∉ W) : ∀ᶠ z in 𝓝 y, χ z = 0 := by
    have h1 : y ∈ (Metric.closedBall x (r / 2))ᶜ := fun h2 =>
      hy (hrW (Metric.closedBall_subset_ball (by linarith) h2))
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h1] with z hz
    apply χ.zero_of_le_dist
    exact (not_le.mp fun h2 => hz (Metric.mem_closedBall.mpr h2)).le
  have hfst : Continuous fun a : Ambient => a.1.1 := continuous_fst.comp continuous_fst
  refine ⟨⟨fun a => χ a.1.1 * Φ a, fun a ha hp => ?_, fun a b ha hb hp hq hs => ?_⟩, ?_⟩
  · by_cases haW : a.1.1 ∈ W
    · exact ((χ.contDiff.comp (contDiff_fst.comp contDiff_fst)).contDiffAt).mul
        (h.smooth a ha haW hp)
    · have h1 : (fun a : Ambient => χ a.1.1 * Φ a) =ᶠ[𝓝 a] fun _ => 0 := by
        filter_upwards [hfst.continuousAt.eventually (hsupp _ haW)] with c hc
        rw [hc, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h1
  · by_cases haW : a.1.1 ∈ W
    · rw [h.invariant a b ha haW hp hq hs, hs.1]
    · rw [← hs.1, (hsupp _ haW).self_of_nhds, zero_mul, zero_mul]
  · filter_upwards [Metric.closedBall_mem_nhds x (by positivity : 0 < r / 4)] with y hy a ha
    rw [ha, χ.one_of_mem_closedBall hy, one_mul]

/-- The value of a test function at a compressed point. -/
theorem down_eq (F : Test v) (p : Phase v) : F.down p = F.fn (lift p).val := by
  conv_lhs => rw [← piChar_lift p]
  rfl

/-- Test functions are continuous on the compressed phase space. -/
theorem continuous_down (F : Test v) : Continuous F.down := by
  apply Continuous.quotient_lift
  exact continuous_iff_continuousAt.mpr fun a =>
    ((F.smooth a.val a.property.1 (punctured_shell a)).continuousAt).comp
      continuous_subtype_val.continuousAt

/-- A normalized ray is continuous in physical time. -/
theorem continuous_ray (h : Normalized v Γ) : Continuous Γ := by
  have h1 : Continuous fun s => Γ (-2 * s) := continuousOn_univ.mp h.2.2.1
  have h2 : Γ = (fun s => Γ (-2 * s)) ∘ fun u => -(u / 2) := by
    funext u
    simp only [Function.comp]
    congr 1
    ring
  rw [h2]
  exact h1.comp (continuous_id.div_const 2).neg

/-- The position is continuous. -/
theorem continuous_space : Continuous (space : Phase v → Point) := by
  apply Continuous.quotient_lift
  exact (continuous_fst.comp continuous_fst).comp continuous_subtype_val

/-- A compressed point is glancing or hyperbolic. -/
theorem glancing_or_hyperbolic (p : Phase v) : Glancing p ∨ Hyperbolic p := by
  by_cases h : Glancing p
  · exact Or.inl h
  · right
    by_contra h1
    apply h
    refine ⟨lift p, piChar_lift p, fun z hz => ?_⟩
    by_contra h2
    exact h1 ⟨z, hz, lift p, piChar_lift p, h2⟩

/-- A set of real numbers whose points are isolated in it is countable. -/
theorem countable_of_isolated {S : Set ℝ} (h : ∀ s ∈ S, ∀ᶠ u in 𝓝 s, u ∈ S → u = s) :
    S.Countable := by
  have h1 : DiscreteTopology S := by
    rw [discreteTopology_subtype_iff]
    intro s hs
    rw [← empty_mem_iff_bot, mem_inf_principal]
    filter_upwards [nhdsWithin_le_nhds (h s hs), self_mem_nhdsWithin] with u hu hne hS
    exact hne (hu hS)
  exact (HereditarilyLindelofSpace.isLindelof S).countable h1

/-- A normalized ray is hyperbolic at countably many times only. -/
theorem countable_hyperbolic (h : Normalized v Γ) : {u | Hyperbolic (Γ u)}.Countable := by
  have h1 (J : Finset Face) :
      {u | Hyperbolic (Γ u) ∧ faces v (space (Γ u)) = J}.Countable := by
    apply countable_of_isolated
    rintro s ⟨hs, hJ⟩
    have h2 := h.2.2.2.2.1 (-(s / 2)) (mem_univ _)
    have e (u : ℝ) : -2 * -(u / 2) = u := by ring
    simp only [e, nhdsWithin_univ] at h2
    have h3 : Tendsto (fun u : ℝ => -(u / 2)) (𝓝 s) (𝓝 (-(s / 2))) :=
      ((continuous_id.div_const 2).neg).tendsto s
    filter_upwards [h3.eventually (h2 hs)] with u hu hu'
    rcases hu with h4 | h4
    · linarith
    · rw [e] at h4
      exact absurd (hu'.2.trans hJ.symm) h4
  have h2 : {u | Hyperbolic (Γ u)} =
      ⋃ J : Finset Face, {u | Hyperbolic (Γ u) ∧ faces v (space (Γ u)) = J} := by
    ext u
    simp
  rw [h2]
  exact countable_iUnion h1

/-- The value of an observable along a ray. -/
def along (Φ : Ambient → ℝ) (Γ : ℝ → Phase v) (u : ℝ) : ℝ := Φ (lift (Γ u)).val

/-- Along a ray, an observable agrees near a time with a global test function. -/
private theorem exists_test_along (h : LocalObservable v W Φ) (hW : IsOpen W)
    (hΓ : Normalized v Γ) {u : ℝ} (hu : space (Γ u) ∈ W) :
    ∃ F : Test v, along Φ Γ =ᶠ[𝓝 u] (fun t => F.down (Γ t)) ∧
      ∀ᶠ a : Ambient in 𝓝 (lift (Γ u)).val, F.fn a = Φ a := by
  obtain ⟨F, hF⟩ := h.exists_test hW hu
  refine ⟨F, ?_, ?_⟩
  · filter_upwards [((continuous_space.comp (continuous_ray hΓ)).tendsto u).eventually hF]
      with t ht
    rw [down_eq]
    exact (ht _ (lift_space _)).symm
  · have h1 : Tendsto (fun a : Ambient => a.1.1) (𝓝 (lift (Γ u)).val) (𝓝 (space (Γ u))) := by
      rw [← lift_space]
      exact (continuous_fst.comp continuous_fst).tendsto _
    filter_upwards [h1.eventually hF] with a ha
    exact ha a rfl

/-- An observable is continuous along a ray. -/
theorem LocalObservable.continuousAt_along (h : LocalObservable v W Φ) (hW : IsOpen W)
    (hΓ : Normalized v Γ) {u : ℝ} (hu : space (Γ u) ∈ W) : ContinuousAt (along Φ Γ) u := by
  obtain ⟨F, h1, _⟩ := exists_test_along h hW hΓ hu
  exact (((continuous_down F).comp (continuous_ray hΓ)).continuousAt).congr h1.symm

/-- At a time at which the ray is glancing an observable has the Hamilton derivative. -/
theorem LocalObservable.hasDerivAt_of_glancing (h : LocalObservable v W Φ) (hW : IsOpen W)
    (hΓ : Normalized v Γ) {u : ℝ} (hu : space (Γ u) ∈ W) (hg : Glancing (Γ u)) :
    HasDerivAt (along Φ Γ) (fderiv ℝ Φ (lift (Γ u)).val (flow (lift (Γ u)).val)) u := by
  obtain ⟨F, h1, h2⟩ := exists_test_along h hW hΓ hu
  have e (t : ℝ) : -2 * -(t / 2) = t := by ring
  have h3 := hΓ.2.2.2.1 (-(u / 2)) (mem_univ _) (by beta_reduce; rwa [e]) (lift (Γ u))
    (by beta_reduce; rw [e]; exact piChar_lift _) F
  rw [hasDerivWithinAt_univ] at h3
  have h4 : HasDerivAt (fun t : ℝ => -(t / 2)) (-(1 / 2)) u := ((hasDerivAt_id u).div_const 2).neg
  have h5 := h3.scomp u h4
  have h6 : ((fun s => F.down (Γ (-2 * s))) ∘ fun t : ℝ => -(t / 2)) =
      fun t => F.down (Γ t) := by
    funext t
    simp only [Function.comp, e]
  rw [h6, EventuallyEq.fderiv_eq h2, hp_eq_flow, map_smul, smul_smul] at h5
  refine (h5.congr_of_eventuallyEq h1).congr_deriv ?_
  norm_num

/-- If the Hamilton derivative of an observable is an observable, then it is the derivative
along the ray at every time. -/
theorem LocalObservable.hasDerivAt_along (h : LocalObservable v W Φ) (h' : LocalObservable v W Ψ)
    (hW : IsOpen W) (hd : ∀ z : Shell v, z.val.1.1 ∈ W → fderiv ℝ Φ z.val (flow z.val) = Ψ z.val)
    (hΓ : Normalized v Γ) {u : ℝ} (hu : space (Γ u) ∈ W) :
    HasDerivAt (along Φ Γ) (along Ψ Γ u) u := by
  have hopen : IsOpen {t | space (Γ t) ∈ W} :=
    hW.preimage (continuous_space.comp (continuous_ray hΓ))
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hopen u hu
  let a : ℝ := u - r / 2
  let b : ℝ := u + r / 2
  have hab : a < b := by simp only [a, b]; linarith
  have hmem (t : ℝ) (ht : t ∈ Icc a b) : space (Γ t) ∈ W := hrW (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> simp only [a, b, mem_Icc] at ht <;> linarith [ht.1, ht.2])
  have hc : ContinuousOn (along Φ Γ) (Icc a b) := fun t ht =>
    (h.continuousAt_along hW hΓ (hmem t ht)).continuousWithinAt
  have hc' : ContinuousOn (along Ψ Γ) (Icc a b) := fun t ht =>
    (h'.continuousAt_along hW hΓ (hmem t ht)).continuousWithinAt
  have hint (t : ℝ) (ht : t ∈ Icc a b) : ∫ s in a..t, along Ψ Γ s = along Φ Γ t - along Φ Γ a := by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    refine integral_eq_of_hasDerivAt_off_countable_of_le _ _ ht.1 (countable_hyperbolic hΓ)
      (hc.mono hsub) (fun s hs => ?_) ((hc'.mono hsub).intervalIntegrable_of_Icc ht.1)
    have hsW := hmem s (hsub (Ioo_subset_Icc_self hs.1))
    refine (h.hasDerivAt_of_glancing hW hΓ hsW
      ((glancing_or_hyperbolic _).resolve_right hs.2)).congr_deriv ?_
    exact hd _ (by rw [lift_space]; exact hsW)
  have hu' : u ∈ Ioo a b := by constructor <;> simp only [a, b] <;> linarith
  have h1 : HasDerivAt (fun t => ∫ s in a..t, along Ψ Γ s) (along Ψ Γ u) u := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hc'.mono (Icc_subset_Icc_right hu'.2.le)).intervalIntegrable_of_Icc hu'.1.le
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hc'.mono Ioo_subset_Icc_self) u hu'
    · exact h'.continuousAt_along hW hΓ hu
  refine (h1.add_const (along Φ Γ a)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hu'.1 hu'.2] with t ht
  rw [hint t ht, sub_add_cancel]

end HearingTetrahedra.Wave.OrbitCover
