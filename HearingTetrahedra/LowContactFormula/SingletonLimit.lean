import HearingTetrahedra.LowContactFormula.SingleOrder
import HearingTetrahedra.LowContactFormula.SingletonProfile

/-!
# The limit of the companions of a singleton diameter

The companions of the six orders converge uniformly near the origin of the transverse plane, at an
exponential rate, to the squared length of the singleton times the density of the three labels.
-/

noncomputable section

open Finset Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.LowContactFormula

open TetraGram BridgeLaw BridgeGerm GermFormula.BlockAmplitude

variable {a : Fin 4 → Point} {e : Fin 2 → Point} {α : Fin 3 → ℝ}

/-- The cumulative points of the orders lie in the ball over the singleton. -/
theorem single_slack (ha : ∑ i, a i = 0) (hE : ∀ i, tripleExcess a i < 0) (σ : Equiv.Perm (Fin 3))
    (l : Fin (3 + 1)) : (l = 3 ∨ l = 0) ∨
      0 < ⟪orderPoint a σ l - orderPoint a σ (3 : Fin 4),
        orderPoint a σ (0 : Fin 4) - orderPoint a σ l⟫ := by
  obtain ⟨p0, p1, p2, p3⟩ := orderPoint_values_of a σ
  have hsum : a 0 + a (σ 0).succ + a (σ 1).succ + a (σ 2).succ = 0 := by
    have h1 := Equiv.sum_comp σ fun j : Fin 3 => a j.succ
    rw [Fin.sum_univ_three] at h1
    rw [← ha, Fin.sum_univ_succ, ← h1]
    abel
  rw [hsum] at p3
  have hin (b : Point) : ⟪a 0 + b, -b⟫ = -(‖b‖ ^ 2 + ⟪a 0, b⟫) := by
    rw [inner_neg_right, inner_add_left, real_inner_self_eq_norm_sq]
    ring
  fin_cases l
  · exact Or.inl (Or.inr rfl)
  · right
    change 0 < ⟪orderPoint a σ ((1 : Fin 4) : ℕ) - orderPoint a σ ((3 : Fin 4) : ℕ),
      orderPoint a σ ((0 : Fin 4) : ℕ) - orderPoint a σ ((1 : Fin 4) : ℕ)⟫
    rw [p0, p1, p3, sub_zero, sub_add_cancel_left, hin]
    exact neg_pos.mpr (hE (σ 0))
  · right
    change 0 < ⟪orderPoint a σ ((2 : Fin 4) : ℕ) - orderPoint a σ ((3 : Fin 4) : ℕ),
      orderPoint a σ ((0 : Fin 4) : ℕ) - orderPoint a σ ((2 : Fin 4) : ℕ)⟫
    rw [p0, p2, p3, sub_zero, eq_neg_of_add_eq_zero_left hsum, sub_neg_eq_add, real_inner_comm, hin]
    exact neg_pos.mpr (hE (σ 2))
  · exact Or.inl (Or.inl rfl)

/-- The ball of an order, with the singleton as diameter. -/
def singleBall (ha : ∑ i, a i = 0) (hE : ∀ i, tripleExcess a i < 0) (σ : Equiv.Perm (Fin 3)) :
    EnclosingBall fun l : Fin (3 + 1) => orderPoint a σ l :=
  diameterBall (fun l : Fin (3 + 1) => orderPoint a σ l) (k := 3) (f := 0) (by decide) fun l => by
    rcases single_slack ha hE σ l with (h | h) | h
    · rw [h, sub_self, inner_zero_left]
    · rw [h, sub_self, inner_zero_right]
    · exact h.le

/-- The density in the coordinates of the transverse plane, cut off away from the origin. -/
def planeAmplitude (a : Fin 4 → Point) (e : Fin 2 → Point) (δ : ℝ)
    (g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ‖g‖ ≤ δ then
    ‖a 0‖ ^ 2 * blockDensity 0 (triple a) (tripleDrift a (lift e g)) else 0

/-- The lift of a vector of the plane is its displacement in the frame. -/
theorem lift_eq_frameShift (e : Fin 2 → Point) (g : EuclideanSpace ℝ (Fin 2)) :
    lift e g = frameShift e (g 0, g 1) := by
  rw [lift, Fin.sum_univ_two, frameShift]

/-- A common margin near the origin. -/
theorem exists_margin (hE : ∀ i, tripleExcess a i < 0) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ i, tripleExcess a i + 2 * (δ * ‖triple a i‖) ≤ -δ := by
  have h1 : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), tripleExcess a i + 2 * (δ * ‖triple a i‖) ≤ -δ := fun i => by
    have h2 : Continuous fun δ : ℝ => tripleExcess a i + 2 * (δ * ‖triple a i‖) + δ := by fun_prop
    have h3 := h2.continuousAt (x := 0)
    have h4 := h3.eventually_lt_const (u := 0) (by simpa using hE i)
    filter_upwards [nhdsWithin_le_nhds h4] with δ hδ
    linarith
  obtain ⟨δ, h2, h3, h4⟩ := ((eventually_all.mpr h1).and ((eventually_le_nhds one_pos).filter_mono
    nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
  exact ⟨δ, h4, h3, h2⟩

/-- The margin of the exponents near the origin. -/
theorem exponent_le_margin (ha : ∑ i, a i = 0) {δ : ℝ}
    (hδ : ∀ i, tripleExcess a i + 2 * (δ * ‖triple a i‖) ≤ -δ) {ξ : Point} (hξ : ⟪ξ, a 0⟫ = 0)
    (hn : ‖ξ‖ ≤ δ) (T : Finset (Fin 3)) (h1 : T.Nonempty) (h2 : T ≠ univ) :
    subsetExponent (triple a) (tripleDrift a ξ) T ≤ -δ := by
  have h3 (i : Fin 3) : |⟪ξ, triple a i⟫| ≤ δ * ‖triple a i‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  obtain ⟨i, rfl | rfl⟩ := triple_sets T h1 h2
  · rw [exponent_triple_single]
    linarith [le_abs_self ⟪ξ, triple a i⟫, h3 i, hδ i]
  · rw [exponent_triple_compl ha hξ]
    linarith [neg_abs_le ⟪ξ, triple a i⟫, h3 i, hδ i]

/-- **The limit of the companions**, with bounds near the origin. -/
theorem exists_single_limit (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (hE : ∀ i, tripleExcess a i < 0) (he : Orthonormal ℝ e) (hperp : ∀ k, ⟪e k, a 0⟫ = 0) :
    ∃ δ E C c : ℝ, 0 < δ ∧ (∀ i, tripleExcess a i + 2 * (δ * ‖triple a i‖) ≤ -δ) ∧ 0 ≤ C ∧ 0 < c ∧
      Measurable (planeAmplitude a e δ) ∧ (∀ g, ‖g‖ ≤ δ → |planeAmplitude a e δ g| ≤ E) ∧
      ∀ (m : ℕ) (g : EuclideanSpace ℝ (Fin 2)), ‖g‖ ≤ δ →
        |∑ σ, orderCompanion (singleBall ha hE σ) 3 (configs (singleBall ha hE σ)) m (lift e g) -
          planeAmplitude a e δ g| ≤ C * Real.exp (-(c * (m : ℝ) ^ 2)) := by
  classical
  obtain ⟨δ, hδ, hδ1, hmar⟩ := exists_margin hE
  have hperp' (g : EuclideanSpace ℝ (Fin 2)) : ⟪lift e g, a 0⟫ = 0 := by
    rw [lift_eq_frameShift]
    exact frameShift_perp hperp _
  -- the density is continuous on the closed ball
  have hcont : ContinuousOn (fun g : EuclideanSpace ℝ (Fin 2) =>
      ‖a 0‖ ^ 2 * blockDensity 0 (triple a) (tripleDrift a (lift e g))) {g | ‖g‖ ≤ δ} := by
    intro g hg
    refine ContinuousAt.continuousWithinAt (continuousAt_const.mul ?_)
    have hs : IsStrict (triple a) (tripleDrift a (lift e g)) := fun T h1 h2 =>
      (exponent_le_margin ha hmar (hperp' g) ((norm_lift he g).trans_le hg) T h1 h2).trans_lt
        (neg_lt_zero.mpr hδ)
    have hcrit (x : ℝ × ℝ) := exponent_triple_univ ha (frameShift_perp hperp x)
    rw [lift_eq_frameShift] at hs
    have h1 := (analyticAt_densityExtension (0 : Fin 3) (b := triple a) (fun j => ha0 _)
      ((1 / 2 : ℝ) • a 0) he hcrit (x₀ := (g 0, g 1)) hs).1.continuousAt
    have h2 : Continuous fun g : EuclideanSpace ℝ (Fin 2) => (((g 0 : ℝ) : ℂ), ((g 1 : ℝ) : ℂ)) :=
        by
      fun_prop
    have h3 : ContinuousAt (fun g : EuclideanSpace ℝ (Fin 2) =>
        (densityExtension 0 (triple a) ((1 / 2 : ℝ) • a 0) e
          (((g 0 : ℝ) : ℂ), ((g 1 : ℝ) : ℂ))).re) g :=
      Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := fun g :
        EuclideanSpace ℝ (Fin 2) => (((g 0 : ℝ) : ℂ), ((g 1 : ℝ) : ℂ))) h1 h2.continuousAt)
    refine h3.congr ?_
    have h4 : ∀ T : Finset (Fin 3), ∀ᶠ g' : EuclideanSpace ℝ (Fin 2) in 𝓝 g, T.Nonempty →
        T ≠ univ → subsetExponent (triple a) (tripleDrift a (lift e g')) T < 0 := fun T => by
      by_cases h5 : T.Nonempty ∧ T ≠ univ
      · have h6 : Continuous fun g' : EuclideanSpace ℝ (Fin 2) =>
            subsetExponent (triple a) (tripleDrift a (lift e g')) T :=
          ((((continuous_const.add (continuous_lift e)).inner continuous_const).const_mul 2).add
            continuous_const)
        have h7 : subsetExponent (triple a) (tripleDrift a (lift e g)) T < 0 := by
          rw [lift_eq_frameShift]
          exact hs T h5.1 h5.2
        filter_upwards [h6.continuousAt.eventually_lt_const h7] with g' hg' _ _
        exact hg'
      · exact Eventually.of_forall fun g' b₁ b₂ => absurd ⟨b₁, b₂⟩ h5
    filter_upwards [eventually_all.mpr h4] with g' hg'
    have h5 : IsStrict (triple a) (tripleDrift a (frameShift e (g' 0, g' 1))) := by
      rw [← lift_eq_frameShift]
      exact hg'
    have h6 := (analyticAt_densityExtension (0 : Fin 3) (b := triple a) (fun j => ha0 _)
      ((1 / 2 : ℝ) • a 0) he hcrit (x₀ := (g' 0, g' 1)) h5).2
    have h7 := congrArg Complex.re h6
    rw [Complex.ofReal_re] at h7
    rw [h7, lift_eq_frameShift]
    rfl
  have hball : {g : EuclideanSpace ℝ (Fin 2) | ‖g‖ ≤ δ} = Metric.closedBall 0 δ := by
    ext g
    simp
  have hclosed : IsClosed {g : EuclideanSpace ℝ (Fin 2) | ‖g‖ ≤ δ} := by
    rw [hball]
    exact Metric.isClosed_closedBall
  have hmeas : Measurable (planeAmplitude a e δ) := by
    have h1 := hcont.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const
      hclosed.measurableSet
    have h2 : planeAmplitude a e δ = Set.piecewise {g : EuclideanSpace ℝ (Fin 2) | ‖g‖ ≤ δ}
        (fun g => ‖a 0‖ ^ 2 * blockDensity 0 (triple a) (tripleDrift a (lift e g)))
          fun _ => (0 : ℝ) := by
      funext g
      by_cases h : ‖g‖ ≤ δ
      · rw [Set.piecewise_eq_of_mem _ _ _ (show g ∈ {g | ‖g‖ ≤ δ} from h), planeAmplitude, if_pos h]
      · rw [Set.piecewise_eq_of_notMem _ _ _ (show g ∉ {g | ‖g‖ ≤ δ} from h), planeAmplitude,
          if_neg h]
    rw [h2]
    exact h1
  obtain ⟨E, hEb⟩ := (hball ▸ isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ :
    IsCompact {g : EuclideanSpace ℝ (Fin 2) | ‖g‖ ≤ δ}).exists_bound_of_continuousOn hcont
  have hval {g : EuclideanSpace ℝ (Fin 2)} (hg : ‖g‖ ≤ δ) : planeAmplitude a e δ g =
      ‖a 0‖ ^ 2 * blockDensity 0 (triple a) (tripleDrift a (lift e g)) := if_pos hg
  have hL : 0 < ‖a 0‖ := norm_pos_iff.mpr (ha0 0)
  set W := ‖(1 / 2 : ℝ) • a 0‖ + δ with hW
  obtain ⟨C₁, c₁, hC₁, hc₁, H₁⟩ := exists_single_error (ha0 0) W
  obtain ⟨C₂, c₂, hC₂, hc₂, H₂⟩ := exists_blockBox_error (0 : Fin 3) (b := triple a)
    (fun j => ha0 _) W hδ hδ1
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hEb 0 (by simpa using hδ.le))
  refine ⟨δ, E, C₁ * C₂ + C₁ * (E / ‖a 0‖ ^ 2) + ‖a 0‖ ^ 2 * C₂, min c₁ c₂, hδ, hmar,
    by positivity, lt_min hc₁ hc₂, hmeas, fun g hg => by rw [hval hg]; exact hEb g hg,
    fun m g hg => ?_⟩
  have hξ := hperp' g
  have hn : ‖lift e g‖ ≤ δ := (norm_lift he g).trans_le hg
  obtain ⟨G, hG, hsum⟩ := sum_single_companions ha (singleBall ha hE)
    (fun σ l => diameterBall_weight_pos _ _) (fun σ => by
      rw [singleBall, diameterBall_cutDrift, cutDirection_front ha]) m
  rw [hsum _ hξ, hval hg]
  have x₁ := H₁ (-((1 / 2 : ℝ) • a 0) + lift e g)
    ((norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add le_rfl hn)) (by
      rw [inner_add_left, inner_neg_left, real_inner_smul_left, hξ, real_inner_self_eq_norm_sq]
      ring) (m ^ 2)
  have x₂ := H₂ (tripleDrift a (lift e g)) ((norm_add_le _ _).trans (add_le_add le_rfl hn))
    (exponent_triple_univ ha hξ) (exponent_le_margin ha hmar hξ hn) (m ^ 2) G hG
  have hm : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; rfl
  rw [hm] at x₁ x₂
  have hsq := sq_nonneg (m : ℝ)
  have hmin := lt_min hc₁ hc₂
  refine abs_mul_sub_mul_le (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ min c₁ c₂ * (m : ℝ) ^ 2 := by positivity
      linarith))
    (x₁.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hsq))) hC₁))
    (x₂.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hsq))) hC₂)) hC₁ hC₂
    (abs_of_nonneg (by positivity)).le ?_
  have h1 := hEb g hg
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ‖a 0‖ ^ 2)] at h1
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h1

end HearingTetrahedra.LowContactFormula
