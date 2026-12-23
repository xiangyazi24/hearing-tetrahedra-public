import HearingTetrahedra.BridgeGerm.CompleteGerm
import HearingTetrahedra.HeatTrace.BridgeReading
import HearingTetrahedra.InsertionGerm.RelabelledSteps
import HearingTetrahedra.LowContactFormula.PairAssembly

/-!
# The coefficient formula for two complementary pairs

The even coefficients of the bridge moments of a tetrahedron whose largest cumulative ball
has the common resultant of two complementary pairs as diameter are the Gaussian moments of
the circle mean of the two explicit pair profiles.
-/

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

open TetraGram CumulativeOrders ContactTypes LowContact LowContactGerm BridgeLaw BridgeGerm
  GermFormula.BlockAmplitude InsertionGerm HeatPairs

/-! ### Analyticity of the circle mean -/

/-- The circle mean of two pair profiles is analytic at the origin. -/
theorem analyticAt_pairMean {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (P : PairChart v σ) : AnalyticAt ℝ (pairMean v σ) 0 := by
  rw [pairMean_eq]
  have hν := pairNu_mem hv P
  have htame (θ₀ : ℝ) : ∃ T, Tame T ((0 : ℝ) : ℂ) θ₀ ∧ ∀ᶠ p in 𝓝 (0 : ℝ) ×ˢ 𝓝 θ₀,
      pairProduct (pairNu v σ) (pairGamma v σ) (skewAngle v σ) p.1 p.2 = T p.1 p.2 := by
    have h (j : Fin 2) (φ : ℝ) :
        AnalyticAt ℂ (wallFactor (pairNu v σ j) (pairGamma v σ j))
          (((0 : ℝ) : ℂ) * (Real.cos φ : ℝ)) := by
      have h1 := wallFactor_analyticAt (hν j).1 (hν j).2 (pairGamma v σ j) (y := 0)
        (by rw [abs_zero]; exact pole_pos (hν j).1 (hν j).2)
      rw [Complex.ofReal_zero] at h1
      rwa [Complex.ofReal_zero, zero_mul]
    refine ⟨_, (tame_comp (g := wallFactor (pairNu v σ 0) (pairGamma v σ 0))
      (Φ := fun w θ => w * Real.cos θ) (h 0 θ₀) (by fun_prop) fun θ => by fun_prop).mul
        (tame_comp (g := wallFactor (pairNu v σ 1) (pairGamma v σ 1))
          (Φ := fun w θ => w * Real.cos (θ - skewAngle v σ)) (h 1 _) (by fun_prop)
            fun θ => by fun_prop), Eventually.of_forall fun _ => rfl⟩
  obtain ⟨A, hA, eA⟩ := good_of_tame (l := 𝓝 (0 : ℝ)) le_rfl Real.two_pi_pos.le
    fun θ₀ _ => htame θ₀
  have h1 : AnalyticAt ℝ (fun w : ℝ => (2 * Real.pi)⁻¹ * (A w).re) 0 :=
    analyticAt_const.mul hA.re_ofReal
  refine h1.congr ?_
  filter_upwards [eA] with w hw
  unfold circleMean
  have h2 := Complex.reCLM.intervalIntegral_comp_comm hw.1
  simp only [Complex.reCLM_apply] at h2
  rw [h2, hw.2]

/-! ### The remaining orders -/

/-- The orders which interlace the pairs have smaller balls. -/
private theorem exists_interlaced_ball {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (P : PairChart v σ) (τ : Equiv.Perm (Fin 3)) (hτ : τ ∉ pairOrders) :
    ∃ B : EnclosingBall fun l : Fin (3 + 1) => orderPoint (labelledStep v σ) τ l,
      B.radius < ‖labelledStep v σ 0 + labelledStep v σ 1‖ / 2 := by
  obtain ⟨p, rfl⟩ := orientedOrder_bijective.2 τ
  have hp : p.1 = 2 := by
    revert p
    decide
  let g := fun k => Classical.choice (row_exists (cumulativeOrdersOfSteps (steps v ∘ σ) k))
  refine ⟨orientedStepBall hv σ g p, ?_⟩
  have h₁ := P.first.le
  have h₂ := P.second.le
  have e3 : steps v (σ 0) + steps v (σ 1) - -steps v (σ 2) = -steps v (σ 3) := by
    rw [eq_neg_iff_add_eq_zero, ← relabel_balance v σ]
    abel
  have hx := (midpoint_inner_le_iff (steps v (σ 0)) (steps v (σ 0) + steps v (σ 1))).mpr
    (by rwa [add_sub_cancel_left])
  have hy := (midpoint_inner_le_iff (-steps v (σ 2)) (steps v (σ 0) + steps v (σ 1))).mpr
    (by rwa [e3, inner_neg_neg])
  have h2 : (g 2).radius < ‖steps v (σ 0) + steps v (σ 1)‖ / 2 :=
    diameter_gap_physical PlanarComparison.diameter_comparison (chart_indep_rows v hv σ 0) hx hy
      (g 2).minimum
  have hV := volume_pos v hv
  rw [radius_orientedStepBall, hp, labelledStep_eq, labelledStep_eq, ← smul_add, norm_smul,
    Real.norm_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  refine h2.trans_le (le_of_eq ?_)
  field_simp

/-- **Coefficient formula for two complementary pairs**, from the two limits of the planar
crossing. -/
theorem pairMeanFormula_of_limits (hr : PlanarRecordLimit) (hk : PlanarKernelLimit) :
    PairMeanFormula := by
  intro v c σ hv _ hc P
  have hV := volume_pos v hv
  set s := (3 * TetraGram.volume v)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have ha (i : Fin 4) : labelledStep v σ i = s • steps v (σ i) := labelledStep_eq v σ i
  have hR : Rigidity.cumulativeRadius v = ‖labelledStep v σ 0 + labelledStep v σ 1‖ / 2 := by
    have h1 := rawMaximum_of_pair hv σ P.first.le P.second.le
    have h2 : Rigidity.cumulativeRadius v = rawMaximum v / (3 * TetraGram.volume v) := rfl
    rw [ha, ha, ← smul_add, norm_smul, Real.norm_of_nonneg hs0.le, ← h1, h2, hs]
    ring
  have hR0 := radius_pos_of_pair hv P
  have hin (i j : Fin 4) : ⟪labelledStep v σ i, labelledStep v σ j⟫ =
      s ^ 2 * ⟪steps v (σ i), steps v (σ j)⟫ := by
    rw [ha, ha, real_inner_smul_left, real_inner_smul_right]
    ring
  have hnorm (i : Fin 4) : ‖labelledStep v σ i‖ ^ 2 = s ^ 2 * ‖steps v (σ i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hin, real_inner_self_eq_norm_sq]
  have hgram (i j : Fin 4) : gramMinor (labelledStep v σ i) (labelledStep v σ j) = s ^ 4 *
      (‖steps v (σ i)‖ ^ 2 * ‖steps v (σ j)‖ ^ 2 - ⟪steps v (σ i), steps v (σ j)⟫ ^ 2) := by
    rw [gramMinor, hnorm, hnorm, hin]
    ring
  have hgram0 {i j : Fin 4} (hij : i ≠ j) :
      0 < gramMinor (labelledStep v σ i) (labelledStep v σ j) := by
    rw [hgram]
    exact mul_pos (by positivity) (minor_pos hv (σ.injective.ne hij))
  have hskew : skewCosSq (labelledStep v σ 0) (labelledStep v σ 1) (labelledStep v σ 2)
      (labelledStep v σ 3) = skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2))
        (steps v (σ 3)) := by
    have g1 := hgram 0 1
    have g2 := hgram 2 3
    rw [gramMinor] at g1 g2
    rw [skewCosSq, g1, g2, hin, hin, hin, hin, skewCosSq]
    have h8 : s ^ 8 ≠ 0 := by positivity
    refine Eq.trans ?_ (mul_div_mul_left _ _ h8)
    congr 1 <;> ring
  have hopen (i j : Fin 4) : reciprocalOpening (labelledStep v σ i) (labelledStep v σ j) =
      reciprocalOpening (steps v (σ i)) (steps v (σ j)) := by
    rw [reciprocalOpening, reciprocalOpening, ha, ha,
      InnerProductGeometry.angle_smul_smul hs0.ne']
  have hread (J : ℕ) :
      ExpandsThrough (normalizedMoment (labelledStep v σ) (Rigidity.cumulativeRadius v)) c J := by
    refine expandsThrough_of_reading ?_
    simp only [labelledStep, normalizedMoment_relabel]
    rw [funext (normalizedMoment_faceStep v hv), ← funext (HeatTrace.heat_readings hv).2.2]
    exact hc J
  have hmean (w : ℝ) : pairMean v σ w = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      pairDensity (labelledStep v σ 0) (labelledStep v σ 1) (w * Real.cos θ) *
        pairDensity (labelledStep v σ 2) (labelledStep v σ 3)
          (w * Real.cos (θ - Real.arccos √(skewCosSq (labelledStep v σ 0) (labelledStep v σ 1)
            (labelledStep v σ 2) (labelledStep v σ 3)))) := by
    rw [hskew, ha, ha, ha, ha, pairDensity_smul _ _ hs0, pairDensity_smul _ _ hs0]
    rfl
  have hν := pairNu_mem hv P
  rw [hR] at hread hR0 ⊢
  refine pair_coefficients hr hk (sum_labelledStep hv σ) (labelledStep_ne_zero hv σ)
    (linearIndependent_labelledStep hv σ) ?_ ?_ (hgram0 (by decide)) (hgram0 (by decide)) ?_ ?_
    (exists_interlaced_ball hv P) hread (analyticAt_pairMean hv P) hmean
  · rw [hin]
    exact mul_pos (by positivity) P.first
  · rw [hin]
    exact mul_pos (by positivity) P.second
  · rw [hopen]
    exact hν 0
  · rw [hopen]
    exact hν 1

end HearingTetrahedra.LowContactFormula
