import HearingTetrahedra.Wave.PoleMoment.PrincipalValue
import HearingTetrahedra.Wave.RowEvaluation.BaseMoment
import HearingTetrahedra.Wave.RowEvaluation.PoleSplit
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# A chart of the directions across the pole

Near an isolated closed ray with an optical difference of the azimuths, the transverse frequency
and the coordinate across the hyperplane of the pole are coordinates of the directions. In this
chart the principal value is taken in one real variable, after the integral over the transverse
frequency. The integral over the hyperplane is the integral over the slice at zero.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

/-- A chart of the directions in the ball of radius `ρ` about a direction `a` of the hyperplane of
the pole. Its coordinates are the transverse frequency and the coordinate across the hyperplane.
The phase of the closed path is affine in the position. -/
structure PoleSection (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point) (ν : Dir → Point)
    (M : Point × Dir → ℝ) (τ : ℝ) (a : Dir) (ρ : ℝ) (χ : Plane × ℝ → Dir) (J : Plane × ℝ → ℂ)
    (Ψ ζ : Plane × ℝ → ℝ) (ε : ℝ) : Prop where
  /-- The sign of the pole. -/
  sign : τ = 1 ∨ τ = -1
  /-- The centre lies on the hyperplane of the pole. -/
  centre : poleCoord τ a = 0
  /-- The directions are smooth. -/
  dir : ContDiff ℝ ∞ ν
  /-- The rest of the phase is smooth. -/
  shift : ContDiff ℝ ∞ M
  /-- The chart is smooth. -/
  chart : ContDiff ℝ ∞ χ
  /-- The density of the chart is smooth. -/
  jacobian : ContDiff ℝ ∞ J
  /-- The length of the closed path is smooth. -/
  length : ContDiff ℝ ∞ Ψ
  /-- The longitudinal difference is smooth. -/
  slope : ContDiff ℝ ∞ ζ
  /-- The last coordinate is the coordinate across the hyperplane. -/
  coord : ∀ x, χ x ∈ Metric.closedBall a ρ → poleCoord τ (χ x) = x.2
  /-- The ball is reached from a compact set. -/
  compact : ∃ C : Set (Plane × ℝ), IsCompact C ∧ ∀ x, χ x ∈ Metric.closedBall a ρ → x ∈ C
  /-- Change of variables. -/
  change : ∀ F : Dir → ℂ, Continuous F → (∀ d ∉ Metric.closedBall a ρ, F d = 0) →
    ∫ d, F d = ∫ x, J x * F (χ x)
  /-- The phase is affine in the position. -/
  phase : ∀ x, χ x ∈ Metric.closedBall a ρ → ∀ y t, dirPhase ν M (framePoint o p₀ (y, t))
    (framePoint o p₀ (y, t)) (χ x) = ⟪y, x.1⟫ + t * ζ x + Ψ x
  /-- The directions are unit vectors in the ball. -/
  unit : ∀ d ∈ Metric.closedBall a ρ, ‖ν d‖ = 1
  /-- The radius near the centre is positive. -/
  radius : 0 < ε
  /-- The directions are unit vectors near the centre. -/
  unit_near : ∀ x, ‖x‖ < ε → ‖ν (χ x)‖ = 1
  /-- The length is stationary in the transverse frequency at the centre. -/
  length_zero : ∀ e : Plane, fderiv ℝ Ψ 0 (e, 0) = 0
  /-- The longitudinal difference is stationary in the transverse frequency at the centre. -/
  slope_zero : ∀ e : Plane, fderiv ℝ ζ 0 (e, 0) = 0
  /-- The longitudinal difference vanishes at the closed directions near the centre. -/
  slope_closed : ∀ u, |u| < ε → ζ (0, u) = 0

/-- The reflection at the pole preserves the volume. -/
theorem measurePreserving_poleReflection {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) :
    MeasurePreserving (poleReflection τ) := by
  refine ⟨(continuous_poleReflection τ).measurable, ?_⟩
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, τ; 0, τ, 0]
  have h3 : A.det = -1 := by
    rcases hτ with rfl | rfl <;> simp [A, Matrix.det_fin_three]
  have h4 : poleReflection τ = Matrix.toLin' A := by
    funext d i
    rw [Matrix.toLin'_apply]
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, poleReflection]
  rw [h4, Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [h3]; norm_num), h3]
  simp

/-- The integral over the directions as an iterated integral: the coordinate across the
hyperplane of the pole is the outer variable. -/
theorem integral_pole_layers {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {F : Dir → ℂ} (hF : Continuous F)
    (hFc : HasCompactSupport F) :
    ∫ d, F d = ∫ t : ℝ, ∫ p : ℝ × ℝ, F ![p.1, p.2, τ * (p.2 - t)] := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have h3 : MeasurePreserving (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ)).symm)
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm
  let E : ℝ × (ℝ × ℝ) → Dir := fun q => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
    (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ)).symm q)
  have hE : MeasurePreserving E ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ)))
      volume := h1.comp h3
  have hEm : MeasurableEmbedding E := (MeasurableEquiv.measurableEmbedding _).comp
    ((MeasurableEmbedding.id).prodMap (MeasurableEquiv.measurableEmbedding _))
  have h6 (q : ℝ × (ℝ × ℝ)) : poleChart τ 1 (E q) = ![q.2.1, q.2.2, τ * (q.2.2 - q.1)] := by
    have h7 : E q = ![q.2.1, q.2.2, q.1] := by
      funext i
      fin_cases i <;> rfl
    rw [h7]
    simp [poleChart]
  let G : Dir → ℂ := fun d => F (poleChart τ 1 d)
  have hc : Continuous (poleChart τ 1) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [poleChart] <;> fun_prop
  let g : Dir → Dir := fun d => ![d 0, d 1, d 1 - τ * d 2]
  have hg : Continuous g := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [g] <;> fun_prop
  have hinv (d : Dir) : g (poleChart τ 1 d) = d := by
    funext i
    rcases hτ with rfl | rfl <;> fin_cases i <;> simp [poleChart, g]
  have hGc : HasCompactSupport G := by
    refine HasCompactSupport.intro (hFc.isCompact.image hg) fun d hd => ?_
    by_contra h
    exact hd ⟨poleChart τ 1 d, subset_tsupport F h, hinv d⟩
  have hGi : Integrable G := (hF.comp hc).integrable_of_hasCompactSupport hGc
  have h4 : ∫ d, F d = ∫ d, G d := by
    have h5 := integral_poleChart hτ one_pos F
    rwa [Complex.ofReal_one, one_mul] at h5
  rw [h4, ← hE.integral_comp hEm G,
    integral_prod (fun q => G (E q)) ((hE.integrable_comp_emb hEm).mpr hGi)]
  simp only [G, h6]

namespace PoleSection

variable {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point} {ν : Dir → Point}
  {M : Point × Dir → ℝ} {τ : ℝ} {a : Dir} {ρ : ℝ} {χ : Plane × ℝ → Dir} {J : Plane × ℝ → ℂ}
  {Ψ ζ : Plane × ℝ → ℝ} {ε : ℝ}

/-- A density in the ball gives a density with compact support in the chart, also after the
reflection of the last coordinate. -/
theorem exists_compact (h : PoleSection o p₀ ν M τ a ρ χ J Ψ ζ ε) :
    ∃ C : Set (Plane × ℝ), IsCompact C ∧ ∀ F : Dir → ℂ, (∀ d ∉ Metric.closedBall a ρ, F d = 0) →
      ∀ x ∉ C, J x * F (χ x) = 0 ∧ J (x.1, -x.2) * F (χ (x.1, -x.2)) = 0 := by
  obtain ⟨C, hC, h1⟩ := h.compact
  let R : Plane × ℝ → Plane × ℝ := fun x => (x.1, -x.2)
  have hR : Continuous R := by fun_prop
  refine ⟨C ∪ R '' C, hC.union (hC.image hR), fun F hF x hx => ?_⟩
  have h2 (x : Plane × ℝ) (hx : x ∉ C) : J x * F (χ x) = 0 := by
    rw [hF _ fun h3 => hx (h1 x h3), mul_zero]
  refine ⟨h2 x fun h3 => hx (Or.inl h3), h2 _ fun h3 => hx (Or.inr ⟨_, h3, ?_⟩)⟩
  simp [R]

/-- **The principal value in the chart.** -/
theorem principal_value (h : PoleSection o p₀ ν M τ a ρ χ J Ψ ζ ε) {S : Dir → ℂ}
    (hS : Continuous S) (hs : ∀ d ∉ Metric.closedBall a ρ, S d = 0) {Λ Λ' : ℝ} (hΛ : 0 ≤ Λ)
    (hL : ∀ d d', ‖S d - S d'‖ ≤ Λ * ‖d - d'‖) (hΛ' : 0 ≤ Λ')
    (hL' : ∀ x x', ‖J x * S (χ x) - J x' * S (χ x')‖ ≤ Λ' * ‖x - x'‖) :
    ∫ d, (S d - S (poleReflection τ d)) / (2 * (poleCoord τ d : ℂ)) =
      poleValue fun v => ∫ w, J (w, v) * S (χ (w, v)) := by
  obtain ⟨C, hC, hz⟩ := h.exists_compact
  replace hz := hz S hs
  let T : Plane × ℝ → ℂ := fun x => J x * S (χ x)
  let R : Plane × ℝ → Plane × ℝ := fun x => (x.1, -x.2)
  have hT : Continuous T := h.jacobian.continuous.mul (hS.comp h.chart.continuous)
  have hTc : HasCompactSupport T := HasCompactSupport.intro hC fun x hx => (hz x hx).1
  have hTi : Integrable T ((volume : Measure Plane).prod volume) :=
    hT.integrable_of_hasCompactSupport hTc
  have hSc : HasCompactSupport S := HasCompactSupport.intro (isCompact_closedBall a ρ) hs
  have hR : MeasurePreserving R ((volume : Measure Plane).prod volume)
      ((volume : Measure Plane).prod volume) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hpole : Continuous (poleCoord τ) := by
    unfold poleCoord
    fun_prop
  have h1 := tendsto_principal (measurePreserving_poleReflection h.sign) hpole.measurable
    (poleCoord_reflection h.sign) (hS.integrable_of_hasCompactSupport hSc) (Λ := Λ)
    (fun d => (hL _ _).trans (mul_le_mul_of_nonneg_left (norm_sub_reflection h.sign d) hΛ))
    (K := Metric.closedBall a ρ) Metric.isClosed_closedBall.measurableSet
    (isCompact_closedBall a ρ).measure_lt_top.ne
    fun d hd => ⟨hs d hd, hs _ fun h2 => hd (reflection_mem h.sign h.centre h2)⟩
  have hpair (x : Plane × ℝ) : ‖T x - T (R x)‖ ≤ 2 * Λ' * |x.2| := by
    refine (hL' x (R x)).trans_eq ?_
    have h3 : x - R x = ((0 : Plane), 2 * x.2) := by
      refine Prod.ext (sub_self _) ?_
      change x.2 - -x.2 = _
      ring
    rw [h3, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs, abs_mul,
      abs_two]
    ring
  have h2 := tendsto_principal hR measurable_snd (fun x => rfl) hTi hpair hC.measurableSet
    hC.measure_lt_top.ne hz
  have h3 : ∀ᶠ e : ℝ in 𝓝[>] 0, ∫ d, S d * (softInverse e (poleCoord τ d) : ℂ) =
      ∫ x, T x * (softInverse e x.2 : ℂ) ∂((volume : Measure Plane).prod volume) := by
    filter_upwards [self_mem_nhdsWithin] with e he
    refine (h.change (fun d => S d * (softInverse e (poleCoord τ d) : ℂ))
      (hS.mul (Complex.continuous_ofReal.comp ((continuous_softInverse he).comp hpole)))
        fun d hd => by simp [hs d hd]).trans ?_
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : χ x ∈ Metric.closedBall a ρ
    · simp only [T, h.coord x hx, mul_assoc]
    · simp only [T, hs _ hx, zero_mul, mul_zero]
  rw [tendsto_nhds_unique (h1.congr' h3) h2]
  have hm : Measurable fun x : Plane × ℝ => (T x - T (R x)) / (2 * (x.2 : ℂ)) :=
    (hT.sub (hT.comp (by fun_prop))).measurable.div
      (measurable_const.mul (Complex.measurable_ofReal.comp measurable_snd))
  have hi : Integrable (fun x : Plane × ℝ => (T x - T (R x)) / (2 * (x.2 : ℂ)))
      ((volume : Measure Plane).prod volume) := by
    refine Integrable.mono' (g := C.indicator fun _ => Λ')
      ((integrable_indicator_iff hC.measurableSet).mpr
        (integrableOn_const hC.measure_lt_top.ne)) hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx, norm_div]
      have h4 : ‖(2 * (x.2 : ℂ))‖ = 2 * |x.2| := by simp
      rw [h4]
      exact div_le_of_le_mul₀ (by positivity) hΛ' ((hpair x).trans_eq (by ring))
    · rw [indicator_of_notMem hx]
      have h4 : T x - T (R x) = 0 := by
        rw [show T x = 0 from (hz x hx).1, show T (R x) = 0 from (hz x hx).2, sub_zero]
      rw [h4, zero_div, norm_zero]
  rw [integral_prod_symm _ hi]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have hslice (v : ℝ) : Integrable fun w : Plane => T (w, v) := by
    refine (hT.comp (by fun_prop : Continuous fun w : Plane =>
      (w, v))).integrable_of_hasCompactSupport (HasCompactSupport.intro
        (hC.image continuous_fst) fun w hw => (hz (w, v) fun h5 => hw ⟨_, h5, rfl⟩).1)
  change ∫ w, (T (w, v) - T (w, -v)) / (2 * (v : ℂ)) = _
  rw [integral_div, integral_sub (hslice v) (hslice (-v))]

/-- **The integral over the hyperplane of the pole in the chart.** -/
theorem integral_plane (h : PoleSection o p₀ ν M τ a ρ χ J Ψ ζ ε) {F : Dir → ℂ}
    (hF : Continuous F) (hs : ∀ d ∉ Metric.closedBall a ρ, F d = 0) :
    ∫ p : ℝ × ℝ, F (polePlane τ p) = ∫ w, J (w, 0) * F (χ (w, 0)) := by
  obtain ⟨C, hC, hz⟩ := h.exists_compact
  replace hz := hz F hs
  have hpole : Continuous (poleCoord τ) := by
    unfold poleCoord
    fun_prop
  let E : ℝ → ℝ × ℝ → Dir := fun t p => ![p.1, p.2, τ * (p.2 - t)]
  have hE : Continuous fun z : ℝ × (ℝ × ℝ) => E z.1 z.2 := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [E] <;> fun_prop
  let T : Plane × ℝ → ℂ := fun x => J x * F (χ x)
  have hT : Continuous T := h.jacobian.continuous.mul (hF.comp h.chart.continuous)
  let K : Set (ℝ × ℝ) := Metric.closedBall (a 0, a 1) ρ
  let A : ℝ → ℂ := fun t => ∫ p, F (E t p)
  let B : ℝ → ℂ := fun t => ∫ w, T (w, t)
  have hA : Continuous A := by
    have h1 : A = fun t => ∫ p in K, F (E t p) := by
      funext t
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => hs _ fun h2 => hp ?_).symm
      rw [Metric.mem_closedBall] at h2 ⊢
      exact max_le ((dist_le_pi_dist _ _ 0).trans h2) ((dist_le_pi_dist _ _ 1).trans h2)
    rw [h1]
    exact continuous_parametric_integral_of_continuous (f := fun t p => F (E t p)) (hF.comp hE)
      (isCompact_closedBall _ _)
  have hB : Continuous B := by
    have h1 : B = fun t => ∫ w in Prod.fst '' C, T (w, t) := by
      funext t
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw =>
        (hz (w, t) fun h5 => hw (mem_image_of_mem Prod.fst h5)).1).symm
    rw [h1]
    exact continuous_parametric_integral_of_continuous (f := fun (t : ℝ) (w : Plane) => T (w, t))
      (hT.comp continuous_swap) (hC.image continuous_fst)
  have hAB : A = B := by
    refine (hA.ae_eq_iff_eq (volume : Measure ℝ) hB).mp
      (ae_eq_of_integral_contDiff_smul_eq hA.locallyIntegrable hB.locallyIntegrable
        fun g hg hgc => ?_)
    let G : Dir → ℂ := fun d => (g (poleCoord τ d) : ℂ) * F d
    have hG : Continuous G := (Complex.continuous_ofReal.comp (hg.continuous.comp hpole)).mul hF
    have hG0 : ∀ d ∉ Metric.closedBall a ρ, G d = 0 := fun d hd => by simp [G, hs d hd]
    have h1 := integral_pole_layers h.sign hG (HasCompactSupport.intro (isCompact_closedBall a ρ)
      hG0)
    have h2 (t : ℝ) (p : ℝ × ℝ) : poleCoord τ (E t p) = t := by
      rcases h.sign with rfl | rfl <;> simp [E, poleCoord]
    have h3 : ∫ t, g t • A t = ∫ d, G d := by
      rw [h1]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      change g t • A t = ∫ p, (g (poleCoord τ (E t p)) : ℂ) * F (E t p)
      simp only [h2, integral_const_mul, Complex.real_smul, A]
    have hTi : Integrable (fun x : Plane × ℝ => (g x.2 : ℂ) * T x)
        ((volume : Measure Plane).prod volume) :=
      ((Complex.continuous_ofReal.comp (hg.continuous.comp continuous_snd)).mul
        hT).integrable_of_hasCompactSupport (HasCompactSupport.intro hC fun x hx => by
          simp [T, (hz x hx).1])
    have h4 : ∫ d, G d = ∫ x, (g x.2 : ℂ) * T x ∂((volume : Measure Plane).prod volume) := by
      refine (h.change G hG hG0).trans (integral_congr_ae (ae_of_all _ fun x => ?_))
      by_cases hx : χ x ∈ Metric.closedBall a ρ
      · simp only [G, T, h.coord x hx]
        ring
      · simp only [G, T, hs _ hx, mul_zero]
    rw [h3, h4, integral_prod_symm _ hTi]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [integral_const_mul, Complex.real_smul, B]
  have h5 (p : ℝ × ℝ) : E 0 p = polePlane τ p := by simp [E, polePlane]
  have h6 := congrFun hAB 0
  simpa only [A, B, h5, T] using h6

end PoleSection

end HearingTetrahedra.Wave.PoleMoment
