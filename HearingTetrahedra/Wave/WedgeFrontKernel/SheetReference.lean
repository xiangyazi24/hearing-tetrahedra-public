import HearingTetrahedra.Wave.LocalModel.WedgeGeometry
import HearingTetrahedra.Wave.WedgeFrontKernel.HyperbolicDifference

/-!
# The sheets of the front kernel near two reference points

For two points near the reference points, one sheet of the front kernel agrees with the integral
over hyperbolic paths of the corresponding relative azimuth up to every power of the frequency.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The parameters of the broken line at the reference points. -/
def baseParam (r r' Z ψ φ σ : ℝ) : FrontParam := (r, r', Z, ψ - σ * φ)

/-- The projection of a point to the plane orthogonal to the edge is continuous. -/
theorem continuous_plane : Continuous planePart := by
  unfold planePart
  fun_prop

/-- The parameters of the broken line at the reference points. -/
theorem pairParam_base {ψ φ : ℝ} (σ : ℝ) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hψ : ψ ∈ Ioo 0 Real.pi) (hφ : φ ∈ Ioo 0 Real.pi) {x₀ y₀ : Point}
    (hx : planePart x₀ = (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))
    (hy : planePart y₀ = (r' : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) :
    pairParam ψ φ σ x₀ y₀ = (baseParam r r' (x₀ 2 - y₀ 2) ψ φ σ, ((0 : ℝ), (0 : ℝ))) := by
  have h (s t : ℝ) (hs : 0 < s) (ht : t ∈ Ioo 0 Real.pi) :
      ‖(s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = s ∧
        Complex.arg ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) = t := by
    constructor
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs.le]
    · rw [Complex.exp_mul_I]
      exact Complex.arg_mul_cos_add_sin_mul_I hs ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩
  obtain ⟨a1, a2⟩ := h r ψ hr hψ
  obtain ⟨b1, b2⟩ := h r' φ hr' hφ
  rw [pairParam, hx, hy, a1, a2, b1, b2, baseParam, sub_self, sub_self]

/-- The parameters of the broken line depend continuously on two points off the edge. -/
theorem continuousAt_pairParam (ψ φ σ : ℝ) {x₀ y₀ : Point}
    (hx : planePart x₀ ∈ Complex.slitPlane) (hy : planePart y₀ ∈ Complex.slitPlane) :
    ContinuousAt (fun z : Point × Point => pairParam ψ φ σ z.1 z.2) (x₀, y₀) := by
  have c1 : Continuous fun z : Point × Point => planePart z.1 :=
    continuous_plane.comp continuous_fst
  have c2 : Continuous fun z : Point × Point => planePart z.2 :=
    continuous_plane.comp continuous_snd
  have a1 : ContinuousAt (fun z : Point × Point => Complex.arg (planePart z.1)) (x₀, y₀) :=
    ContinuousAt.comp (f := fun z : Point × Point => planePart z.1)
      (Complex.continuousAt_arg hx) c1.continuousAt
  have a2 : ContinuousAt (fun z : Point × Point => Complex.arg (planePart z.2)) (x₀, y₀) :=
    ContinuousAt.comp (f := fun z : Point × Point => planePart z.2)
      (Complex.continuousAt_arg hy) c2.continuousAt
  have c3 : Continuous fun z : Point × Point => z.1 2 - z.2 2 := by fun_prop
  exact (c1.norm.continuousAt.prodMk (c2.norm.continuousAt.prodMk (c3.continuousAt.prodMk
    (a1.sub (continuousAt_const.mul a2))))).prodMk
      ((a1.sub continuousAt_const).prodMk (a2.sub continuousAt_const))

/-- The length of the straight path at the reference points. -/
theorem straightLength_base (r r' Z ψ φ σ : ℝ) :
    straightLength (baseParam r r' Z ψ φ σ) = Real.sqrt ((r + r') ^ 2 + Z ^ 2) := by
  rw [straightLength]
  congr 1
  simp only [lengthSquare, baseParam]
  ring

/-- The direction of the straight path at the reference points. -/
theorem sinePoint_base {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (Z ψ φ σ : ℝ) :
    sinePoint (straightLatitude (baseParam r r' Z ψ φ σ)) 0 0 =
      ![Z / straightLength (baseParam r r' Z ψ φ σ), 0, 0] := by
  obtain ⟨e1, -⟩ := straightLatitude_spec (p := baseParam r r' Z ψ φ σ) hr hr'
  have h0 : straightLength (baseParam r r' Z ψ φ σ) ≠ 0 := (straightLength_pos hr hr').ne'
  have e2 : Real.sin (straightLatitude (baseParam r r' Z ψ φ σ)) =
      Z / straightLength (baseParam r r' Z ψ φ σ) := by
    rw [eq_div_iff h0, mul_comm]
    exact e1
  rw [sinePoint, e2, Real.sin_zero, mul_zero]

/-- The relative azimuths are small near the reference points. -/
theorem eventually_small_azimuth (p : FrontParam) {e : ℝ} (he : 0 < e) :
    ∀ᶠ w : DirectionParam in 𝓝 (p, ((0 : ℝ), (0 : ℝ))), |w.2.1| < e ∧ |w.2.2| < e := by
  have c1 : Continuous fun w : DirectionParam => |w.2.1| := by fun_prop
  have c2 : Continuous fun w : DirectionParam => |w.2.2| := by fun_prop
  have d1 := c1.tendsto (p, ((0 : ℝ), (0 : ℝ)))
  have d2 := c2.tendsto (p, ((0 : ℝ), (0 : ℝ)))
  simp only [abs_zero] at d1 d2
  exact (d1.eventually_lt_const he).and (d2.eventually_lt_const he)

/-- The direction cutoff is one near the critical point. -/
theorem pairCutoff_eventuallyEq_one (σ : ℝ) (p : FrontParam) {b : (Fin 3 → ℝ) → ℝ}
    (hb : b =ᶠ[𝓝 (sinePoint (straightLatitude p) 0 0)] 1) :
    pairCutoff σ b =ᶠ[𝓝 ((p, ((0 : ℝ), (0 : ℝ))), criticalPoint p)] 1 := by
  have c1 : Continuous fun z : DirectionParam × Direction =>
      sinePoint z.2.2.1 (z.1.2.1 + z.2.2.2) (z.1.2.2 + σ * (z.2.2.2 - z.2.1)) :=
    (contDiff_sinePoint (by fun_prop) (by fun_prop) (by fun_prop)).continuous
  have c2 := c1.tendsto ((p, ((0 : ℝ), (0 : ℝ))), criticalPoint p)
  simp only [criticalPoint, add_zero, sub_zero, mul_zero] at c2
  exact c2.eventually hb

/-- The property of the angle cutoff with respect to the direction cutoffs. -/
def DirectionAdapted (σ : ℝ) (κ : Direction → ℝ) (d : Fin 3 → ℝ) (ε : ℝ) : Prop :=
  ∀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
    ∀ α' ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ‖sinePoint θ α α' - d‖ < ε →
      ∀ a a' : ℝ, |a| < ε → |a'| < ε → κ ((α - a) - σ * (α' - a'), θ, α - a) = 1

/-- The conditions of the passage to broken lines hold near the reference points. -/
theorem eventually_sheet {ν ψ φ σ : ℝ} {p₀ : FrontParam} {κ : Direction → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (hκs : tsupport κ ⊆ cutoffRegion ν p₀)
    {d : Fin 3 → ℝ} {ε : ℝ} (hε : 0 < ε) (had : DirectionAdapted σ κ d ε)
    {b : (Fin 3 → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b) (hbt : tsupport b ⊆ Metric.ball d ε)
    {x₀ y₀ : Point} (hm : ContinuousAt (fun z : Point × Point => pairParam ψ φ σ z.1 z.2) (x₀, y₀))
    (h0 : pairParam ψ φ σ x₀ y₀ = (p₀, ((0 : ℝ), (0 : ℝ)))) :
    ∀ᶠ z in 𝓝 (x₀, y₀), SheetRegular ψ φ σ κ b z.1 z.2 ∧
      ∀ K, Continuous (lineIntegrand ν ψ φ σ κ b K z.1 z.2) := by
  have k1 := eventually_small_azimuth p₀ (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2))
  have k2 := eventually_integrable_piece (m₀ := ((0 : ℝ), (0 : ℝ))) hκ hκc hκs
  rw [← h0] at k1 k2
  filter_upwards [hm.eventually k1, hm.eventually k2] with z hz1 hz2
  obtain ⟨a1, a2⟩ := hz1
  refine ⟨⟨a1.trans_le (min_le_right _ _), a2.trans_le (min_le_right _ _), ?_⟩, fun K => ?_⟩
  · intro θ hθ α hα α' hα' hne
    refine had θ hθ α hα α' hα' ?_ _ _ (a1.trans_le (min_le_left _ _))
      (a2.trans_le (min_le_left _ _))
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp (hbt (subset_tsupport b hne))
  · have hB : Continuous fun q : Direction => pairCutoff σ b (pairParam ψ φ σ z.1 z.2, q) :=
      (contDiff_pairCutoff σ hb).continuous.comp (continuous_const.prodMk continuous_id)
    exact (hz2 K _ hB).1

/-- The comparison of the hyperbolic paths with one sheet of the front kernel, for given
cutoffs. -/
def SheetComparison (ν ψ φ σ : ℝ) (κ : Direction → ℝ) (ρ : ℝ → ℝ) (b : (Fin 3 → ℝ) → ℝ)
    (x₀ y₀ : Point) : Prop :=
  (∀ᶠ z in 𝓝 (x₀, y₀), SheetRegular ψ φ σ κ b z.1 z.2 ∧
    ∀ K, Continuous (lineIntegrand ν ψ φ σ κ b K z.1 z.2)) ∧
  RapidNear (x₀, y₀) fun z K => hyperbolicSide ν ρ (pairParam ψ φ σ z.1 z.2).1 K -
    Complex.I * ((K ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
      directionPiece ν κ (pairCutoff σ b) (pairParam ψ φ σ z.1 z.2) K

/-- There is an angle cutoff for which the comparison holds with every time cutoff and every
direction cutoff in small windows. -/
theorem exists_sheet {ν ψ φ σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p₀ : FrontParam} (hr : 0 < p₀.1)
    (hr' : 0 < p₀.2.1) (hs : RegularAzimuth ν p₀.2.2.2) {x₀ y₀ : Point}
    (hm : ContinuousAt (fun z : Point × Point => pairParam ψ φ σ z.1 z.2) (x₀, y₀))
    (hb : pairParam ψ φ σ x₀ y₀ = (p₀, ((0 : ℝ), (0 : ℝ)))) :
    ∃ κ : Direction → ℝ, HasCompactSupport κ ∧
      (∀ q ∈ tsupport κ, |q.2.1| < Real.pi / 2 ∧ |q.2.2| < 1 ∧ |q.2.2 - q.1| < 1) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ Ioi 0 →
        tsupport ρ ⊆ Ioo (straightLength p₀ - ε) (straightLength p₀ + ε) →
        ρ =ᶠ[𝓝 (straightLength p₀)] 1 → ∀ b : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ b →
          tsupport b ⊆ Metric.ball (sinePoint (straightLatitude p₀) 0 0) ε →
          b =ᶠ[𝓝 (sinePoint (straightLatitude p₀) 0 0)] 1 →
            SheetComparison ν ψ φ σ κ ρ b x₀ y₀ := by
  obtain ⟨κ, hκ, hκc, hκs, ε, hε, h1, h2⟩ := exists_angle_cutoff hr hr' hs hσ
  refine ⟨κ, hκc, fun q hq => ⟨(hκs hq).1, (hκs hq).2.1, (hκs hq).2.2.1⟩, ε, hε, ?_⟩
  intro ρ hρ hρc hρ0 hρs hρ1 b hbs hbt hb1
  refine ⟨eventually_sheet hκ hκc hκs hε h2 hbs hbt hm hb, ?_⟩
  have hκ1 : ∀ᶠ p in 𝓝 p₀, ∀ q ∈ directionBox, directionPhase p q ∈ tsupport ρ → κ q = 1 := by
    filter_upwards [h1] with p hp q hq hpq
    refine hp q hq (abs_lt.mpr ?_)
    obtain ⟨a1, a2⟩ := hρs hpq
    exact ⟨by linarith, by linarith⟩
  have h3 := rapidNear_sheet (m₀ := ((0 : ℝ), (0 : ℝ))) hr hr' hs hκ hκc hκs hρ hρc hρ0
    hρ1 hκ1 (contDiff_pairCutoff σ hbs) (pairCutoff_eventuallyEq_one σ _ hb1)
  exact h3.comp hm hb

/-- Regularity of an azimuth is an open condition. -/
theorem eventually_regularAzimuth {X : Type*} [TopologicalSpace X] {ν : ℝ} {f : X → ℝ} {x : X}
    (hf : ContinuousAt f x) (h : RegularAzimuth ν (f x)) : ∀ᶠ y in 𝓝 x, RegularAzimuth ν (f y) := by
  have h1 : ∀ᶠ s in 𝓝 (f x), RegularAzimuth ν s := (isOpen_regularAzimuth ν).mem_nhds h
  exact hf.eventually h1

/-- Regular azimuths near the reference points. -/
theorem eventually_regular {ν ψ φ σ s : ℝ} {x₀ y₀ : Point}
    (hm : ContinuousAt (fun z : Point × Point => pairParam ψ φ σ z.1 z.2) (x₀, y₀))
    (h0 : (pairParam ψ φ σ x₀ y₀).1.2.2.2 = s) (hs : RegularAzimuth ν s) :
    ∀ᶠ z in 𝓝 (x₀, y₀), RegularAzimuth ν (pairParam ψ φ σ z.1 z.2).1.2.2.2 := by
  subst h0
  have h1 : ContinuousAt (fun z : Point × Point => (pairParam ψ φ σ z.1 z.2).1.2.2.2) (x₀, y₀) :=
    hm.fst.snd.snd.snd
  exact eventually_regularAzimuth h1 hs

/-- The pairs of points of a wedge with bounded radii form a neighbourhood of a pair of
interior points. -/
theorem wedgePairs_mem_nhds {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {x₀ y₀ : Point}
    (hx : x₀ ∈ wedgeSet β) (hy : y₀ ∈ wedgeSet β) (hx0 : 0 < ‖planePart x₀‖)
    (hy0 : 0 < ‖planePart y₀‖) :
    wedgePairs β (max ‖planePart x₀‖ ‖planePart y₀‖ + 1) ∈ 𝓝 (x₀, y₀) := by
  have o1 : IsOpen (wedgeSet β) := LocalModel.isOpen_wedgeSet hβ.1 hβ.2.le
  have c1 : Continuous fun z : Point × Point => ‖planePart z.1‖ :=
    (continuous_plane.comp continuous_fst).norm
  have c2 : Continuous fun z : Point × Point => ‖planePart z.2‖ :=
    (continuous_plane.comp continuous_snd).norm
  have l1 : ‖planePart x₀‖ < max ‖planePart x₀‖ ‖planePart y₀‖ + 1 :=
    (le_max_left _ _).trans_lt (lt_add_one _)
  have l2 : ‖planePart y₀‖ < max ‖planePart x₀‖ ‖planePart y₀‖ + 1 :=
    (le_max_right _ _).trans_lt (lt_add_one _)
  have e1 : ∀ᶠ z : Point × Point in 𝓝 (x₀, y₀), z.1 ∈ wedgeSet β :=
    (o1.preimage continuous_fst).mem_nhds hx
  have e2 : ∀ᶠ z : Point × Point in 𝓝 (x₀, y₀), z.2 ∈ wedgeSet β :=
    (o1.preimage continuous_snd).mem_nhds hy
  filter_upwards [e1, e2, c1.continuousAt.eventually_const_lt hx0,
    c1.continuousAt.eventually_lt_const l1, c2.continuousAt.eventually_const_lt hy0,
    c2.continuousAt.eventually_lt_const l2] with z z1 z2 z3 z4 z5 z6
  exact ⟨z1, z2, ⟨z3, z4.le⟩, z5, z6.le⟩

/-- For small time windows the cosine kernel near the reference points is a difference of
two integrals over hyperbolic paths. -/
theorem exists_cosine_window {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {ψ φ s' : ℝ} {p₀ : FrontParam}
    (hr : 0 < p₀.1) (hr' : 0 < p₀.2.1) {x₀ y₀ : Point} (hx : x₀ ∈ wedgeSet β)
    (hy : y₀ ∈ wedgeSet β) (hx0 : 0 < ‖planePart x₀‖) (hy0 : 0 < ‖planePart y₀‖)
    (hm : ContinuousAt (fun z : Point × Point => pairParam ψ φ 1 z.1 z.2) (x₀, y₀))
    (hm' : ContinuousAt (fun z : Point × Point => pairParam ψ φ (-1) z.1 z.2) (x₀, y₀))
    (hb : (pairParam ψ φ 1 x₀ y₀).1 = p₀) (hb' : (pairParam ψ φ (-1) x₀ y₀).1.2.2.2 = s')
    (hs : RegularAzimuth (Real.pi / β) p₀.2.2.2) (hs' : RegularAzimuth (Real.pi / β) s') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ Ioi 0 →
      tsupport ρ ⊆ Ioo (straightLength p₀ - ε) (straightLength p₀ + ε) →
        ∀ᶠ z in 𝓝 (x₀, y₀), ∀ K : ℝ,
          spectralKernel β (cosineTransform (timeTest ρ K)) z.1 z.2 =
            hyperbolicSide (Real.pi / β) ρ (pairParam ψ φ 1 z.1 z.2).1 K -
              hyperbolicSide (Real.pi / β) ρ (pairParam ψ φ (-1) z.1 z.2).1 K := by
  subst hb hb'
  obtain ⟨c, hc0, ε, hε, hray⟩ := exists_ray_window (ν := Real.pi / β)
    (w₀ := ((pairParam ψ φ 1 x₀ y₀).1, (pairParam ψ φ (-1) x₀ y₀).1.2.2.2)) hr hr' hs hs'
  have n3 : ContinuousAt (fun z : Point × Point =>
      ((pairParam ψ φ 1 z.1 z.2).1, (pairParam ψ φ (-1) z.1 z.2).1.2.2.2)) (x₀, y₀) :=
    hm.fst.prodMk hm'.fst.snd.snd.snd
  have hray' := n3.eventually hray
  refine ⟨ε, hε, fun ρ hρ hρc hρ0 hρs => ?_⟩
  filter_upwards [eventually_regular hm rfl hs, eventually_regular hm' rfl hs', hray',
    wedgePairs_mem_nhds hβ hx hy hx0 hy0] with z z3 z4 z5 z6 K
  obtain ⟨z7, z8, z9, z10⟩ := z6
  obtain ⟨g1, g2⟩ := z5
  have e1 : (pairParam ψ φ 1 z.1 z.2).1 = (pairParam 0 0 1 z.1 z.2).1 := rfl
  have e2 : (pairParam ψ φ (-1) z.1 z.2).1 = (pairParam 0 0 (-1) z.1 z.2).1 := rfl
  simp only [e1, e2] at z3 z4 g1 g2 ⊢
  refine cosine_kernel_eq hβ hρ hρc hρ0 z7 z8 z9.1 z10.1 hc0 z3 z4 g1 (fun p hp hpt => ?_) K
  refine g2 p hp (abs_lt.mpr ?_)
  obtain ⟨a1, a2⟩ := hρs hpt
  exact ⟨by linarith, by linarith⟩

end HearingTetrahedra.Wave.WedgeFrontKernel
