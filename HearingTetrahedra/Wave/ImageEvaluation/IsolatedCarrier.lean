import HearingTetrahedra.Wave.ImageEvaluation.ItineraryTrace
import HearingTetrahedra.Wave.OrbitCover.FaceContact
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The evaluation of a carrier of isolated orbits that are unfolded by images

If a carrier consists of the shifts of finitely many directed orbits and every orbit is an
isolated axis of a motion that is a product of images, or is not unfolded by any product of images,
then the trace localized near the carrier is a constant multiple of the pure oscillation, up to
rapid decay.
-/

noncomputable section

open Filter MeasureTheory Set Module
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Rigidity HearingTetrahedra.ActiveRow
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- Smooth steps exist in every interval. -/
theorem exists_stepFunction {r₁ : ℝ} (hr : 0 < r₁) : ∃ f : ℝ → ℝ, StepFunction r₁ f := by
  refine ⟨fun u => Real.smoothTransition (u / r₁), ?_, fun u hu => ?_, fun u hu => ?_⟩
  · exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const r₁)
  · exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
  · exact Real.smoothTransition.one_of_one_le ((one_le_div hr).mpr hu)

/-- Smooth densities of integral one exist in every interval. -/
theorem exists_density (b : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧
    tsupport κ ⊆ Metric.closedBall b δ ∧ ∫ t, κ t = 1 := by
  let β : ContDiffBump b := ⟨δ / 2, δ, by positivity, by linarith⟩
  exact ⟨β.normed volume, β.contDiff_normed, (β.tsupport_normed_eq (μ := volume)).subset,
    β.integral_normed⟩

variable {ι : Type*} [Fintype ι] {K : Set Path} {O : ι → DirectedOrbit v L}

/-- The orbit is an isolated axis of a product of images, or no product of images unfolds it. -/
def ImageResolved (O : DirectedOrbit v L) {q : ℕ} (a : Fin q → ℝ) : Prop :=
  (∃ I : ImageItinerary O a, I.Isolated) ∨ ∃ I : GapGroups O a, I.NotUnfolded

/-- The trace of the weight of a resolved orbit is a constant multiple of the pure oscillation, up
to rapid decay. -/
theorem ImageResolved.exists_trace {O : DirectedOrbit v L} {q : ℕ} {a : Fin q → ℝ}
    (h : ImageResolved O a) (hL : 0 < L) (ha : ∀ l, 0 < a l) (hsum : ∑ l, a l < L)
    (B : DirichletEigenbasis (tetrahedronInterior v)) :
    ∃ R : ℝ, 0 < R ∧ ∀ r₁, 0 < r₁ → r₁ < R → ∀ f, StepFunction r₁ f →
      ∀ c : Fin (q + 2) → Point → ℝ, (∀ j, ContDiff ℝ ∞ (c j)) →
      (∀ j, tsupport (c j) ⊆ Metric.ball (O.path (placeTime L a j)) R) →
      (∀ j u, |u| ≤ 2 * r₁ → c j =ᶠ[𝓝 (O.path (placeTime L a j + u))] 1) →
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ κ : Fin q → ℝ → ℝ, (∀ l, ContDiff ℝ ∞ (κ l)) →
      (∀ l, tsupport (κ l) ⊆ Metric.closedBall (a l) Δ) → ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g →
      tsupport g ⊆ Ioo 0 Δ ×ˢ Ioo (L - Δ) (L + Δ) →
      ∃ C : ℂ, RapidDecay fun k => dirichletTrace B (orbitWeight O f c g κ) k - C * wave k L := by
  rcases h with ⟨I, hI⟩ | ⟨I, hI⟩
  · exact I.exists_trace hI hL ha hsum B
  · obtain ⟨R, hR, h⟩ := I.rapidDecay_trace hI hL ha hsum B
    refine ⟨R, hR, fun r₁ _ _ f hf c hc hcs _ => ?_⟩
    obtain ⟨Δ, hΔ, h⟩ := h f hf.smooth c hc hcs
    refine ⟨Δ, hΔ, fun κ hκ hκs g hg hgs => ⟨0, ?_⟩⟩
    simpa only [zero_mul, sub_zero] using h κ hκ hκs g hg hgs

/-- **The evaluation of a carrier of isolated image orbits.** The glide profile and the circle
integrals do not occur, and the polynomial is constant. -/
theorem carrierEvaluation_of_itineraries (h : OrbitCover K O) (forbidden : ForbiddenTrace)
    (hv : AffineIndependent ℝ v)
    (B : DirichletEigenbasis (tetrahedronInterior v)) (hL : 0 < L)
    (hiso : ∃ ε : ℝ, 0 < ε ∧ IsolatedPeriod v L ε) {q : ι → ℕ} {a : ∀ α, Fin (q α) → ℝ}
    (ha : ∀ α l, 0 < a α l) (hsum : ∀ α, ∑ l, a α l < L)
    (hplace : ∀ α, ∀ y ∈ rays v L, y 0 = (O α).path 0 →
      (∀ l, y (lateTime L (a α) l) = (O α).path (lateTime L (a α) l)) → y = (O α).path)
    (hI : ∀ α, ImageResolved (O α) (a α)) {n : ℕ}
    (rows : Fin n → Row) : CarrierEvaluation B L K rows ∅ := by
  obtain ⟨R, hR, hnormal⟩ := orbit_normal_form h forbidden hv B hL hiso ha hsum hplace
  choose R' hR' htrace using fun α =>
    (hI α).exists_trace hL (ha α) (hsum α) B
  obtain ⟨R₂, hR₂, hle₂⟩ := exists_pos_le_all hR'
  obtain ⟨r₁, hr₁, l1, l2⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ 5 * r₁ ≤ R ∧ 5 * r₁ ≤ R₂ := by
    refine ⟨min R R₂ / 5, by positivity, ?_, ?_⟩ <;>
      rw [mul_div_cancel₀ _ (by norm_num : (5 : ℝ) ≠ 0)]
    · exact min_le_left _ _
    · exact min_le_right _ _
  obtain ⟨f, hf⟩ := exists_stepFunction hr₁
  let β (α : ι) (j : Fin (q α + 2)) : ContDiffBump ((O α).path (placeTime L (a α) j)) :=
    ⟨3 * r₁, 4 * r₁, by positivity, by linarith⟩
  let c (α : ι) (j : Fin (q α + 2)) : Point → ℝ := β α j
  have hc (α j) : ContDiff ℝ ∞ (c α j) := (β α j).contDiff
  have hcs (α j) {R'' : ℝ} (hR'' : 5 * r₁ ≤ R'') :
      tsupport (c α j) ⊆ Metric.ball ((O α).path (placeTime L (a α) j)) R'' := by
    rw [(β α j).tsupport_eq]
    exact Metric.closedBall_subset_ball (lt_of_lt_of_le (by change 4 * r₁ < 5 * r₁; linarith) hR'')
  have hc1 (α j u) (hu : |u| ≤ 2 * r₁) :
      c α j =ᶠ[𝓝 ((O α).path (placeTime L (a α) j + u))] 1 := by
    refine (β α j).eventuallyEq_one_of_mem_ball ?_
    have h1 := (lipschitz_of_periodicRay (O α).mem).dist_le_mul
      (placeTime L (a α) j + u) (placeTime L (a α) j)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_cancel_left] at h1
    rw [Metric.mem_ball]
    change _ < 3 * r₁
    linarith
  obtain ⟨δ, hδ, hnormal⟩ := hnormal r₁ hr₁ (by linarith) f hf c hc (fun α j => hcs α j l1)
    fun α j u hu => hc1 α j u (by linarith)
  choose Δ hΔ htrace using fun α => htrace α r₁ hr₁ (by linarith [hle₂ α]) f hf (c α) (hc α)
    (fun j => hcs α j (l2.trans (hle₂ α))) (hc1 α)
  obtain ⟨Δ', hΔ', hleΔ⟩ := exists_pos_le_all hΔ
  choose κ hκ hκs hκ1 using fun α => fun l : Fin (q α) =>
    exists_density (a α l) (lt_min hδ hΔ')
  obtain ⟨ε₀, hε₀, η₀, hη₀, hnormal⟩ := hnormal κ hκ
    (fun α l => (hκs α l).trans (Metric.closedBall_subset_closedBall (min_le_left _ _))) hκ1
  refine ⟨0, 1, min ε₀ Δ', min η₀ Δ', one_pos, lt_min hε₀ hΔ', lt_min hη₀ hΔ',
    fun χ _ ρ hρ m θ hθ A hA => ?_⟩
  obtain ⟨g, hg, hdecay⟩ := hnormal _ (lt_min hε₀ hΔ') (min_le_left _ _) _ (lt_min hη₀ hΔ')
    (min_le_left _ _) ρ hρ m θ hθ A hA
  have hone (α) : ∃ C : ℂ, RapidDecay fun k =>
      dirichletTrace B (orbitWeight (O α) f (c α) (g α) (κ α)) k - C * wave k L := by
    refine htrace α (κ α) (hκ α) (fun l => (hκs α l).trans (Metric.closedBall_subset_closedBall
      ((min_le_right _ _).trans (hleΔ α)))) (g α) (hg α).1 ((hg α).2.2.1.trans ?_)
    have h1 := (min_le_right ε₀ Δ').trans (hleΔ α)
    refine prod_mono (Ioo_subset_Ioo le_rfl ((min_le_right _ _).trans (hleΔ α)))
      (hρ.support.trans (Ioo_subset_Ioo (by linarith) (by linarith)))
  choose C hC using hone
  refine ⟨Polynomial.C (∑ α, C α), (congrArg RapidDecay (funext fun k => ?_)).mp
    (hdecay.add (RapidDecay.sum Finset.univ fun α _ => hC α))⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Polynomial.eval_C, zero_mul, Finset.sum_empty, wave]
  ring

end HearingTetrahedra.Wave.ImageEvaluation
