import HearingTetrahedra.Wave.RowEvaluation.EndLink
import HearingTetrahedra.Wave.RowEvaluation.LayerWave

/-!
# The layers of a front with a pole

A front with a simple pole on the hyperplane `d 1 = τ * d 2` is a finite sum of layers at the
distances `t`, `t / 2`, `t / 4` and so on from the hyperplane, a part very near the hyperplane,
and the wave over the hyperplane. In the chart `poleChart` every layer has a smooth density that
depends smoothly on the distance, down to the distance zero.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The reflection at the pole changes the sign of the coordinate across the hyperplane. -/
theorem poleCoord_reflection {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (d : Dir) :
    poleCoord τ (poleReflection τ d) = -poleCoord τ d := by
  rcases hτ with rfl | rfl
  · simp [poleCoord, poleReflection]
  · simp [poleCoord, poleReflection]
    ring

/-- In the chart the third coordinate is the distance in units of `t`. -/
theorem poleCoord_chart {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (t : ℝ) (d : Dir) :
    poleCoord τ (poleChart τ t d) = t * d 2 := by
  rcases hτ with rfl | rfl <;> simp [poleCoord, poleChart]

/-- The integral after a linear change of the three coordinates. -/
theorem integral_mulVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) (F : Dir → ℂ) :
    ∫ d : Dir, F d = ((|A.det| : ℝ) : ℂ) * ∫ d : Dir, F (A.mulVec d) := by
  have h1 := Real.map_matrix_volume_pi_eq_smul_volume_pi hA
  let E := (Matrix.toLin'OfInv (A.nonsing_inv_mul (Ne.isUnit hA))
    (A.mul_nonsing_inv (Ne.isUnit hA))).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have h2 : (E : Dir → Dir) = Matrix.toLin' A := rfl
  have h3 : ∫ d : Dir, F (E d) = ∫ d, F d ∂(Measure.map E volume) := (integral_map_equiv E F).symm
  rw [h2, h1, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv,
    Complex.real_smul] at h3
  have h4 : ((|A.det| : ℝ) : ℂ) ≠ 0 := by simpa using hA
  simp only [Matrix.toLin'_apply] at h3
  rw [h3, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ h4, one_mul]

/-- The reflection at the pole preserves integrals. -/
theorem integral_poleReflection {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (F : Dir → ℂ) :
    ∫ d, F (poleReflection τ d) = ∫ d, F d := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, τ; 0, τ, 0]
  have h1 : A.det = -1 := by
    rcases hτ with rfl | rfl <;> simp [A, Matrix.det_fin_three]
  have h2 (d : Dir) : A.mulVec d = poleReflection τ d := by
    funext i
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, poleReflection]
  rw [integral_mulVec (A := A) (by rw [h1]; norm_num) F, h1]
  simp [h2]

/-- The change of variables of the chart at the distance `t`. -/
theorem integral_poleChart {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {t : ℝ} (ht : 0 < t) (F : Dir → ℂ) :
    ∫ d, F d = (t : ℂ) * ∫ d, F (poleChart τ t d) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, τ, -(τ * t)]
  have h1 : |A.det| = t := by
    rcases hτ with rfl | rfl <;> simp [A, Matrix.det_fin_three, abs_of_pos ht]
  have h2 (d : Dir) : A.mulVec d = poleChart τ t d := by
    funext i
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, poleChart]
    ring
  rw [integral_mulVec (A := A) (by rw [← abs_pos, h1]; exact ht) F, h1]
  simp only [h2]

/-- A smooth even cutoff on the line. -/
structure LineCutoff (χ : ℝ → ℝ) : Prop where
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ χ
  /-- Symmetry. -/
  even : ∀ t, χ (-t) = χ t
  /-- One near zero. -/
  one : ∀ t, |t| ≤ 1 → χ t = 1
  /-- Zero away from zero. -/
  zero : ∀ t, 2 ≤ |t| → χ t = 0
  /-- Values between zero and one. -/
  bound : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1

/-- There is a cutoff. -/
theorem exists_lineCutoff : ∃ χ : ℝ → ℝ, LineCutoff χ := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨β, β.contDiff, fun t => β.neg t, fun t ht => β.one_of_mem_closedBall (by simpa using ht),
    fun t ht => β.zero_of_le_dist (by simpa using ht), fun t => ⟨β.nonneg, β.le_one⟩⟩

/-- The profile of a layer, divided by its coordinate. -/
def layerProfile (χ : ℝ → ℝ) (t : ℝ) : ℝ := (χ (t / 2) - χ t) / t

/-- The profile of a layer is smooth and vanishes outside `[-4, 4]`. -/
theorem LineCutoff.profile_facts {χ : ℝ → ℝ} (h : LineCutoff χ) :
    ContDiff ℝ ∞ (layerProfile χ) ∧ ∀ t, 4 < |t| → layerProfile χ t = 0 := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t = 0
    · have h1 : layerProfile χ =ᶠ[𝓝 t] fun _ => 0 := by
        have h2 : ∀ᶠ s in 𝓝 t, |s| < 1 := by
          rw [ht]
          exact continuous_abs.continuousAt.eventually_lt continuousAt_const (by simp)
        filter_upwards [h2] with s hs
        rw [layerProfile, h.one s hs.le, h.one (s / 2) (by
          rw [abs_div, abs_two]
          linarith [abs_nonneg s]), sub_self, zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq h1
    · exact ((h.smooth.comp (contDiff_id.div_const 2)).sub h.smooth).contDiffAt.div
        contDiffAt_id ht
  · intro t ht
    rw [layerProfile, h.zero t (by linarith), h.zero (t / 2) (by
      rw [abs_div, abs_two]
      linarith), sub_self, zero_div]

/-- The layers add to the part away from the hyperplane. -/
theorem sum_layers (χ : ℝ → ℝ) (ρ w : ℝ) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), (χ (w / (ρ / 2 ^ j) / 2) - χ (w / (ρ / 2 ^ j))) =
      χ (w / (2 * ρ)) - χ (w / (ρ / 2 ^ J)) := by
  have h1 (j : ℕ) : w / (ρ / 2 ^ (j + 1)) / 2 = w / (ρ / 2 ^ j) := by
    rw [div_div_eq_mul_div, div_div_eq_mul_div, pow_succ, div_div, mul_comm ρ 2, ← mul_assoc,
      mul_comm (w * 2 ^ j) 2, mul_div_mul_left _ _ two_ne_zero]
  have h2 : w / (ρ / 2 ^ 0) / 2 = w / (2 * ρ) := by
    rw [pow_zero, div_one, div_div, mul_comm]
  induction J with
  | zero => simp only [zero_add, Finset.sum_range_one, h2]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, h1]
    ring

/-- The phase of the layers: the parameter is a position and a distance. -/
def layerPhase (τ : ℝ) (M : Point × Dir → ℝ) (x : (Point × ℝ) × Dir) : ℝ :=
  M (x.1.1, poleChart τ x.1.2 x.2)

/-- The density of the layers, with a cutoff `β` in the parameter. -/
def layerDensity (τ : ℝ) (n : Dir → ℂ) (χ : ℝ → ℝ) (β : Point × ℝ → ℝ) (x : (Point × ℝ) × Dir) :
    ℂ := (β x.1 : ℂ) * (n (poleChart τ x.1.2 x.2) * (layerProfile χ (x.2 2) : ℂ))

/-- The chart depends smoothly on the distance and the direction. -/
theorem contDiff_poleChart (τ : ℝ) :
    ContDiff ℝ ∞ fun x : (Point × ℝ) × Dir => poleChart τ x.1.2 x.2 := by
  have h1 (i : Fin 3) : ContDiff ℝ ∞ fun x : (Point × ℝ) × Dir => x.2 i :=
    (contDiff_apply ℝ ℝ i).comp contDiff_snd
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact h1 0
  · exact h1 1
  · exact contDiff_const.mul ((h1 1).sub ((contDiff_snd.comp contDiff_fst).mul (h1 2)))

/-- The phase of the layers is smooth. -/
theorem contDiff_layerPhase (τ : ℝ) {M : Point × Dir → ℝ} (hM : ContDiff ℝ ∞ M) :
    ContDiff ℝ ∞ (layerPhase τ M) :=
  hM.comp ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_poleChart τ))

/-- A box of directions is compact. -/
theorem isCompact_poleBox (a : Dir) (ρ : ℝ) : IsCompact (poleBox a ρ) := by
  have h1 : IsClosed (poleBox a ρ) := by
    have h2 (i : Fin 3) (c : ℝ) : Continuous fun d : Dir => |d i - c| :=
      ((continuous_apply i).sub continuous_const).abs
    exact (isClosed_le (h2 0 (a 0)) continuous_const).inter ((isClosed_le (h2 1 (a 1))
      continuous_const).inter (isClosed_le (continuous_apply (2 : Fin 3)).abs continuous_const))
  refine (isCompact_closedBall (![a 0, a 1, 0] : Dir) (max ρ 4)).of_isClosed_subset h1
    fun d hd => ?_
  rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
  intro i
  fin_cases i
  · exact hd.1.trans (le_max_left _ _)
  · exact hd.2.1.trans (le_max_left _ _)
  · have h2 : |d 2| ≤ max ρ 4 := hd.2.2.trans (le_max_right _ _)
    simpa [Real.dist_eq] using h2

/-- A smooth function on the parameters and the directions that vanishes outside a ball of
parameters and outside a box of directions. -/
theorem support_box {q : (Point × ℝ) × Dir → ℂ} {x₀ : Point × ℝ} {B : ℝ} {a : Dir} {ρ : ℝ}
    (h1 : ∀ x, q x ≠ 0 → x.1 ∈ Metric.closedBall x₀ B ∧ x.2 ∈ poleBox a ρ) :
    HasCompactSupport q ∧ ∀ x ∈ tsupport q, x.2 ∈ poleBox a ρ := by
  have h2 : tsupport q ⊆ Metric.closedBall x₀ B ×ˢ poleBox a ρ :=
    closure_minimal h1 (Metric.isClosed_closedBall.prod (isCompact_poleBox a ρ).isClosed)
  exact ⟨((isCompact_closedBall _ _).prod (isCompact_poleBox a ρ)).of_isClosed_subset
    (isClosed_tsupport _) h2, fun x hx => (h2 hx).2⟩

variable {τ : ℝ} {ν : Dir → Point} {M : Point × Dir → ℝ} {n : Dir → ℂ} {a : Dir} {ρ : ℝ}

/-- The density of the layers is smooth with compact support. -/
theorem layerDensity_facts {χ : ℝ → ℝ} (hχ : LineCutoff χ) (hn : ContDiff ℝ ∞ n)
    (hs : tsupport n ⊆ Metric.closedBall a ρ) {β : Point × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    {x₀ : Point × ℝ} {B : ℝ} (hβs : ∀ p, β p ≠ 0 → p ∈ Metric.closedBall x₀ B) :
    ContDiff ℝ ∞ (layerDensity τ n χ β) ∧ HasCompactSupport (layerDensity τ n χ β) ∧
      ∀ x ∈ tsupport (layerDensity τ n χ β), x.2 ∈ poleBox a ρ := by
  have hc := Complex.ofRealCLM.contDiff (n := ∞)
  refine ⟨(hc.comp (hβ.comp contDiff_fst)).mul ((hn.comp (contDiff_poleChart τ)).mul
    (hc.comp (hχ.profile_facts.1.comp ((contDiff_apply ℝ ℝ 2).comp contDiff_snd)))), ?_⟩
  refine support_box (x₀ := x₀) (B := B) fun x hx => ⟨hβs _ fun h => hx (by simp [layerDensity, h]),
    ?_⟩
  have h1 : n (poleChart τ x.1.2 x.2) ≠ 0 := fun h => hx (by simp [layerDensity, h])
  have h2 := hs (subset_tsupport n h1)
  rw [Metric.mem_closedBall] at h2
  have h3 (i : Fin 3) := (dist_le_pi_dist (poleChart τ x.1.2 x.2) a i).trans h2
  refine ⟨h3 0, h3 1, not_lt.mp fun h => hx ?_⟩
  simp [layerDensity, hχ.profile_facts.2 _ h]

/-- **A layer in the chart.** The layer at the distance `t` is a superposition of plane waves with
the density `layerDensity`. -/
theorem layerWave_layer (hτ : τ = 1 ∨ τ = -1) (hν : ∀ d d' : Dir, d 0 = d' 0 → d 1 = d' 1 →
    ν d = ν d') (χ : ℝ → ℝ) {β : Point × ℝ → ℝ} {t : ℝ} (ht : 0 < t) {z : Point}
    (hβ : β (z, t) = 1) (k : ℝ) (y : Point) :
    layerWave ν (layerPhase τ M) (layerDensity τ n χ β) k (z, t) y =
      ∫ d, poleTerm τ ν M n k z y d *
        ((χ (poleCoord τ d / t / 2) - χ (poleCoord τ d / t) : ℝ) : ℂ) := by
  rw [integral_poleChart hτ ht, ← integral_const_mul, layerWave, dirWave]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  have h1 : ν (poleChart τ t d) = ν d := hν _ _ rfl rfl
  have h2 : dirPhase ν (sliceShift (layerPhase τ M) (z, t)) y 0 d =
      dirPhase ν M y z (poleChart τ t d) := by
    rw [dirPhase, dirPhase, h1]
    rfl
  beta_reduce
  rw [h2, poleTerm, layerDensity, hβ, poleCoord_chart hτ, mul_div_cancel_left₀ _ ht.ne',
    layerProfile]
  have h3 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  by_cases h4 : d 2 = 0
  · simp [h4]
  have h5 : ((d 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4
  field_simp

/-- The density of the wave over the hyperplane, as a layer at the distance zero. -/
def planeDensity (q : ℝ × ℝ → ℂ) (θ : ℝ → ℝ) (β : Point × ℝ → ℝ) (x : (Point × ℝ) × Dir) : ℂ :=
  (β x.1 : ℂ) * (q (x.2 0, x.2 1) * (θ (x.2 2) : ℂ))

/-- The density of the wave over the hyperplane is smooth with compact support. -/
theorem planeDensity_facts {q : ℝ × ℝ → ℂ} (hq : ContDiff ℝ ∞ q)
    (hs : tsupport q ⊆ Metric.closedBall (a 0, a 1) ρ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθs : ∀ t, 4 < |t| → θ t = 0) {β : Point × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    {x₀ : Point × ℝ} {B : ℝ} (hβs : ∀ p, β p ≠ 0 → p ∈ Metric.closedBall x₀ B) :
    ContDiff ℝ ∞ (planeDensity q θ β) ∧ HasCompactSupport (planeDensity q θ β) ∧
      ∀ x ∈ tsupport (planeDensity q θ β), x.2 ∈ poleBox a ρ := by
  have hc := Complex.ofRealCLM.contDiff (n := ∞)
  have h1 (i : Fin 3) : ContDiff ℝ ∞ fun x : (Point × ℝ) × Dir => x.2 i :=
    (contDiff_apply ℝ ℝ i).comp contDiff_snd
  refine ⟨(hc.comp (hβ.comp contDiff_fst)).mul ((hq.comp ((h1 0).prodMk (h1 1))).mul
    (hc.comp (hθ.comp (h1 2)))), ?_⟩
  refine support_box (x₀ := x₀) (B := B) fun x hx => ⟨hβs _ fun h => hx (by simp [planeDensity, h]),
    ?_⟩
  have h2 : q (x.2 0, x.2 1) ≠ 0 := fun h => hx (by simp [planeDensity, h])
  have h3 := hs (subset_tsupport q h2)
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at h3
  refine ⟨h3.1, h3.2, not_lt.mp fun h => hx ?_⟩
  simp [planeDensity, hθs _ h]

/-- The wave over the hyperplane is the layer at the distance zero. -/
theorem layerWave_plane (hν : ∀ d d' : Dir, d 0 = d' 0 → d 1 = d' 1 →
    ν d = ν d') (q : ℝ × ℝ → ℂ) {θ : ℝ → ℝ} (hθ : ∫ t, θ t = 1) {β : Point × ℝ → ℝ} {z : Point}
    (hβ : β (z, 0) = 1) (k : ℝ) (y : Point) :
    layerWave ν (layerPhase τ M) (planeDensity q θ β) k (z, 0) y =
      ∫ p : ℝ × ℝ, wave k (dirPhase ν M y z (polePlane τ p)) * q p := by
  let F : ℝ × ℝ → ℂ := fun p => wave k (dirPhase ν M y z (polePlane τ p)) * q p
  let E : Dir ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 2
  have h1 (d : Dir) : wave k (dirPhase ν (sliceShift (layerPhase τ M) (z, 0)) y 0 d) *
      planeDensity q θ β ((z, 0), d) = F (d 0, d 1) * (θ (d 2) : ℂ) := by
    have h2 : dirPhase ν (sliceShift (layerPhase τ M) (z, 0)) y 0 d =
        dirPhase ν M y z (polePlane τ (d 0, d 1)) := by
      have h3 : ν (polePlane τ (d 0, d 1)) = ν d := hν _ _ rfl rfl
      have h4 : poleChart τ 0 d = polePlane τ (d 0, d 1) := by
        simp [poleChart, polePlane]
      rw [dirPhase, dirPhase, h3, ← h4]
      rfl
    simp only [h2, planeDensity, hβ, F]
    push_cast
    ring
  rw [layerWave, dirWave]
  simp only [h1]
  have hE : MeasurePreserving E := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h2 (d : Dir) : F (d 0, d 1) * (θ (d 2) : ℂ) =
      (fun w : ℝ × (Fin 2 → ℝ) => (θ w.1 : ℂ) * F (w.2 0, w.2 1)) (E d) := by
    have h3 : E d = (d 2, fun j : Fin 2 => d (Fin.succAbove 2 j)) := rfl
    rw [h3, mul_comm]
    rfl
  simp only [h2]
  refine (hE.integral_comp E.measurableEmbedding
    (fun w : ℝ × (Fin 2 → ℝ) => (θ w.1 : ℂ) * F (w.2 0, w.2 1))).trans ?_
  rw [Measure.volume_eq_prod,
    integral_prod_mul (fun t : ℝ => (θ t : ℂ)) fun w : Fin 2 → ℝ => F (w 0, w 1),
    integral_complex_ofReal, hθ, Complex.ofReal_one, one_mul]
  exact (volume_preserving_finTwoArrow ℝ).integral_comp
    (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding F

end HearingTetrahedra.Wave.RowEvaluation
