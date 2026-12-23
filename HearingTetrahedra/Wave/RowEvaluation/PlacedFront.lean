import HearingTetrahedra.Wave.RowEvaluation.ChainIsolation
import HearingTetrahedra.Wave.RowEvaluation.DelaySplit
import HearingTetrahedra.Wave.RowEvaluation.FrontKernel

/-!
# The front of a placed wedge

The statement about the front of a wedge in standard position is transported by an isometry, and
it is written with the function of the frequency that occurs in a chain.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The half-wave of the modes `F`, tested in time with the law `κ`, is given near `y₀` and `z₀`
by the kernel `K l` at large frequencies `l`, up to every power of the frequency. -/
def HasFront (F : GapModes) (κ : ℝ → ℂ) (K : ℝ → Point × Point → ℂ) (y₀ z₀ : Point)
    (δ : ℝ) : Prop :=
  ∀ N : ℕ, ∃ C l₀ : ℝ, 0 ≤ C ∧ ∀ l : ℝ, l₀ ≤ l → ∀ W : Point × Point → ℂ, ContDiff ℝ ∞ W →
    tsupport W ⊆ Metric.ball y₀ δ ×ˢ Metric.ball z₀ δ →
      ‖(∫ a, timeTest κ l (F.frequency a) * (∫ z : Point × Point,
        F.mode a z.1 * conj (F.mode a z.2) * W z) ∂F.measure) - ∫ z, K l z * W z‖ ≤
          C / l ^ N * ∫ z, ‖W z‖

/-- The front is transported by an isometry. -/
theorem HasFront.place {β : ℝ} {κ : ℝ → ℂ} {K : ℝ → Point × Point → ℂ} {y₀ z₀ : Point} {δ : ℝ}
    (h : HasFront ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)) κ K y₀ z₀ δ)
    (e : Point ≃ᵃⁱ[ℝ] Point) : HasFront ((WaveModel.wedge β).modes e) κ
      (fun l z => K l (e z.1, e z.2)) (e.symm y₀) (e.symm z₀) δ := by
  intro N
  obtain ⟨C, l₀, hC, h1⟩ := h N
  refine ⟨C, l₀, hC, fun l hl W hW hs => ?_⟩
  let E : Point × Point → Point × Point := fun z => (e z.1, e z.2)
  let E' : Point × Point → Point × Point := fun z => (e.symm z.1, e.symm z.2)
  have hsm (f : Point ≃ᵃⁱ[ℝ] Point) : ContDiff ℝ ∞ f := by
    have h2 : (f : Point → Point) = fun z => f.linearIsometryEquiv z + f 0 := by
      funext z
      simpa using f.map_vadd 0 z
    rw [h2]
    exact f.linearIsometryEquiv.contDiff.add contDiff_const
  have hE' : ContDiff ℝ ∞ E' :=
    ((hsm e.symm).comp contDiff_fst).prodMk ((hsm e.symm).comp contDiff_snd)
  have hEE (z : Point × Point) : E' (E z) = z := by simp [E, E']
  have hmp : MeasurePreserving E ((volume : Measure Point).prod volume)
      ((volume : Measure Point).prod volume) :=
    (measurePreserving_affine e).prod (measurePreserving_affine e)
  have hemb : MeasurableEmbedding E :=
    (e.toHomeomorph.prodCongr e.toHomeomorph).measurableEmbedding
  have hint {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (G : Point × Point → V) :
      ∫ z, G (E z) = ∫ z, G z := hmp.integral_comp hemb G
  let W' : Point × Point → ℂ := fun z => W (E' z)
  have hW' : tsupport W' ⊆ Metric.ball y₀ δ ×ˢ Metric.ball z₀ δ := by
    refine (closure_minimal (t := E' ⁻¹' tsupport W) (fun z hz => subset_tsupport W hz)
      ((isClosed_tsupport W).preimage hE'.continuous)).trans fun z hz => ?_
    obtain ⟨h2, h3⟩ := hs hz
    rw [Metric.mem_ball, e.symm.dist_map] at h2 h3
    exact ⟨h2, h3⟩
  have h2 := h1 l hl W' (hW.comp hE') hW'
  rw [← hint fun z => K l z * W' z, ← hint fun z => ‖W' z‖] at h2
  have h3 (a : ModeIndex) := (hint fun z : Point × Point =>
    ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)).mode a z.1 *
      conj (((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)).mode a z.2) * W' z).symm
  simp only [h3, W', hEE] at h2
  exact h2

/-- The front kernel of a wedge in standard position gives the front with the function of the
frequency of a chain. -/
theorem hasFront_of_frontKernel {β ψ φ δ : ℝ} {ρ : ℝ → ℝ} {b : (Fin 3 → ℝ) → ℝ} {x₀ y₀ : Point}
    (h : ∀ N : ℕ, ∃ C : ℝ, ∀ᶠ k : ℝ in atTop, ∀ W : Point × Point → ℂ, ContDiff ℝ ∞ W →
      tsupport W ⊆ Metric.ball x₀ δ ×ˢ Metric.ball y₀ δ →
        ‖testedWave ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)) ρ W k -
          ∫ z, frontKernel (Real.pi / β) ψ φ b k z.1 z.2 * W z‖ ≤ C / k ^ N * ∫ z, ‖W z‖) :
    HasFront ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)) (fun s => (ρ s : ℂ))
      (fun k z => frontKernel (Real.pi / β) ψ φ b k z.1 z.2) x₀ y₀ δ := by
  intro N
  obtain ⟨C, hC⟩ := h N
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.mp hC
  refine ⟨|C|, max l₀ 1, abs_nonneg C, fun l hl W hW hs => ?_⟩
  have hl1 : 1 ≤ l := (le_max_right _ _).trans hl
  have h1 := hl₀ l ((le_max_left _ _).trans hl) W hW hs
  have h2 (q : ℝ) : ∫ t : ℝ, (ρ t : ℂ) * Complex.exp (Complex.I * (((l - q) * t : ℝ) : ℂ)) =
      timeTest (fun s => (ρ s : ℂ)) l q := by
    simp only [timeTest, wave, one_mul]
  simp only [testedWave, h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self C)
    (pow_nonneg (by linarith) N)) (integral_nonneg fun z => norm_nonneg _))

/-- A mode of a model treated by images times an aperture inside the chamber is smooth. -/
theorem contDiff_mode_mul {M : WaveModel} (hM : M.ByImages) (e : Point ≃ᵃⁱ[ℝ] Point)
    {X : Point → ℂ} (hX : ContDiff ℝ ∞ X) (hs : ∀ y, X y ≠ 0 → e y ∈ M.images.chamber)
    (a : ModeIndex) : ContDiff ℝ ∞ fun y => (M.modes e).mode a y * X y := by
  have hsm : ContDiff ℝ ∞ e := by
    have h2 : (e : Point → Point) = fun z => e.linearIsometryEquiv z + e 0 := by
      funext z
      simpa using e.map_vadd 0 z
    rw [h2]
    exact e.linearIsometryEquiv.contDiff.add contDiff_const
  let c : ℂ := ((Real.sqrt (Fintype.card M.images.Element) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ)
  have h1 : (fun y => (M.modes e).mode a y * X y) = fun y => (c * ∑ g,
      (((M.images.sign g : ℤˣ) : ℤ) : ℂ) * planeWave a.1 (M.images.action g (e y))) * X y := by
    funext y
    by_cases hy : X y = 0
    · rw [hy, mul_zero, mul_zero]
    · change M.baseMode a (e y) * X y = _
      rw [baseMode_eq_groupMode hM, groupMode, indicator_of_mem (hs y hy)]
  rw [h1]
  refine (contDiff_const.mul (ContDiff.sum fun g _ => contDiff_const.mul ?_)).mul hX
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.inner ℝ
    ((M.images.action g).contDiff.comp hsm)))).cexp

/-- The amplitude of the ends of the first gap is an admissible weight. -/
theorem endAmplitude_facts {M M' : WaveModel} (hM : M.ByImages) (hM' : M'.ByImages)
    (e e' : Point ≃ᵃⁱ[ℝ] Point) {X X' : Point → ℂ} (hX : ContDiff ℝ ∞ X) (hX' : ContDiff ℝ ∞ X')
    (hs : ∀ y, X y ≠ 0 → e y ∈ M.images.chamber) (hs' : ∀ y, X' y ≠ 0 → e' y ∈ M'.images.chamber)
    (a b : ModeIndex) : ContDiff ℝ ∞ (endAmplitude (M.modes e) (M'.modes e') X X' a b) ∧
      tsupport (endAmplitude (M.modes e) (M'.modes e') X X' a b) ⊆ tsupport X ×ˢ tsupport X' := by
  constructor
  · have h1 : ContDiff ℝ ∞ fun y => conj ((M.modes e).mode a y) * X y := by
      have h2 := contDiff_mode_mul (X := fun y => conj (X y)) hM e (Complex.conjCLE.contDiff.comp
        hX) (fun y hy => hs y fun h => hy (by simp [h])) a
      have h3 : (fun y => conj ((M.modes e).mode a y) * X y) =
          fun y => conj ((M.modes e).mode a y * conj (X y)) := by
        funext y
        simp
      rw [h3]
      exact Complex.conjCLE.contDiff.comp h2
    exact (h1.comp contDiff_fst).mul ((contDiff_mode_mul hM' e' hX' hs' b).comp contDiff_snd)
  · refine closure_minimal (fun z hz => ⟨subset_tsupport X fun h => hz ?_,
      subset_tsupport X' fun h => hz ?_⟩) ((isClosed_tsupport X).prod (isClosed_tsupport X'))
    · simp [endAmplitude, h]
    · simp [endAmplitude, h]

end HearingTetrahedra.Wave.RowEvaluation
