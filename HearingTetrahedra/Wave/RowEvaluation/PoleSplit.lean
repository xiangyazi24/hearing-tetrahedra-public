import HearingTetrahedra.Wave.RowEvaluation.PolePair

/-!
# A front with a pole as a sum of layers

A front with a simple pole is the part near the pole, a finite sum of layers at dyadic distances
from the pole, and the wave over the hyperplane of the pole.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {τ : ℝ} {ν : Dir → Point} {M : Point × Dir → ℝ} {n : Dir → ℂ} {a : Dir} {ρ : ℝ}

/-- The density of a front with a pole is measurable in all variables. -/
theorem measurable_poleTerm (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) (hn : ContDiff ℝ ∞ n)
    (k : ℝ) : Measurable fun x : (Point × Point) × Dir => poleTerm τ ν M n k x.1.1 x.1.2 x.2 := by
  have h1 : Continuous fun x : (Point × Point) × Dir => wave k (dirPhase ν M x.1.2 x.1.1 x.2) :=
    (contDiff_wave k).continuous.comp (continuous_dirPhase_comp hν hM (by fun_prop) (by fun_prop)
      continuous_snd)
  have h2 : Continuous fun x : (Point × Point) × Dir => ((poleCoord τ x.2 : ℝ) : ℂ) := by
    unfold poleCoord
    fun_prop
  exact h1.measurable.mul ((hn.continuous.comp continuous_snd).measurable.div h2.measurable)

/-- A front with a pole is a measurable function of the two positions. -/
theorem measurable_poleWave (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) (hn : ContDiff ℝ ∞ n)
    {q : ℝ × ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (k : ℝ) :
    Measurable fun x : Point × Point => poleWave τ ν M n q k x.1 x.2 := by
  have hr : Continuous (poleReflection τ) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [poleReflection] <;> fun_prop
  have h1 := measurable_poleTerm (τ := τ) hν hM hn k
  have h2 := h1.comp ((measurable_fst.prodMk (hr.measurable.comp measurable_snd)) :
    Measurable fun x : (Point × Point) × Dir => (x.1, poleReflection τ x.2))
  have h3 : Measurable fun x : Point × Point => ∫ d, (poleTerm τ ν M n k x.1 x.2 d +
      poleTerm τ ν M n k x.1 x.2 (poleReflection τ d)) / 2 :=
    (StronglyMeasurable.integral_prod_right (ν := (volume : Measure Dir))
      (f := fun (x : Point × Point) (d : Dir) => (poleTerm τ ν M n k x.1 x.2 d +
        poleTerm τ ν M n k x.1 x.2 (poleReflection τ d)) / 2)
          ((h1.add h2).div_const 2).stronglyMeasurable).measurable
  have hp : Continuous (polePlane τ) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [polePlane] <;> fun_prop
  have h4 : Continuous fun x : (Point × Point) × (ℝ × ℝ) =>
      wave k (dirPhase ν M x.1.2 x.1.1 (polePlane τ x.2)) * q x.2 :=
    ((contDiff_wave k).continuous.comp (continuous_dirPhase_comp hν hM (by fun_prop) (by fun_prop)
      (hp.comp continuous_snd))).mul (hq.continuous.comp continuous_snd)
  have h5 : Measurable fun x : Point × Point => ∫ p : ℝ × ℝ,
      wave k (dirPhase ν M x.2 x.1 (polePlane τ p)) * q p :=
    (StronglyMeasurable.integral_prod_right (ν := (volume : Measure (ℝ × ℝ)))
      (f := fun (x : Point × Point) (p : ℝ × ℝ) =>
        wave k (dirPhase ν M x.2 x.1 (polePlane τ p)) * q p)
          h4.measurable.stronglyMeasurable).measurable
  exact h3.add h5

/-- The reflection at the pole is continuous. -/
theorem continuous_poleReflection (τ : ℝ) : Continuous (poleReflection τ) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [poleReflection] <;> fun_prop

/-- The reflection at the pole preserves integrability. -/
theorem integrable_poleReflection (hτ : τ = 1 ∨ τ = -1) {F : Dir → ℂ} (hF : Integrable F) :
    Integrable fun d => F (poleReflection τ d) := by
  have hR := continuous_poleReflection τ
  have h2 (d : Dir) : poleReflection τ (poleReflection τ d) = d := by
    funext i
    rcases hτ with rfl | rfl <;> fin_cases i <;> simp [poleReflection]
  let E : Dir ≃ᵐ Dir := ⟨⟨poleReflection τ, poleReflection τ, h2, h2⟩, hR.measurable, hR.measurable⟩
  have hE : MeasurePreserving E := by
    refine ⟨hR.measurable, ?_⟩
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, τ; 0, τ, 0]
    have h3 : A.det = -1 := by
      rcases hτ with rfl | rfl <;> simp [A, Matrix.det_fin_three]
    have h4 : (E : Dir → Dir) = Matrix.toLin' A := by
      funext d i
      rw [Matrix.toLin'_apply]
      change poleReflection τ d i = _
      fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, poleReflection]
    rw [h4, Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [h3]; norm_num), h3]
    simp
  exact (hE.integrable_comp_emb E.measurableEmbedding).mpr hF

/-- One layer is integrable. -/
theorem integrable_layer (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) (hn : ContDiff ℝ ∞ n)
    (hs : tsupport n ⊆ Metric.closedBall a ρ) {χ : ℝ → ℝ} (hχ : LineCutoff χ) {t : ℝ} (ht : 0 < t)
    (k : ℝ) (z y : Point) : Integrable fun d => poleTerm τ ν M n k z y d *
      ((χ (poleCoord τ d / t / 2) - χ (poleCoord τ d / t) : ℝ) : ℂ) := by
  have hwc : Continuous fun d => wave k (dirPhase ν M y z d) :=
    (contDiff_wave k).continuous.comp (continuous_dirPhase_comp hν hM continuous_const
      continuous_const continuous_id)
  have hcoord : Continuous (poleCoord τ) := by
    unfold poleCoord
    fun_prop
  have h1 : (fun d => poleTerm τ ν M n k z y d *
      ((χ (poleCoord τ d / t / 2) - χ (poleCoord τ d / t) : ℝ) : ℂ)) =
        fun d => wave k (dirPhase ν M y z d) *
          (n d * ((layerProfile χ (poleCoord τ d / t) / t : ℝ) : ℂ)) := by
    funext d
    simp only [poleTerm, layerProfile]
    push_cast
    by_cases h2 : poleCoord τ d = 0
    · simp [h2]
    have h3 : ((poleCoord τ d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2
    have h4 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
  rw [h1]
  refine Continuous.integrable_of_hasCompactSupport (hwc.mul (hn.continuous.mul
    (Complex.continuous_ofReal.comp ((hχ.profile_facts.1.continuous.comp
      (hcoord.div_const t)).div_const t)))) ?_
  exact HasCompactSupport.intro (isCompact_closedBall a ρ) fun d hd => by
    rw [numer_eq_zero hs hd, zero_mul, mul_zero]

/-- A bounded measurable function that vanishes outside a ball is integrable. -/
theorem integrable_of_ball {A : Dir → ℂ} (hm : Measurable A) {C : ℝ} (h1 : ∀ d, ‖A d‖ ≤ C)
    (h0 : ∀ d ∉ Metric.closedBall a ρ, A d = 0) : Integrable A := by
  refine Integrable.mono' (g := (Metric.closedBall a ρ).indicator fun _ => C)
    ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (isCompact_closedBall a ρ).measure_lt_top.ne)) hm.aestronglyMeasurable
        (ae_of_all _ fun d => ?_)
  by_cases hd : d ∈ Metric.closedBall a ρ
  · rw [indicator_of_mem hd]
    exact h1 d
  · rw [indicator_of_notMem hd, h0 d hd, norm_zero]

/-- The density at fixed positions is measurable. -/
theorem measurable_poleTerm_right (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M)
    (hn : ContDiff ℝ ∞ n) (k : ℝ) (z y : Point) :
    Measurable fun d => poleTerm τ ν M n k z y d := by
  have h1 : Continuous fun d => wave k (dirPhase ν M y z d) :=
    (contDiff_wave k).continuous.comp (continuous_dirPhase_comp hν hM continuous_const
      continuous_const continuous_id)
  have h2 : Continuous fun d : Dir => ((poleCoord τ d : ℝ) : ℂ) := by
    unfold poleCoord
    fun_prop
  exact h1.measurable.mul (hn.continuous.measurable.div h2.measurable)

/-- The paired density is integrable. -/
theorem integrable_pair (hτ : τ = 1 ∨ τ = -1) (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M)
    (hn : ContDiff ℝ ∞ n) (ha : poleCoord τ a = 0) (hs : tsupport n ⊆ Metric.closedBall a ρ)
    {k : ℝ} (hk : 1 ≤ k) (z y : Point) : Integrable fun d => (poleTerm τ ν M n k z y d +
      poleTerm τ ν M n k z y (poleReflection τ d)) / 2 := by
  obtain ⟨C, hC, h1⟩ := exists_pair_bound hτ hν hM hn ha hs (max ‖z‖ ‖y‖)
  have hm := measurable_poleTerm_right (τ := τ) hν hM hn k z y
  have hm' : Measurable fun d => poleTerm τ ν M n k z y (poleReflection τ d) :=
    hm.comp (continuous_poleReflection τ).measurable
  have h2 : Measurable fun d => (poleTerm τ ν M n k z y d +
      poleTerm τ ν M n k z y (poleReflection τ d)) / 2 := (hm.add hm').div_const 2
  refine integrable_of_ball (a := a) (ρ := ρ) h2 (C := C * k) (fun d => ?_) fun d hd => ?_
  · rw [norm_div, Complex.norm_ofNat]
    have h3 := h1 k hk z y (le_max_left _ _) (le_max_right _ _) d
    exact (div_le_self (norm_nonneg _) one_le_two).trans h3
  · rw [pair_eq_zero hτ ha hs k z y hd, zero_div]

/-- **A front with a pole as a sum of layers.** -/
theorem poleWave_eq (hτ : τ = 1 ∨ τ = -1) (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M)
    (hn : ContDiff ℝ ∞ n) (ha : poleCoord τ a = 0) (hs : tsupport n ⊆ Metric.closedBall a ρ)
    (hρ : 0 < ρ) {χ : ℝ → ℝ} (hχ : LineCutoff χ) (q : ℝ × ℝ → ℂ) (J : ℕ) {k : ℝ} (hk : 1 ≤ k)
    (z y : Point) : poleWave τ ν M n q k z y = nearPole τ ν M n χ (ρ / 2 ^ J) k z y +
      ((∑ j ∈ Finset.range (J + 1), ∫ d, poleTerm τ ν M n k z y d *
        ((χ (poleCoord τ d / (ρ / 2 ^ j) / 2) - χ (poleCoord τ d / (ρ / 2 ^ j)) : ℝ) : ℂ)) +
          ∫ p : ℝ × ℝ, wave k (dirPhase ν M y z (polePlane τ p)) * q p) := by
  let T : Dir → ℂ := poleTerm τ ν M n k z y
  let R : Dir → Dir := poleReflection τ
  let ε := ρ / 2 ^ J
  let L : ℕ → Dir → ℂ := fun j d => T d *
    ((χ (poleCoord τ d / (ρ / 2 ^ j) / 2) - χ (poleCoord τ d / (ρ / 2 ^ j)) : ℝ) : ℂ)
  have hL (j : ℕ) : Integrable (L j) :=
    integrable_layer hν hM hn hs hχ (by positivity : 0 < ρ / 2 ^ j) k z y
  let F : Dir → ℂ := fun d => T d * ((1 - χ (poleCoord τ d / ε) : ℝ) : ℂ)
  have hF : F = fun d => ∑ j ∈ Finset.range (J + 1), L j d := by
    funext d
    simp only [L, ← Finset.mul_sum, F]
    by_cases hd : d ∈ Metric.closedBall a ρ
    · rw [← Complex.ofReal_sum, sum_layers, hχ.one (poleCoord τ d / (2 * ρ)) (by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ρ), div_le_one (by positivity)]
        exact poleCoord_le hτ ha hd)]
    · simp only [T, poleTerm, numer_eq_zero hs hd, zero_div, mul_zero, zero_mul]
  have hFi : Integrable F := by
    rw [hF]
    exact integrable_finsetSum _ fun j _ => hL j
  have hFR : ∫ d, F (R d) = ∫ d, F d := integral_poleReflection hτ F
  have hFRi : Integrable fun d => F (R d) := integrable_poleReflection hτ hFi
  let A : Dir → ℂ := fun d => (T d + T (R d)) / 2
  have hA : Integrable A := integrable_pair hτ hν hM hn ha hs hk z y
  have hsplit (d : Dir) : A d = A d * (χ (poleCoord τ d / ε) : ℂ) + (F d + F (R d)) / 2 := by
    simp only [A, F, R, poleCoord_reflection hτ, neg_div, hχ.even]
    push_cast
    ring
  have hG : Integrable fun d => (F d + F (R d)) / 2 := (hFi.add hFRi).div_const 2
  have hAχ : Integrable fun d => A d * (χ (poleCoord τ d / ε) : ℂ) := by
    refine (hA.sub hG).congr (ae_of_all _ fun d => ?_)
    simp only [Pi.sub_apply]
    rw [sub_eq_iff_eq_add]
    exact hsplit d
  have hmain : ∫ d, A d = nearPole τ ν M n χ ε k z y + ∑ j ∈ Finset.range (J + 1), ∫ d, L j d := by
    rw [integral_congr_ae (ae_of_all _ hsplit), integral_add hAχ hG, integral_div,
      integral_add hFi hFRi, hFR, add_self_div_two, hF, integral_finsetSum _ fun j _ => hL j]
    rfl
  rw [poleWave]
  change (∫ d, A d) + _ = _
  rw [hmain, add_assoc]

end HearingTetrahedra.Wave.RowEvaluation
