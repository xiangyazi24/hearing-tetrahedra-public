import HearingTetrahedra.Wave.RowEvaluation.OpticalEndMatch
import HearingTetrahedra.Wave.RowEvaluation.OpticalRowStatements

/-!
# The reading of the end sections at one end of an optical band

The chain at one end reads every tight end section, the integral at the base point has the value
`endSum`, and this value is read as the glide profile and half of the circle of the row. The
integral at the base point is the statement `OpticalBaseValue`.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The integral at the base point of an optical end section.** For a numerator and a density on
the hyperplane of the pole that belong to a cutoff with small support, there are apertures in
arbitrarily small balls about the base point, equal to one near it, such that every profile with
small support, transverse to the band, reads the value `endSum`. -/
def OpticalBaseValue : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (L : ℝ) (hL : 0 < L)
    (R : PhysicalRow v hv L hL) (k l : Face) (A : Point) (e : Point ≃ᵃⁱ[ℝ] Point) (y : Path)
    (x : ℝ) (r : ℕ) (W : WedgeEnd r) (O : DirectedOrbit v L) (η a b c d : ℝ),
    OpticalWedge R k l A e y x W O η a b c d → ∀ (s : ℝ → ℝ) (T : ℝ), SmoothCosineBelow s T →
      T < 1 → a ^ 2 < T → ∃ ε : ℝ, 0 < ε ∧ ∀ (bc : Dir → ℝ) (n : Dir → ℂ), ContDiff ℝ ∞ bc →
        tsupport bc ⊆ Metric.ball W.central ε → bc =ᶠ[𝓝 W.central] 1 →
        (∀ u, poleCoord W.sign u ≠ 0 → n u =
          twoDensity (Real.pi / W.opening) W.outAzimuth W.inAzimuth bc u *
            (poleCoord W.sign u : ℂ)) →
        (W.endLink s n (poleHalf W.sign bc)).Fits L → ∀ R₀ : ℝ, 0 < R₀ →
          ∃ (b₀ b₁ : Point → ℝ) (r₁ size : ℝ), IsAperture b₀ W.base R₀ ∧ IsAperture b₁ W.base R₀ ∧
            0 < r₁ ∧ 0 < size ∧ (∀ z ∈ Metric.ball W.base r₁, b₀ z = 1 ∧ b₁ z = 1) ∧
            ∀ (P : SectionProfile) (inner outer : ℝ), ContDiff ℝ ∞ P.step →
              ContDiff ℝ ∞ P.profile → HasCompactSupport P.profile → EndProfile P inner outer →
              outer < size → P.origin = W.base → P.frame 0 = W.frame 0 →
              (P.frame 1 = W.frame 1 ∨ P.frame 1 = -W.frame 1) →
              (∃ ℓ : ℝ, 0 < ℓ ∧ ℓ < size ∧ (∀ t ≤ -ℓ, P.step t = 0) ∧ ∀ t, ℓ ≤ t → P.step t = 1) →
              ∃ η₁ : ℝ, 0 < η₁ ∧ (W.endLink s n (poleHalf W.sign bc)).BaseValue b₀
                (fun z => P.profile (P.across z) * b₁ z) P.step η₁
                  (endSum L a b c d n (poleHalf W.sign bc) (∫ t, P.profile t))

/-- The integral over the closed directions is continuous in the frequency and bounded. -/
theorem closed_integral_bound (L : ℝ) {A : ℝ → ℂ} (hA : Integrable A) :
    Continuous (fun l : ℝ => ∫ u, wave l (L * Real.sqrt (1 - u ^ 2)) * A u) ∧
      ∀ l : ℝ, ‖∫ u, wave l (L * Real.sqrt (1 - u ^ 2)) * A u‖ ≤ ∫ u, ‖A u‖ := by
  have hw (l t : ℝ) : ‖wave l t‖ = 1 := by
    rw [wave, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hc (l : ℝ) : Continuous fun u : ℝ => wave l (L * Real.sqrt (1 - u ^ 2)) := by
    unfold wave
    fun_prop
  refine ⟨?_, fun l => ?_⟩
  · refine continuous_of_dominated (bound := fun u => ‖A u‖)
      (fun l => (hc l).aestronglyMeasurable.mul hA.aestronglyMeasurable) (fun l => ?_) hA.norm
      (ae_of_all _ fun u => ?_)
    · exact ae_of_all _ fun u => by rw [norm_mul, hw, one_mul]
    · unfold wave
      fun_prop
  · refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact integral_congr_ae (ae_of_all _ fun u => by simp only [norm_mul, hw, one_mul])

/-- The value of an end section is continuous and of polynomial growth. -/
theorem endSum_growth (L : ℝ) {a b c d : ℝ} {n : Dir → ℂ} {q : ℝ × ℝ → ℂ} {M : ℝ}
    (hA : Integrable fun u => endFirst a b c d n u * (Real.sqrt (1 - u ^ 2) : ℂ))
    (hB : Integrable fun u => ((M / (2 * Real.pi) : ℝ) : ℂ) *
      (endPlane a b c d q u * (Real.sqrt (1 - u ^ 2) : ℂ))) :
    Measurable (endSum L a b c d n q M) ∧
      ∃ (C : ℝ) (m : ℕ), ∀ l, ‖endSum L a b c d n q M l‖ ≤ C * (1 + l ^ 2) ^ m := by
  obtain ⟨a1, a2⟩ := closed_integral_bound L hA
  obtain ⟨b1, b2⟩ := closed_integral_bound L hB
  refine ⟨(a1.add (Complex.continuous_ofReal.mul b1)).measurable,
    (∫ u, ‖endFirst a b c d n u * (Real.sqrt (1 - u ^ 2) : ℂ)‖) +
      ∫ u, ‖((M / (2 * Real.pi) : ℝ) : ℂ) *
        (endPlane a b c d q u * (Real.sqrt (1 - u ^ 2) : ℂ))‖, 1, fun l => ?_⟩
  · have h1 : |l| ≤ 1 + l ^ 2 := by nlinarith [sq_nonneg (|l| - 1), sq_abs l, abs_nonneg l]
    have h2 : (0 : ℝ) ≤ l ^ 2 := sq_nonneg l
    have h3 := (norm_nonneg _).trans (a2 0)
    have h4 := (norm_nonneg _).trans (b2 0)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_one, add_mul]
    refine add_le_add ((a2 l).trans (le_mul_of_one_le_right h3 (by linarith))) ?_
    rw [mul_comm]
    exact mul_le_mul (b2 l) h1 (abs_nonneg l) h4

/-- The mass of an even profile is half of its integral. -/
theorem EndProfile.integral_eq {P : SectionProfile} {inner outer : ℝ}
    (h : EndProfile P inner outer) : ∫ t, P.profile t = 2 * endMass P := by
  rw [endMass, ← integral_comp_abs]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  rcases abs_choice t with h1 | h1 <;> simp only [h1]
  exact (h.even t).symm

/-- **The reading of the end sections at one end of an optical band.** For all tight end sections
with small radii at the starting point of the chain, the traces of the realizations have the sum
minus the transverse mass over `4 π` times the glide profile plus half of the circle of the
row. -/
theorem OpticalWedge.reads_ends {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ}
    {hL : 0 < L} {R : PhysicalRow v hv L hL} (hR : OpticalTwoMirror R.row) {k l : Face} {A : Point}
    {e : Point ≃ᵃⁱ[ℝ] Point} {y : Path} {x : ℝ} {r : ℕ} {W : WedgeEnd r} {O : DirectedOrbit v L}
    {η a b c d : ℝ} (h : OpticalWedge R k l A e y x W O η a b c d) (value : OpticalBaseValue)
    (comparison : LocalComparison) (regular : ModelsRegular) (forbidden : ForbiddenTrace)
    (front : WedgeFrontPole) (hiso : ∃ ε : ℝ, 0 < ε ∧ IsolatedPeriod v L ε)
    (hcomp : IsCompact (rays v L)) (B : DirichletEigenbasis (tetrahedronInterior v)) {nv : Point}
    (hnv : nv = W.frame 1 ∨ nv = -W.frame 1) : ∀ r₀ : ℝ, 0 < r₀ →
      ∃ r₁ size : ℝ, 0 < r₁ ∧ 0 < size ∧
        ∀ (X : RaySection v L) (P : SectionProfile) (inner outer η₀ : ℝ), 0 < η₀ →
          EndSectionAt O.path nv r₀ r₁ size X P inner outer η₀ →
          ∃ δ ε η : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < η ∧
            ∀ χ : ℝ → ℝ, CircleCutoff χ δ → ∀ ρ : ℝ → ℝ, WindowCutoff ρ L ε →
              ∀ (m : ℕ) (θ : (Fin (m + 2) → ℝ) → ℝ), Sampling θ ρ η →
                ∀ w : Fin (m + 2) → MarkedPoint (m + 1) → ℝ,
                  (∀ j, X.Realizes ε (rotatedLaw θ j) (w j)) →
                  RapidDecay fun k => (∑ j, dirichletTrace B (w j) k) +
                    ((endMass P / (4 * Real.pi) : ℝ) : ℂ) * glideProfile L k -
                      (1 / 2 : ℂ) * rowCircle χ L R.row k := by
  have hbd := div_pos h.constants.b_pos h.constants.d_pos
  have ha1 : a ^ 2 < 1 := by
    have h1 := h.constants.unit
    have h2 := pow_pos h.constants.d_pos 2
    linarith
  obtain ⟨T, haT, hT⟩ := exists_between ha1
  obtain ⟨s, hs⟩ := exists_smoothCosineBelow (lt_of_le_of_lt (sq_nonneg a) haT) hT
  obtain ⟨ε₀, hε₀, value⟩ := value v hv L hL R k l A e y x r W O η a b c d h s T hs hT haT
  obtain ⟨bc, n, b1, b2, b3, b4, fits, reads⟩ := h.exists_reading comparison regular forbidden front
    hiso hcomp hs hT haT (lt_min hε₀ hbd) B
  have b5 := b2.trans (Metric.ball_subset_ball (min_le_right ε₀ (b / d)))
  obtain ⟨δ, hδ, circle⟩ := h.exists_value_reading hR
  have hn : ContDiff ℝ ∞ n := fits.numer_smooth
  have hq : ContDiff ℝ ∞ (poleHalf W.sign bc) := fits.plane_smooth
  intro r₀ hr₀
  obtain ⟨t₁, ht₁, reads⟩ := reads r₀ hr₀
  obtain ⟨b₀, b₁, r₁, size, c1, c2, hr₁, hsize, c3, value⟩ := value bc n b1
    (b2.trans (Metric.ball_subset_ball (min_le_left _ _))) b3 b4 fits t₁ ht₁
  refine ⟨min t₁ (r₁ / 3), size, lt_min ht₁ (by linarith), hsize,
    fun X P inner outer η₀ hη₀ E => ?_⟩
  obtain ⟨ℓ, hℓ, hℓs, st0, st1, hline⟩ := E.step
  have horigin : P.origin = W.base := E.origin.trans h.orbit_base
  have hdir : P.frame 0 = W.frame 0 := by
    have h1 : 0 < min (O.radius / 2) ℓ := lt_min (half_pos O.radius_pos) hℓ
    have h2 := hline (min (O.radius / 2) ℓ)
      ⟨by linarith, by linarith [min_le_right (O.radius / 2) ℓ]⟩
    rw [O.straight _ (by
      rw [abs_of_pos h1]
      linarith [min_le_left (O.radius / 2) ℓ, O.radius_pos]), horigin, h.orbit_base,
        add_right_inj, h.orbit_dir] at h2
    rw [h.frame_zero]
    exact (smul_right_injective Point h1.ne' h2).symm
  obtain ⟨η₁, hη₁, base⟩ := value P inner outer E.flat.smooth_step E.flat.smooth_profile
    E.flat.compact_profile E.profile E.small horigin hdir (by rw [E.across]; exact hnv)
    ⟨ℓ, hℓ, hℓs, st0, st1⟩
  have hsup : tsupport n ⊆ Metric.ball ![a, 0, 0] (b / d) := by
    have h1 := b4
    rw [h.sign] at h1
    have h2 := (tsupport_numer hn.continuous h1).trans b5
    rwa [WedgeEnd.central, h.slope] at h2
  obtain ⟨A1, A2⟩ := h.constants.endFirst_facts hn le_rfl hsup
  have hBfacts := h.constants.endPlane_facts (bc := bc) (by rw [← h.sign]; exact hq) le_rfl
    (by rw [WedgeEnd.central, h.slope] at b5; exact b5)
    (((∫ t, P.profile t) / (2 * Real.pi) : ℝ) : ℂ)
  rw [← h.sign] at hBfacts
  obtain ⟨m1, m2⟩ := endSum_growth L
    (A1.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_unit A2))
    (hBfacts.1.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_unit hBfacts.2))
  obtain ⟨ε, η', hε, hη', key⟩ := reads b₀ b₁ c1 c2 (min t₁ (r₁ / 3))
    (lt_min ht₁ (by linarith)) (min_le_left _ _)
    (fun z hz => c3 z (Metric.ball_subset_ball (by linarith [min_le_right t₁ (r₁ / 3)]) hz)) X P
    inner outer η₀ hη₀ E.flat E.profile horigin hdir E.tight η₁ _ hη₁ m1 m2 base
  refine ⟨δ, ε, η', hδ, hε, hη', fun χ hχ ρ hρ m θ hθ w hw => ?_⟩
  have h1 := (key ρ hρ m θ hθ w hw).add (circle χ hχ bc n hn hq b5 b3 b4 (∫ t, P.profile t) ρ ε hρ)
  have h2 : -((∫ t, P.profile t) / (8 * Real.pi)) = -(endMass P / (4 * Real.pi)) := by
    rw [E.profile.integral_eq]
    ring
  rw [h2] at h1
  refine (congrArg RapidDecay (funext fun k => ?_)).mpr h1
  rw [Complex.ofReal_neg]
  ring

end HearingTetrahedra.Wave.RowEvaluation
