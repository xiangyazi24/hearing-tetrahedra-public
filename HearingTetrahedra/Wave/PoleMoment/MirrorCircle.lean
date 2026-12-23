import HearingTetrahedra.Wave.PoleMoment.CircleValue
import HearingTetrahedra.Wave.PoleMoment.MirrorNumerator
import HearingTetrahedra.Wave.PoleMoment.MirrorPoleSection

/-!
# The value of a directed two-mirror orbit with an optical centre

Two-mirror rows with an optical centre. The two marks at the base point read from the front with
a pole the principal value over the closed directions and the value on the hyperplane of the
pole. The first gives half of the circle integral of the row, the second a multiple of the
oscillation at the length.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.ActiveRow
open HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.PoleMoment

/-- The function of the frequency which the marks read: the principal value over the closed
directions, and the value on the hyperplane of the pole. -/
def opticalValue (Ψ X : ℝ → ℝ) (g : ℝ → ℂ) (β : ℂ) (L l : ℝ) : ℂ :=
  (∫ v, wave l (Ψ v) * oddQuotient (ClosedNumerator.cut X g) v) + β * wave l L

/-- The value is measurable in the frequency. -/
theorem measurable_opticalValue {Ψ X : ℝ → ℝ} {g : ℝ → ℂ} (hΨ : Continuous Ψ)
    (hH : Integrable (oddQuotient (ClosedNumerator.cut X g))) (β : ℂ) (L : ℝ) :
    Measurable (opticalValue Ψ X g β L) := by
  have hw : Continuous fun l : ℝ => β * wave l L := by
    unfold wave
    fun_prop
  exact (superposed_facts hΨ hH).1.add hw.measurable

/-- The value is bounded in the frequency. -/
theorem norm_opticalValue_le {Ψ X : ℝ → ℝ} {g : ℝ → ℂ} (hΨ : Continuous Ψ)
    (hH : Integrable (oddQuotient (ClosedNumerator.cut X g))) (β : ℂ) (L l : ℝ) :
    ‖opticalValue Ψ X g β L l‖ ≤
      ((∫ v, ‖oddQuotient (ClosedNumerator.cut X g) v‖) + ‖β‖) * (1 + l ^ 2) ^ 0 := by
  rw [pow_zero, mul_one]
  refine (norm_add_le _ _).trans (add_le_add ((superposed_facts hΨ hH).2 l) (le_of_eq ?_))
  rw [norm_mul, RowEvaluation.norm_wave, mul_one]

/-- The law of the total delay on the value. -/
theorem delayReading_optical {Ψ X : ℝ → ℝ} {g : ℝ → ℂ} {ρ : ℝ → ℝ} {L : ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hρL : ρ L = 1) (hΨ : Continuous Ψ)
    (hH : Integrable (oddQuotient (ClosedNumerator.cut X g))) (β : ℂ) (k : ℝ) :
    delayReading (fun T => ((T * ρ T : ℝ) : ℂ)) (opticalValue Ψ X g β L) k =
      1 / (2 * Real.pi) * (∫ v, wave k (Ψ v) * (((Ψ v * ρ (Ψ v) : ℝ) : ℂ) *
        oddQuotient (ClosedNumerator.cut X g) v)) +
          1 / (2 * Real.pi) * (β * (L : ℂ)) * Complex.exp (Complex.I * ((k * L : ℝ) : ℂ)) := by
  have h1 : ContDiff ℝ ∞ fun T : ℝ => ((T * ρ T : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.mul hρ)
  have h2 : HasCompactSupport fun T : ℝ => ((T * ρ T : ℝ) : ℂ) :=
    (hρc.mul_left (f := fun T : ℝ => T)).comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  refine (delayReading_superposed h1 h2 hΨ hH β L k).trans ?_
  rw [hρL, mul_one, wave]
  ring

/-- The length is even where the numerator with the cutoff does not vanish. -/
theorem length_even_cut {r : Row} {L b d η δ : ℝ} {Ψ X : ℝ → ℝ} {g : ℝ → ℂ}
    (h : ClosedNumerator r L b d η δ Ψ X g) (hb : 0 < b) (hd : 0 < d) (v : ℝ)
    (hv : ClosedNumerator.cut X g v ≠ 0 ∨ ClosedNumerator.cut X g (-v) ≠ 0) : Ψ (-v) = Ψ v := by
  refine h.length_even hb hd fun h1 => ?_
  rcases hv with h2 | h2
  · exact h2 (by simp [ClosedNumerator.cut, h1])
  · exact h2 (by simp [ClosedNumerator.cut, h.cutoff_even, h1])

/-- The value of the marks for an end of a chain with explicit data. -/
theorem baseValue_of_data {m : ℕ} (D : EndLink m) {p₀ : Point}
    {o : OrthonormalBasis (Fin 3) ℝ Point} {ν : Dir → Point} {M : Point × Dir → ℝ} {n : Dir → ℂ}
    {q : ℝ × ℝ → ℂ} {G : Point ≃ᵃⁱ[ℝ] Point} (h1 : D.base = p₀) (h2 : D.frame = o)
    (h3 : D.sign = 1) (h4 : D.dir = ν) (h5 : D.shift = M) (h6 : D.numer = n) (h7 : D.plane = q)
    (h8 : D.turn = G) (h9 : pathSign D.model D.image = 1) {c₀ c₁ : Point → ℝ} {f : ℝ → ℝ} {η : ℝ}
    {Φ : ℝ → ℂ} (h : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ → ℂ, Continuous κ →
      (∃ A, 0 ≤ A ∧ TestBound κ A) → tsupport κ ⊆ Icc (-η) η → ∀ k : ℝ, 1 ≤ k →
        ‖baseIntegral (AffineIsometryEquiv.refl ℝ Point) c₀ (fun y => (c₁ y : ℂ)) f p₀ (o 0) κ k
          (fun x => poleWave 1 (pullDir G ν) (pullShift G ν M) n q k x.1 x.2 *
            (1 * frontConst k)) - (∫ s : ℝ, (s : ℂ) * κ s) * Φ k‖ ≤ C / k ^ N * ∫ s, ‖κ s‖) :
    D.BaseValue c₀ c₁ f η Φ := by
  subst h1 h2 h4 h5 h6 h7 h8
  intro N
  obtain ⟨C, hC, hb⟩ := h N
  refine ⟨C, hC, fun κ hκ hκA hκs k hk => ?_⟩
  have h10 := hb κ hκ hκA hκs k hk
  have h11 : D.arrived k = fun x => poleWave 1 (pullDir D.turn D.dir)
      (pullShift D.turn D.dir D.shift) D.numer D.plane k x.1 x.2 * (1 * frontConst k) := by
    funext x
    rw [EndLink.arrived, h3, h9]
  rw [h11]
  exact h10

/-- The closed directions near the centre: everything needed for the numerator. -/
theorem exists_closed_radius {r : Row} {a b c d δ η : ℝ} (hc : MirrorConstants a b c d)
    (hδ : |δ| < Real.pi / 2) (hη : η = 1 ∨ η = -1) (h0 : a * c / b = η * r.key.c₀)
    (h1 : (1 - c ^ 2) / b = r.key.c₁) {bc : Dir → ℝ} (hbc : bc =ᶠ[𝓝 ![a, 0, 0]] 1) {ε δ₀ : ℝ}
    (hε : 0 < ε) (hδ₀ : 0 < δ₀) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ ε ∧ r₀ ≤ δ₀ ∧ ∀ u : ℝ, |u| < r₀ → u ^ 2 < 1 ∧
      0 < d * Real.sqrt (1 - u ^ 2) - a * c * u / d ∧ bc (mirrorClosed a b c d u) = 1 ∧
      mirrorRad 1 (mirrorClosed a b c d u) = d * Real.sqrt (1 - u ^ 2) - a * c * u / d ∧
      mirrorRad 2 (mirrorClosed a b c d u) = d * Real.sqrt (1 - u ^ 2) - a * c * u / d ∧
      frontDensity r.key.nu (δ + Real.arctan (η * r.key.c₀)) (δ - Real.arctan (η * r.key.c₀))
        (mirrorClosed a b c d u) = mirrorRunning r.key (r.key.wedge (Real.tan δ)) (η * u) := by
  have e1 : ∀ᶠ u in 𝓝 (0 : ℝ), u ^ 2 < 1 := by
    have h4 : Continuous fun u : ℝ => u ^ 2 := by fun_prop
    exact h4.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have e2 : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < d * Real.sqrt (1 - u ^ 2) - a * c * u / d := by
    have h4 : Continuous fun u : ℝ => d * Real.sqrt (1 - u ^ 2) - a * c * u / d := by fun_prop
    exact continuousAt_const.eventually_lt h4.continuousAt (by simpa using hc.d_pos)
  have e3 : ∀ᶠ u in 𝓝 (0 : ℝ), bc (mirrorClosed a b c d u) = 1 := by
    have h2 := (continuous_mirrorClosed a b c d).tendsto 0
    rw [mirrorClosed_zero] at h2
    exact h2.eventually hbc
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp (e1.and (e2.and (e3.and
    (hc.closed_data.and (hc.frontDensity_row r.key hδ hη h0 h1)))))
  refine ⟨min r₀ (min ε δ₀), lt_min hr₀ (lt_min hε hδ₀), (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), fun u hu => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hball (y := u) (by
    rw [dist_zero_right, Real.norm_eq_abs]
    exact hu.trans_le (min_le_left _ _))
  exact ⟨a1, a2, a3, a4.1, a4.2.1, a5⟩

/-- The two marks at the base point: the first has the radial profile of the frame, the second
is axial about every direction. -/
theorem exists_marks (p₀ : Point) (o : OrthonormalBasis (Fin 3) ℝ Point) {R : ℝ} (hR : 0 < R) :
    ∃ (c₁ : Point → ℝ) (σ : ℝ) (α : Plane → ℝ) (l : ℝ → ℝ) (C β : Point → ℝ), 0 < σ ∧
      BaseMarks (fun y => (c₁ y : ℂ)) p₀ σ α l C β ∧ IsAperture (frameAperture o p₀ α l) p₀ R ∧
      IsAperture c₁ p₀ R ∧ IsAxial (frameAperture o p₀ α l) p₀ (o 0) ∧ ∀ w, IsAxial c₁ p₀ w := by
  obtain ⟨c₁, hc₁, hax⟩ := exists_axial_aperture p₀ hR
  obtain ⟨σ₁, hσ₁, hone⟩ := Metric.eventually_nhds_iff.mp hc₁.2.2.2
  have hσ : 0 < min σ₁ R := lt_min hσ₁ hR
  obtain ⟨α, l, C, β, hm⟩ := exists_baseMarks (c := fun y => (c₁ y : ℂ)) (p₀ := p₀) hσ
    fun z hz => by
      have h1 : c₁ z = 1 := hone (y := z) (by
        rw [dist_eq_norm]
        exact hz.trans_le (min_le_left _ _))
      simp [h1]
  obtain ⟨f1, f2, f3, f4⟩ := hm.first o
  refine ⟨c₁, min σ₁ R, α, l, C, β, hσ, hm, ⟨f1, f2, f3.trans (Metric.closedBall_subset_ball ?_),
    ?_⟩, hc₁, isAxial_frameAperture o p₀ hm.plane_radial l, hax⟩
  · linarith [min_le_right σ₁ R]
  · filter_upwards [Metric.ball_mem_nhds p₀ (by positivity : 0 < min σ₁ R / 32)] with z hz
    exact f4 z (by rwa [← dist_eq_norm])

/-- **The value of a directed two-mirror orbit with an optical centre**: half of the circle
integral of the row and a multiple of the oscillation at the length. -/
theorem mirrorCircleValue : MirrorCircleValue := by
  intro r ho hden δ hδ hval _ L hL a b c d hc hbQ η hη h0 h1 e G o p₀ x _ hF T s hT hT1 hs
  have hbp := hc.b_pos
  have hdp := hc.d_pos
  obtain ⟨ρ₁, hρ₁, χ, J, Ψ, ζ, ε₁, hP, hcl⟩ := MirrorFrame.exists_poleSection hF hc hT hT1 hs
  obtain ⟨ρ₂, hρ₂, hsec⟩ := hF.exists_sectionData hc hT hT1 hs (by
    rw [add_sub_cancel]
    exact hL.ne')
  rw [add_sub_cancel] at hcl
  obtain ⟨ρ₃, hρ₃, hgood⟩ := Metric.eventually_nhds_iff_ball.mp (hc.eventually_good hT hT1)
  let ρ : ℝ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  let β : ℂ := ((d ^ 2 / (8 * b ^ 2) : ℝ) : ℂ)
  refine ⟨min ρ ρ₃, lt_min hρ hρ₃, 1 / (2 * Real.pi) * (β * (L : ℂ)), ?_⟩
  intro bc n hbc hbs hbc1 hn hnv m D d1 d2 d3 d4 d5 d6 d7 d8 d9
  have hbsρ : tsupport bc ⊆ Metric.closedBall ![a, 0, 0] ρ := hbs.trans
    ((Metric.ball_subset_ball (min_le_left _ _)).trans Metric.ball_subset_closedBall)
  have hbT : ∀ v ∈ tsupport bc, v 0 ^ 2 + v 1 ^ 2 < T := fun v hv =>
    (hgood v (Metric.ball_subset_ball (min_le_right _ _) (hbs hv))).1
  have hns := (tsupport_numer hn.continuous hnv).trans hbsρ
  obtain ⟨hQ, hQs⟩ := planeNumer_facts hT1 hbc hbT
  have hP' := hP.mono (min_le_left ρ₁ ρ₂)
  have hfar : ∀ q : Dir → ℂ, ContDiff ℝ ∞ q → tsupport q ⊆ Metric.closedBall ![a, 0, 0] ρ →
      ∃ χ' J' Ψ' ζ' ε', SectionData o p₀ (pullDir G (edgeDir e s (δ + Real.arctan (η * r.key.c₀))))
        (pullShift G (edgeDir e s (δ + Real.arctan (η * r.key.c₀)))
          (twoShift e s (δ + Real.arctan (η * r.key.c₀)) (δ - Real.arctan (η * r.key.c₀))))
        q χ' J' Ψ' ζ' ε' ∧ χ' 0 = ![a, 0, 0] := by
    intro q hq hqs
    obtain ⟨χ', J', Ψ', ζ', ε', hS, hS0⟩ := hsec q hq
      (hqs.trans (Metric.closedBall_subset_closedBall (min_le_right _ _)))
    have h2 := (hS0 0 (by simpa using hS.radius)).1
    rw [mirrorClosed_zero] at h2
    exact ⟨χ', J', Ψ', ζ', ε', hS, h2⟩
  obtain ⟨δ₀, hδ₀, hδ₀1, hread⟩ := exists_circle_reading ho hden hL
  obtain ⟨r₀, hr₀, hr₀ε, hr₀δ, hdata⟩ := exists_closed_radius (r := r) hc hδ hη h0 h1 hbc1
    hP.radius (half_pos hδ₀)
  -- the centre
  have hz : -(2 * b * 0 / d) = 0 := by simp
  obtain ⟨z1, z2, z3, z4⟩ := hcl 0 (by simpa using hP.radius)
  rw [hz, mirrorClosed_zero] at z1
  rw [hz] at z2 z3
  rw [mirrorClosed_zero] at z4
  have hΨ0 : Ψ (0, 0) = L := by simpa using z2
  have hvalue := closedNumer_center (o := o) (χ := χ) (J := J) hc hbc1.self_of_nhds z1
    (by simpa using z3) (by simpa using z4)
  refine ⟨δ₀, hδ₀, fun R hR => ?_⟩
  obtain ⟨c₁, σ, α, l, C, b', hσ, hm, hap₀, hap₁, hax₀, hax₁⟩ := exists_marks p₀ o hR
  refine ⟨frameAperture o p₀ α l, c₁, d1 ▸ hap₀, d1 ▸ hap₁, by rw [d1, d2]; exact hax₀,
    fun w => d1 ▸ hax₁ w, σ / 32, by positivity, fun r₁ _ hr₁ f hf => ?_⟩
  have hcs : ContDiff ℝ ∞ fun y => (c₁ y : ℂ) := Complex.ofRealCLM.contDiff.comp hap₁.1
  have hcc : HasCompactSupport fun y => (c₁ y : ℂ) :=
    hap₁.2.1.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  obtain ⟨X, hX, hXe, hX1, hXs, η₁, hη₁, hmoment⟩ := hP'.exists_pole_moment hfar
    (AffineIsometryEquiv.refl ℝ Point) hcs hcc hm hr₁ hf hn hns hQ (hQs.trans hbsρ)
    (by positivity : 0 < 2 * b / d * (r₀ / 2))
  let g : ℝ → ℂ := closedNumer o (pullDir G (edgeDir e s (δ + Real.arctan (η * r.key.c₀)))) χ J n
  let Ψ₀ : ℝ → ℝ := fun v => Ψ (0, v)
  have hXsmall (u : ℝ) (hu : X (2 * b * u / d) ≠ 0) : |u| < r₀ := by
    have h2 := hXs _ hu
    rw [abs_div, abs_mul, abs_of_pos hdp, abs_of_pos (by positivity : 0 < 2 * b),
      show 2 * b * |u| / d = 2 * b / d * |u| by ring] at h2
    linarith [le_of_mul_le_mul_left h2 (by positivity)]
  have hinj : ContDiff ℝ ∞ fun v : ℝ => ((0 : Plane), v) := contDiff_const.prodMk contDiff_id
  have hnum : ClosedNumerator r L b d η r₀ Ψ₀ X g :=
    { length_smooth := hP.length.comp hinj
      numer_smooth := (hP'.closedNumer_facts hn hns).1
      cutoff_smooth := hX
      cutoff_even := hXe
      cutoff_one := hX1
      cutoff_small := hXsmall
      length_eq := fun u hu => (hcl u (hu.trans_le hr₀ε)).2.1
      numer_eq := fun u hu hu0 => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hdata u hu
        obtain ⟨b1, _, b3, b4⟩ := hcl u (hu.trans_le hr₀ε)
        rw [← hval] at a6
        exact closedNumer_mirror hdp hbp hnv hu0 a1 a2 a3 a4 a5 a6 b1 b3 b4 }
  obtain ⟨hcut, hcutc⟩ := hnum.cut_facts hbp hdp
  have hH := integrable_oddQuotient hcut hcutc
  have hΨc : Continuous Ψ₀ := hnum.length_smooth.continuous
  have hread' := hread hbp hdp hbQ hη hr₀δ hnum
  refine ⟨η₁, opticalValue Ψ₀ X g β L, hη₁, measurable_opticalValue hΨc hH β L,
    ⟨_, 0, fun l => norm_opticalValue_le hΨc hH β L l⟩,
    baseValue_of_data D d1 d2 d3 d4 d5 d6 d7 d8 d9 fun N => ?_,
    fun ρ' hρ' hρc hρ1 χc hχc => (congrArg RapidDecay (funext fun k => ?_)).mp
      (hread' ρ' hρ' hρ1 χc hχc)⟩
  · obtain ⟨B, hB, hb⟩ := hmoment (N + 2)
    refine ⟨B, hB, fun κ hκ hκA hκs k hk => ?_⟩
    have h2 := hb κ hκ hκA hκs k hk
    have h4 : poleValue (fun v => wave k (Ψ (0, v)) * ((X v : ℂ) * closedNumer o
        (pullDir G (edgeDir e s (δ + Real.arctan (η * r.key.c₀)))) χ J n v)) +
          wave k L * ((d ^ 2 / (8 * b ^ 2) : ℝ) : ℂ) = opticalValue Ψ₀ X g β L k := by
      rw [opticalValue, ← poleValue_even (g := ClosedNumerator.cut X g) (Ψ := Ψ₀) k
        (length_even_cut hnum hbp hdp), mul_comm (wave k L) _]
      rfl
    rw [planeNumer_plane, hvalue, hΨ0, h4] at h2
    exact norm_front_moment_le _ hk h2
  · rw [delayReading_optical hρ' hρc hρ1.self_of_nhds hΨc hH β k]
    ring

end HearingTetrahedra.Wave.PoleMoment
