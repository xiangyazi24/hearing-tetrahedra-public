import HearingTetrahedra.Wave.RowEvaluation.EndLinkTrace
import HearingTetrahedra.Wave.RowEvaluation.EndSectionWeight
import HearingTetrahedra.Wave.RowEvaluation.OrbitReads

/-!
# The reading of an end section

The traces of the realizations of a tight section, summed over the marks, agree with the trace
of one chain. The first gap of the chain is the front of the active edge, the later gaps have
their local models, and the transverse profile is a factor of the aperture of one of the two
marks at the base point. The trace of the chain is the value that the law of the total delay
reads from the value at the base point.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {r : ℕ} {v : Fin 4 → Point} {L : ℝ}

/-- An aperture is one near all points close to its centre. -/
theorem IsAperture.exists_core {c : Point → ℝ} {x : Point} {R : ℝ} (h : IsAperture c x R) :
    ∃ s : ℝ, 0 < s ∧ ∀ z, dist z x ≤ s → c =ᶠ[𝓝 z] 1 := by
  obtain ⟨s, hs, h1⟩ := Metric.eventually_nhds_iff.mp (eventually_eventually_nhds.mpr h.2.2.2)
  exact ⟨s / 2, half_pos hs, fun z hz => h1 (by linarith)⟩

/-- The aperture with the transverse profile of the section as a factor. -/
def profileAperture (P : SectionProfile) (b : Point → ℝ) (x : Point) : ℝ :=
  P.profile (P.across x) * b x

/-- The aperture with the profile is an aperture, since the profile is one near the end member. -/
theorem isAperture_profile {X : RaySection v L} {P : SectionProfile} {η inner outer R : ℝ}
    (flat : FlatSection v L η X P) (prof : EndProfile P inner outer) {b : Point → ℝ}
    (hb : IsAperture b P.origin R) : IsAperture (profileAperture P b) P.origin R := by
  have h2 : ContDiff ℝ ∞ P.across := (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  have hsub : tsupport (profileAperture P b) ⊆ tsupport b :=
    closure_mono fun x hx => right_ne_zero_of_mul hx
  refine ⟨(flat.smooth_profile.comp h2).mul hb.1,
    hb.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hb.2.2.1, ?_⟩
  have h0 : P.across P.origin = 0 := by rw [SectionProfile.across, sub_self, inner_zero_left]
  have h3 : ∀ᶠ x in 𝓝 P.origin, |P.across x| < inner := by
    refine (h2.continuous.abs.continuousAt).eventually_lt_const ?_
    change |P.across P.origin| < inner
    rw [h0, abs_zero]
    exact prof.inner_pos
  filter_upwards [h3, hb.2.2.2] with x hx hx'
  rw [profileAperture, prof.one _ hx.le, hx', Pi.one_apply, one_mul]

/-- The weight of the section with apertures is the weight of a chain with the marks moved by one.
The profile becomes a factor of the last aperture. -/
theorem placeWeight_link (P : SectionProfile) (b b₁ : Point → ℝ) (c : Fin (r + 1) → Point → ℝ)
    (g : ℝ × ℝ → ℝ) (κ : Fin (r + 1) → ℝ → ℝ) (z : MarkedPoint (r + 2)) :
    productLaw g κ z.2 * placeWeight P (Fin.cons b₁ (Fin.cons b c)) z.1 =
      linkWeight P.origin (P.frame 0) (Fin.cons b (Fin.snoc (α := fun _ => Point → ℝ) c
        (profileAperture P b₁))) κ g P.step (fun j => z.1 (j + 1), fun j => z.2 (j + 1)) := by
  obtain ⟨h1, h2⟩ := next_mark (r := r)
  have h3 : ∑ j : Fin (r + 3), z.2 (j + 1) = ∑ j, z.2 j :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (r + 3))) z.2
  have h4 : ∏ j : Fin (r + 3), (Fin.cons b (Fin.snoc (α := fun _ => Point → ℝ) c
      (profileAperture P b₁)) : Fin (r + 3) → Point → ℝ) j (z.1 (j + 1)) =
      b (z.1 1) * ((∏ j, c j (z.1 j.succ.succ)) * profileAperture P b₁ (z.1 0)) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last]
    simp only [h2, zero_add, Fin.succ_last, h1]
  have h5 : ∏ j : Fin (r + 3), (Fin.cons b₁ (Fin.cons b c) : Fin (r + 3) → Point → ℝ) j (z.1 j) =
      b₁ (z.1 0) * (b (z.1 1) * ∏ j, c j (z.1 j.succ.succ)) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rfl
  rw [productLaw, placeWeight, SectionProfile.weight, linkWeight, h4, h5]
  simp only [h1, h2, h3, zero_add, profileAperture, SectionProfile.along]
  ring

/-- The two weights have the same trace. -/
theorem dirichletTrace_placeWeight (B : DirichletEigenbasis (tetrahedronInterior v))
    (P : SectionProfile) (b b₁ : Point → ℝ) (c : Fin (r + 1) → Point → ℝ)
    (g : ℝ × ℝ → ℝ) (κ : Fin (r + 1) → ℝ → ℝ) (k : ℝ) :
    dirichletTrace B (fun z => productLaw g κ z.2 *
      placeWeight P (Fin.cons b₁ (Fin.cons b c)) z.1) k =
      dirichletTrace B (linkWeight P.origin (P.frame 0) (Fin.cons b
        (Fin.snoc (α := fun _ => Point → ℝ) c (profileAperture P b₁))) κ g P.step) k := by
  rw [← dirichletTrace_rotate B (1 : Fin (r + 3)) (linkWeight _ _ _ _ _ _)]
  congr 1
  funext z
  rw [placeWeight_link]
  rfl

/-- Small numbers for the windows of the marks. -/
private theorem exists_window_scale {q : ℕ} {a : Fin q → ℝ} (ha : ∀ l, 0 < a l)
    (hsum : ∑ l, a l < L) {σ : ℝ} (hσ : 0 < σ) : ∃ d : ℝ, 0 < d ∧ (∀ l, 8 * d ≤ a l) ∧
      8 * d ≤ L - ∑ l, a l ∧ 3 * d ≤ σ := by
  obtain ⟨d, hd, h1⟩ := exists_pos_le_all ha
  have h2 : 0 < L - ∑ l, a l := by linarith
  refine ⟨min d (min (L - ∑ l, a l) σ) / 8, by positivity, fun l => ?_, ?_, ?_⟩
  · linarith [min_le_left d (min (L - ∑ l, a l) σ), h1 l]
  · linarith [min_le_right d (min (L - ∑ l, a l) σ), min_le_left (L - ∑ l, a l) σ]
  · linarith [min_le_right d (min (L - ∑ l, a l) σ), min_le_right (L - ∑ l, a l) σ]

/-- The windows around the later marks are fine for the sampling. -/
private theorem fine_orbitWindows {q : ℕ} {a : Fin q → ℝ} (ha : ∀ l, 0 < a l) {d δ η ε : ℝ}
    (hd : ∀ l, 8 * d ≤ a l) (hd0 : 0 < d) (hL : 8 * d ≤ L - ∑ j, a j) (hδ : 0 < δ)
    (hδd : (q + 1) * δ ≤ d / 4) (hη : η ≤ d / 2) (hε : ε ≤ d / 2) {R : Set ℝ}
    (hR : ∀ T ∈ R, |T - L| < ε) (hη0 : 0 < η) :
    (orbitWindows a ha hd hd0 hL hδ hδd hη hε hR).Fine η R := by
  have h0 : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => (ha j).le
  have ht := lateTime_mem hd hL (by positivity)
  refine ⟨hη0, le_rfl, fun T hT => ?_, fun l => ⟨lateTime L a l - 2 * d, ?_, ?_, ?_⟩, ?_⟩
  · linarith [(abs_lt.mp (hR T hT)).1]
  · linarith [(ht l).1]
  · exact fun t h => ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro T hT
    linarith [(abs_lt.mp (hR T hT)).1, (ht l).2]
  · exact fun s hs hs' T hT => ⟨⟨hs, hs'⟩, hT⟩

/-- **The reading of an end section.** Let the data of a chain with a pole at its first front fit
the closed ray `y`: the base point and the places of the later marks lie on `y` and determine it,
and every gap has its local model in the tetrahedron. Then the traces of the realizations of every
tight flat section at the base point, summed over the marks, are read from the value of the arrived
front at the base point. -/
theorem EndLink.Fits.readsSections {D : EndLink r} (h : D.Fits L) (hv : AffineIndependent ℝ v)
    (comparison : LocalComparison) (regular : ModelsRegular) (forbidden : ForbiddenTrace)
    {W₀ : WaveModel} (hW₀ : W₀.Valid) (hW : ∀ j, (D.model j).Valid) {e₀ : Point ≃ᵃⁱ[ℝ] Point}
    (hfirst : D.first = W₀.modes e₀)
    (hm : HasLinkModels v (Fin.cons D.base D.center : Fin (r + 3) → Point)
      (linkDelay D.firstDelay D.delay) (linkModels W₀ D.model) (linkPlaces e₀ D.place))
    (hiso : ∃ ε : ℝ, 0 < ε ∧ IsolatedPeriod v L ε) (hcomp : IsCompact (rays v L)) {y : Path}
    (hbase : y 0 = D.base) (hy : ∀ l, D.center l.castSucc = y (lateTime L D.delay l))
    (hplace : ∀ y' ∈ rays v L, y' 0 = y 0 →
      (∀ l, y' (lateTime L D.delay l) = y (lateTime L D.delay l)) → y' = y)
    (B : DirichletEigenbasis (tetrahedronInterior v)) : D.ReadsSections v L y B := by
  intro r₀ hr₀
  obtain ⟨ε₁, hε₁, hiso⟩ := hiso
  have hsum : ∑ l, D.delay l < L := by linarith [h.total, h.first_pos]
  have hL : 0 ≤ L := (Finset.sum_nonneg fun j _ => (h.delay_pos j).le).trans hsum.le
  obtain ⟨R₀, hR₀, stay⟩ := exists_stay_radius hcomp hplace hr₀
  have hvalid (j) : (linkModels W₀ D.model j).Valid := by
    refine Fin.cases hW₀ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
    · simp only [linkModels, Fin.cons_succ, Fin.snoc_last]
      trivial
    · simpa only [linkModels, Fin.cons_succ, Fin.snoc_castSucc] using hW j
  have hmodes : (fun j => (linkModels W₀ D.model j).modes (linkPlaces e₀ D.place j)) =
      D.modes := by
    funext j
    refine Fin.cases hfirst.symm (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
    · simp only [linkModels, linkPlaces, EndLink.modes, Fin.cons_succ, Fin.snoc_last]
    · simp only [linkModels, linkPlaces, EndLink.modes, Fin.cons_succ, Fin.snoc_castSucc]
  obtain ⟨R', hR', t', ht', link⟩ := exists_link_piece h.first_pos h.delay_pos h.total hv comparison
    regular hvalid hm D.base (D.frame 0)
  rw [hmodes] at link
  obtain ⟨c, hc, _, t, ht, read⟩ := h.reads regular (min R₀ R') (lt_min hR₀ hR')
  choose s hs core using fun j => (hc j).exists_core
  obtain ⟨s₁, hs₁, hle⟩ := exists_pos_le_all hs
  obtain ⟨t₁, ht₁, hte, ht0, ht'', ht2, ht3⟩ : ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ t ∧ t₁ ≤ R₀ ∧ t₁ ≤ R' ∧
      2 * t₁ ≤ s₁ ∧ 2 * t₁ ≤ R₀ := by
    refine ⟨min (min t R') (min s₁ R₀) / 2, by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [min_le_left (min t R') (min s₁ R₀), min_le_left t R']
    · linarith [min_le_right (min t R') (min s₁ R₀), min_le_right s₁ R₀]
    · linarith [min_le_left (min t R') (min s₁ R₀), min_le_right t R']
    · linarith [min_le_right (min t R') (min s₁ R₀), min_le_left s₁ R₀]
    · linarith [min_le_right (min t R') (min s₁ R₀), min_le_right s₁ R₀]
  refine ⟨t₁, ht₁, fun b b₁ hb hb₁ r₁ hr₁ hr₁t hone => ?_⟩
  have core₀ (x : Point) (hx : dist x D.base ≤ 2 * r₁) : b =ᶠ[𝓝 x] 1 ∧ b₁ =ᶠ[𝓝 x] 1 := by
    have h1 : Metric.ball D.base (3 * r₁) ∈ 𝓝 x :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by linarith))
    constructor <;> filter_upwards [h1] with z hz
    · exact (hone z hz).1
    · exact (hone z hz).2
  intro X P inner outer η₀ hη₀ flat prof horig hframe tight η₁ Φ hη₁ hΦm hΦg hval
  obtain ⟨ℓ, _, hℓ0, hℓ1⟩ := flat.step_ends
  have hbP : IsAperture b₁ P.origin t₁ := horig ▸ hb₁
  have hc₁ := isAperture_profile flat prof hbP
  rw [horig] at hc₁
  obtain ⟨t₂, ht₂, read⟩ := read b (profileAperture P b₁) hb.1 hc₁.1
    (hb.2.2.1.trans (Metric.ball_subset_ball hte))
    (hc₁.2.2.1.trans (Metric.ball_subset_ball hte))
    ℓ P.step ⟨flat.smooth_step, hℓ0, hℓ1⟩ η₁ Φ hη₁ hΦm hΦg hval
  obtain ⟨σ₀, hσ₀, hmod⟩ := exists_modulus y (placeTime L D.delay) hr₁
  obtain ⟨d, hd, hda, hdL, hdσ⟩ := exists_window_scale h.delay_pos hsum (lt_min hσ₀ hR₀)
  have hq : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) + 1 := by positivity
  obtain ⟨δ, hδ, hδd, hδt⟩ : ∃ δ : ℝ, 0 < δ ∧ (((r + 1 : ℕ) : ℝ) + 1) * δ ≤ d / 4 ∧
      δ ≤ min t' t₂ := by
    refine ⟨min (d / 4 / (((r + 1 : ℕ) : ℝ) + 1)) (min t' t₂), by positivity, ?_, min_le_right _ _⟩
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hq.le).trans_eq ?_
    exact mul_div_cancel₀ _ hq.ne'
  have hqδ : ((r + 1 : ℕ) : ℝ) * δ ≤ d := by linarith
  choose κ k1 k2 k3 using fun l => exists_law (D.delay l) hδ
  refine ⟨min (min ε₁ (d / 2)) (min t' t₂), min (min η₀ (d / 2)) (min t' t₂), by positivity,
    by positivity, fun ρ hρ m θ hθ w hw => ?_⟩
  set ε := min (min ε₁ (d / 2)) (min t' t₂)
  have hη0 : 0 < min (min η₀ (d / 2)) (min t' t₂) := by positivity
  set η := min (min η₀ (d / 2)) (min t' t₂)
  have hεd : ε ≤ d / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεt : ε ≤ min t' t₂ := min_le_right _ _
  have hε1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hηd : η ≤ d / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηt : η ≤ min t' t₂ := min_le_right _ _
  have hηη : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hiso' : IsolatedPeriod v L ε := fun T hT => hiso T
    ⟨by linarith [hT.1], by linarith [hT.2]⟩
  have hρs : ∀ T ∈ tsupport ρ, |T - L| < ε := fun T hT => by
    have := hρ.support hT
    rw [abs_lt]
    constructor <;> linarith [this.1, this.2]
  have hdσ' : 3 * d ≤ σ₀ := hdσ.trans (min_le_left _ _)
  have hdR : 3 * d ≤ R₀ := hdσ.trans (min_le_right _ _)
  let W := orbitWindows D.delay h.delay_pos hda hd hdL hδ hδd hηd hεd hρs
  have hlate := lateTime_mem hda hdL (by positivity)
  have hsep : X.Separates W.U W.η := tight.separates flat hηη stay hmod hr₁ (by linarith) hdσ' hdR
    (fun l => ⟨by linarith [(hlate l).1], by linarith [(hlate l).2]⟩) hL
  have hD : Admissible L W.η ε W.D := fun p hp => ⟨hp.1.2.le, hρs _ hp.2⟩
  obtain ⟨g, g1, g2, g3, g4, g5, g6, main⟩ := section_normal_form X forbidden hv B hiso' W hsep hD
    k1 (fun l => (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (k2 l)) k3
    (fun l u hu => by
      have h1 := Metric.mem_closedBall.mp (k2 l hu)
      rwa [Real.dist_eq] at h1) hρ
    (fine_orbitWindows h.delay_pos hda hd hdL hδ hδd hηd hεd hρs hη0) hθ hw
  have hplaces (j : Fin (r + 3)) : IsAperture ((Fin.cons b₁ (Fin.cons b c) :
        Fin (r + 3) → Point → ℝ) j) (y (placeTime L D.delay j)) R₀ ∧
      ∀ x, dist x (y (placeTime L D.delay j)) ≤ 2 * r₁ →
        (Fin.cons b₁ (Fin.cons b c) : Fin (r + 3) → Point → ℝ) j =ᶠ[𝓝 x] 1 := by
    have h0 : IsAperture b₁ (y 0) R₀ ∧ ∀ x, dist x (y 0) ≤ 2 * r₁ → b₁ =ᶠ[𝓝 x] 1 := by
      rw [hbase]
      exact ⟨hb₁.mono ht0, fun x hx => (core₀ x hx).2⟩
    have h1 : IsAperture b (y 0) R₀ ∧ ∀ x, dist x (y 0) ≤ 2 * r₁ → b =ᶠ[𝓝 x] 1 := by
      rw [hbase]
      exact ⟨hb.mono ht0, fun x hx => (core₀ x hx).1⟩
    refine Fin.cases h0 (fun j => Fin.cases h1 (fun l => ?_) j) j
    change IsAperture (c l) (y (lateTime L D.delay l)) R₀ ∧
      ∀ x, dist x (y (lateTime L D.delay l)) ≤ 2 * r₁ → c l =ᶠ[𝓝 x] 1
    rw [← hy]
    exact ⟨(hc l).mono (min_le_left _ _), fun x hx => core l x
      (hx.trans ((by linarith : 2 * r₁ ≤ s₁).trans (hle l)))⟩
  have hreal := tight.realizes flat hηη stay hmod hδ.le hσ₀.le (hqδ.trans (by linarith))
    (hqδ.trans (by linarith)) (by linarith) (fun j => (hplaces j).1.1)
    (fun j => (hplaces j).1.2.2.1) (fun j => (hplaces j).2) (contDiff_productLaw g1 k1) g4 hD
    ((W.stage_clear 0).mono g5) fun u hu l => (g5 hu).2.2.2 l (Nat.zero_le _)
  have laws : DelayLaws D.delay L δ ε η κ ρ g := ⟨k1, k2, k3, hρ, g1, g2, g3, g6⟩
  have hap (j : Fin (r + 3)) : IsAperture ((Fin.cons b (Fin.snoc (α := fun _ => Point → ℝ) c
      (profileAperture P b₁)) : Fin (r + 3) → Point → ℝ) j)
      ((Fin.cons D.base D.center : Fin (r + 3) → Point) j) R' := by
    refine Fin.cases (hb.mono ht'') (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
    · simp only [Fin.cons_succ, Fin.snoc_last]
      rw [h.returns]
      exact hc₁.mono ht''
    · simp only [Fin.cons_succ, Fin.snoc_castSucc]
      exact (hc j).mono (min_le_right _ _)
  have e1 := main _ hreal
  have e2 := link _ hap P.step flat.smooth_step δ ε η (hδt.trans (min_le_left _ _))
    (hεt.trans (min_le_left _ _)) (hηt.trans (min_le_left _ _)) κ ρ g laws B
  have e3 := read δ ε η (hδt.trans (min_le_right _ _)) (hεt.trans (min_le_right _ _))
    (hηt.trans (min_le_right _ _)) κ ρ g laws
  refine rapidDecay_of_eq ((e1.add e2).add e3) fun k => ?_
  rw [dirichletTrace_placeWeight, horig, hframe]
  ring

end HearingTetrahedra.Wave.RowEvaluation
