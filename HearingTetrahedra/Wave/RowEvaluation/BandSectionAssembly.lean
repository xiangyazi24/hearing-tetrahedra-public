import HearingTetrahedra.Wave.OrbitCover.BandCompactness
import HearingTetrahedra.Wave.RowEvaluation.BandPieceVisits
import HearingTetrahedra.Wave.RowEvaluation.BandSectionData
import HearingTetrahedra.Wave.RowEvaluation.BandSectionPlace
import HearingTetrahedra.Wave.RowEvaluation.BandSectionWeight

/-!
# The remainder of a directed band

A carrier that consists of the shifts of the members of finitely many directed families is given,
with one small tight section at each end of each family. The rest of the carrier is a remainder:
its trace is, up to rapid decay, minus the traces of free chains that close with one glide in each
direction, and the unfolded weights have the average length times width minus the masses of the
end sections.
-/

noncomputable section

open Filter Function Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Rigidity
open HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology ContDiff

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {κ : Type*} {L width σ : ℝ} {z : κ → ℝ → Path}

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le_all {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩

/-- The shifts by times in one period give all shifts. -/
theorem DirectedBand.innerMembers_eq_bandCore (hL : 0 < L) (hz : DirectedBand v L width z)
    (hσ : 0 ≤ σ) : innerMembers z L width σ = bandCore width σ z := by
  refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨i, ⟨s, φ⟩, ⟨hs, -⟩, rfl⟩ := mem_iUnion.mp hy
    exact ⟨i, s, hs, φ, rfl⟩
  · obtain ⟨i, s, hs, φ, rfl⟩ := hy
    have hs' : s ∈ Icc 0 width := ⟨hσ.trans hs.1, hs.2.trans (by linarith)⟩
    have h1 := toIcoMod_mem_Ico hL 0 φ
    rw [zero_add] at h1
    refine mem_iUnion.mpr ⟨i, (s, toIcoMod hL 0 φ), ⟨hs, Ico_subset_Icc_self h1⟩, ?_⟩
    ext1 t
    change z i s (t + toIcoMod hL 0 φ) = z i s (t + φ)
    have h2 : φ = toIcoMod hL 0 φ + toIcoDiv hL 0 φ * L := by
      rw [← zsmul_eq_mul]
      exact (toIcoMod_add_toIcoDiv_zsmul hL 0 φ).symm
    conv_rhs => rw [h2, ← add_assoc]
    exact ((PeriodicRay.periodic (hz.rays_mem i s hs')).int_mul _ _).symm

/-- A parameter outside the core is close to one end and far from the other. -/
theorem exists_near_end {c Y : ℝ} (hσc : σ ≤ c) (hc : 2 * c ≤ width)
    (hY' : Y ∉ Icc σ (width - σ)) :
    ∃ b : Bool, endDistance width b Y < σ ∧ c < endDistance width (!b) Y := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hY'
  rcases hY' with h | h
  · exact ⟨false, by simpa [endDistance] using h, by simp [endDistance]; linarith⟩
  · exact ⟨true, by simp [endDistance]; linarith, by simp [endDistance]; linarith⟩

/-- **The remainder of a directed band.** -/
theorem DirectedBand.bandRemainder [Fintype κ] [DecidableEq κ] (hv : AffineIndependent ℝ v)
    (hL : 0 < L) (hz : DirectedBand v L width z)
    (hreg : ∀ i, ∀ s ∈ Ioo 0 width, ∀ t,
      (∃ (R : ℝ) (J : Finset (Fin 4)) (H : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point),
        0 < R ∧ GroupBall v (z i s t) R J H e) ∧ HasChart v (z i s t))
    {K : Set Path} (hK : ∀ y ∈ K, ∃ i, ∃ s ∈ Icc 0 width, ∃ φ : ℝ, y = timeShift (z i s) φ)
    (hmem : ∀ i, ∀ s ∈ Icc 0 width, ∀ φ : ℝ, timeShift (z i s) φ ∈ K)
    (hcomp : IsCompact (rays v L \ K)) (hiso : ∃ ε : ℝ, 0 < ε ∧ IsolatedPeriod v L ε)
    (B : DirichletEigenbasis (tetrahedronInterior v)) (T : κ × Bool → ℝ) (n : κ × Bool → Point)
    (hin : ∀ α : κ × Bool, z α.1 (bandEnd width α.2) (T α) ∈ tetrahedronInterior v)
    (hn : ∀ α : κ × Bool, ∃ τ δ : ℝ, 0 < τ ∧ 0 < δ ∧
      ∀ s ∈ Icc 0 width, |s - bandEnd width α.2| ≤ δ → ∀ t ∈ Icc (T α) (T α + τ),
        z α.1 s t = z α.1 (bandEnd width α.2) t + |s - bandEnd width α.2| • n α) :
    ∃ R : ℝ, 0 < R ∧ ∀ r₀ ∈ Ioc 0 R, ∃ size : ℝ, 0 < size ∧
      ∀ (X : κ × Bool → RaySection v L) (P : κ × Bool → SectionProfile)
        (inner outer η₀ r₁ r₂ : κ × Bool → ℝ), (∀ α, 0 < η₀ α) → (∀ α, r₁ α ≤ r₀ ∧ r₀ ≤ r₂ α) →
        (∀ α, EndSectionAt (timeShift (z α.1 (bandEnd width α.2)) (T α)) (n α) (r₂ α) (r₁ α) size
          (X α) (P α) (inner α) (outer α) (η₀ α)) →
        ∃ η ε : ℝ, 0 < η ∧ 0 < ε ∧
          BandRemainder v L B K η ε X Prod.fst (fun α => endMass (P α)) width := by
  have hw := hz.width_pos
  -- the windows and the scales
  choose τ₁ hτ₁ hplace using fun α : κ × Bool =>
    hz.exists_endPlace hv α.1 α.2 (T α) (n α) (hin α) (hn α)
  obtain ⟨τ₂, hτ₂, hτ₂'⟩ := exists_pos_le_all hτ₁
  set τ : ℝ := min τ₂ (min (L / 4) (width / 4)) with hτdef
  have hτ : 0 < τ := lt_min hτ₂ (lt_min (by positivity) (by positivity))
  have hτL : 4 * τ ≤ L := by
    linarith [(min_le_right τ₂ (min (L / 4) (width / 4))).trans (min_le_left _ _)]
  have hτw : 4 * τ ≤ width := by
    linarith [(min_le_right τ₂ (min (L / 4) (width / 4))).trans (min_le_right _ _)]
  obtain ⟨R₁, hR₁, hscale⟩ := hz.exists_sectionScale hL T hτ hτL hτw
  obtain ⟨R₂, hR₂, hnear⟩ := hz.exists_isolation_radius hL T hmem hcomp
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, fun r₀ hr₀ => ?_⟩
  obtain ⟨c, hc, hscale'⟩ := hscale r₀ ⟨hr₀.1, hr₀.2.trans (min_le_left _ _)⟩
  have hS := hscale' c ⟨hc, le_rfl⟩
  have hcw : 2 * c ≤ width := by linarith [hS.fine]
  refine ⟨c, hc, fun X P inner outer η₀ r₁ r₂ hη₀ hr hX => ?_⟩
  have h (α) : EndPlace v L width z α.1 α.2 (T α) τ r₀ c (η₀ α) (X α) (P α) (inner α) (outer α) :=
    hplace α τ ⟨hτ, (min_le_left _ _).trans (hτ₂' α)⟩ r₀ (r₁ α) (r₂ α) c c (η₀ α) (X α) (P α)
      (inner α) (outer α) (hr α).1 (hr α).2 le_rfl (hX α)
  obtain ⟨η₁, hη₁, hη₁'⟩ := exists_pos_le_all hη₀
  obtain ⟨g, hg, hg'⟩ := exists_pos_le_all fun α => (h α).profile.inner_pos
  -- the depth of the core
  set σ : ℝ := min (g / 2) (c / 2) with hσdef
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  have hσg (α) : σ < inner α := by linarith [min_le_left (g / 2) (c / 2), hg' α]
  have hσc : σ < c := by linarith [min_le_right (g / 2) (c / 2)]
  have hσw : 2 * σ ≤ width := by linarith
  have hσ₁ : 0 < σ / 2 := by positivity
  have hreg₁ : ∀ i, ∀ s ∈ Icc (σ / 2) (width - σ / 2), ∀ t,
      (∃ (R : ℝ) (J : Finset (Fin 4)) (H : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point),
        0 < R ∧ GroupBall v (z i s t) R J H e) ∧ HasChart v (z i s t) := fun i s hs =>
    hreg i s ⟨hσ₁.trans_le hs.1, hs.2.trans_lt (by linarith)⟩
  have hKc : innerMembers z L width (σ / 2) ⊆ K := by
    rw [hz.innerMembers_eq_bandCore hL hσ₁.le]
    rintro y ⟨i, s, hs, φ, rfl⟩
    exact hmem i s ⟨hσ₁.le.trans hs.1, hs.2.trans (by linarith)⟩ φ
  have hKshift : ∀ y c, timeShift y c ∈ K → y ∈ K := by
    intro y a hy
    obtain ⟨i, s, hs, φ, h1⟩ := hK _ hy
    have h2 : y = timeShift (z i s) (φ - a) := by
      ext1 t
      have h3 := DFunLike.congr_fun h1 (t - a)
      rw [timeShift_apply, timeShift_apply, sub_add_cancel] at h3
      rw [h3, timeShift_apply]
      congr 1
      ring
    rw [h2]
    exact hmem i s hs _
  obtain ⟨ε₀, hε₀, hiso₀⟩ := hiso
  set ε : ℝ := min ε₀ (L / 2) with hεdef
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  have hεL : ε ≤ L / 2 := min_le_right _ _
  have hisoε : IsolatedPeriod v L ε := fun T hT => hiso₀ T
    ⟨by linarith [hT.1, min_le_left ε₀ (L / 2)], by linarith [hT.2, min_le_left ε₀ (L / 2)]⟩
  obtain ⟨d, hd, hrem⟩ := hz.exists_section_remainder hv hL hσ₁ (by linarith : σ / 2 ≤ σ) hreg₁
    hKc X hη₁ (fun α y hy s hs => ((h α).flat.flight y hy s ⟨hs.1, hs.2.trans (hη₁' α)⟩).1)
    (fun α y hy hyK s hs => (h α).base_eventually_zero
      (fun y hy => hnear r₀ ⟨hr₀.1, hr₀.2.trans (min_le_right _ _)⟩ α y hy) y hy hyK s
        ⟨hs.1, hs.2.trans (hη₁' α)⟩) hKshift hε hisoε B
  rw [hz.innerMembers_eq_bandCore hL hσ.le, hz.innerMembers_eq_bandCore hL hσ₁.le] at hrem
  -- the size of the pieces
  obtain ⟨ρ, δ₁, hδ₁, hB⟩ := exists_bandScale hL (separatedParameters_of_directedBand hL hz)
    (uniformStraight_of_directedBand hL hz) hd
  obtain ⟨δ₂, hδ₂, hsees⟩ := exists_seesBand hL hz hK hmem hcomp hσ₁
    (by linarith : σ / 2 < σ) hσw
  obtain ⟨g₁, hg₁, hballs⟩ := hz.exists_chart_radius hv hL hσ fun i s hs =>
    hreg₁ i s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3, hδ4, hδ5⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ g₁ ∧ δ ≤ c ∧ δ ≤ η₁ :=
    ⟨min δ₁ (min δ₂ (min g₁ (min c η₁))),
      lt_min hδ₁ (lt_min hδ₂ (lt_min hg₁ (lt_min hc hη₁))), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))⟩
  obtain ⟨η, ηP, hη, hηδ, hηP, hrem⟩ := hrem δ hδ
  have hE : Nonempty (OrthonormalBasis (Fin 3) ℝ Point) := ⟨EuclideanSpace.basisFun (Fin 3) ℝ⟩
  obtain ⟨E⟩ := hE
  obtain ⟨G, hG⟩ := exists_isGlide E (0 : Point) L
  refine ⟨η, ε, hη, hε, fun _ => G, fun _ => E, fun _ => 0, fun _ => hG,
    fun m θ ρ' hθ hρ' A hA w hw => ?_⟩
  have hθL : ∀ s ∈ tsupport θ, |∑ j, s j - L| < ε := fun s hs => by
    have h1 := hρ'.support (hθ.total s hs)
    exact abs_lt.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨Φ, N, Q, χ, -, -, hΦη, hΦL, hQΦ, hRΦ, htrace⟩ := hrem m θ ρ' hθ hθL A hA w hw
  have hΦη' (ζ : MarkedPoint (m + 1)) (hζ : ¬ Φ =ᶠ[𝓝 ζ] 0) (j) : ζ.2 j ≤ δ := by
    have h1 : ζ ∈ tsupport Φ := by
      by_contra h2
      exact hζ (notMem_tsupport_iff_eventuallyEq.mp h2)
    have h2 : IsClosed {x : MarkedPoint (m + 1) | x.2 j ≤ δ} :=
      isClosed_le (by fun_prop) continuous_const
    exact closure_minimal (fun x hx => (hΦη x hx j).le.trans hηδ) h2 h1
  -- the gaps in the support of the law
  have hgap (t : Fin (m + 2) → ℝ) (ht : t ∈ tsupport θ) (j) : 0 < t j ∧ t j ≤ δ :=
    ⟨(hθ.gap t ht j).1, (hθ.gap t ht j).2.le.trans hηδ⟩
  -- the remainder vanishes near the members outside the core
  have hzero (i : κ) (Y S : ℝ) (hY : Y ∈ Icc 0 width) (hY' : Y ∉ Icc σ (width - σ))
      (t : Fin (m + 2) → ℝ) (ht : t ∈ tsupport θ) (htL : ∑ j, t j = L) :
      sectionRemainder A θ w
        =ᶠ[𝓝 ((fun l => timeShift (z i Y) S (markTime t l), t) : MarkedPoint (m + 1))] 0 := by
    obtain ⟨b, hb, hb'⟩ := exists_near_end hσc.le hcw hY'
    exact eventually_sectionRemainder_eq_zero hz hS h hcw hA hw hY (hmem i Y hY S) htL ht
      (fun α j => ⟨(hgap t ht j).1.le, (hgap t ht j).2.trans (hδ5.trans (hη₁' α))⟩)
      (fun j => ⟨(hgap t ht j).1, (hgap t ht j).2.trans hδ4⟩) (hb.trans (hσg _))
      ((h (i, !b)).small.trans hb')
  -- the rays seen by the pieces
  have hsee (a) : SeesBand v L δ (bandCore width σ z) (tsupport (Q a).u) := by
    refine hsees δ ⟨hδ, hδ2⟩ ε ηP d hisoε (m + 1) Φ (Q a) (fun ζ hζ => ⟨hΦη' ζ hζ, ?_⟩) ?_
    · have h1 : |∑ j, ζ.2 j - L| < ε := by
        by_contra h2
        exact hζ (hΦL ζ (not_lt.mp h2))
      have h2 := abs_lt.mp h1
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · intro i s hs hs' φ t _ htL
      have hs0 : s ∈ Icc 0 width := ⟨hσ₁.le.trans hs.1, hs.2.trans (by linarith)⟩
      refine (hRΦ _ ⟨i, s, hs, φ, rfl⟩ _ htL fun _ => rfl).symm.trans ?_
      by_cases ht : t ∈ tsupport θ
      · exact hzero i s φ hs0 hs' t ht htL
      · exact eventually_sectionRemainder_zero_of_notMem hw
          (periodicRay_shiftPath (hz.rays_mem i s hs0) φ) htL (fun _ => rfl) ht
  have hdecay := htrace (fun a x y hpos hy hvis hx => ((hsee a).ray x hx y hy hvis).2)
    fun x y hyK _ hyc ht htL hvis => by
      obtain ⟨i, s, hs, φ, rfl⟩ := hK y hyK
      have h1 := hzero i s φ hs (fun hs' => hyc ⟨i, s, hs', φ, rfl⟩) x.2 ht htL
      rwa [show ((fun l => timeShift (z i s) φ (markTime x.2 l), x.2) : MarkedPoint (m + 1)) = x
        from Prod.ext (funext fun l => (hvis l).symm) rfl] at h1
  -- the weights of the band
  have hcoreK (i : κ) (Y S : ℝ) (hY : Y ∈ Icc σ (width - σ)) :
      timeShift (z i Y) S ∈ bandCore width σ z ∧
        timeShift (z i Y) S ∈ bandCore width (σ / 2) z :=
    ⟨⟨i, Y, hY, S, rfl⟩, ⟨i, Y, ⟨by linarith [hY.1], by linarith [hY.2]⟩, S, rfl⟩⟩
  have hweights : ∃ u : κ → Fin N → MarkedPoint (m + 1) → ℂ,
      (∀ i, BandWeights (fun _ => closedMotions (m + 1) G) (u i) G E 0 L θ
        ((L * (width - ∑ b : Bool, ((h (i, b)).stripEnd hcw).mass) : ℝ) : ℂ)) ∧
      RapidDecay fun k => ∑ a, chainTrace (fun j => placedGap ((Q a).H j) ((Q a).e j))
          (fun ζ => (((Q a).u ζ : ℝ) : ℂ)) k +
        ∑ i, ∑ a, freeChain (closedMotions (m + 1) G) (u i a) k := by
    refine exists_bandWeights hv hL hσ hz (hB δ hδ1) hηP Q hsee ?_
      (fun t ht j => (hgap t ht j).1) ?_ (fun _ => hG)
      (fun i (b : Bool) => (h (i, b)).stripEnd hcw) ?_ ?_
    · intro i Y hY S t htL ht
      have hY0 : Y ∈ Icc 0 width := ⟨hσ.le.trans hY.1, hY.2.trans (by linarith)⟩
      exact (hRΦ _ (hcoreK i Y S hY).2 _ htL fun _ => rfl).symm.trans
        (eventually_sectionRemainder_zero_of_notMem hw
          (periodicRay_shiftPath (hz.rays_mem i Y hY0) S) htL (fun _ => rfl) ht)
    · intro i Y hY S t _ htL
      exact hQΦ _ (hcoreK i Y S hY).1 _ htL fun _ => rfl
    · intro i Y hY hY' S t _ _
      obtain ⟨b, hb, hb'⟩ := exists_near_end hσc.le hcw hY'
      exact eventually_stripWeight_eq_zero hL (fun b : Bool => (h (i, b)).stripEnd hcw)
        (fun _ => rfl) hG hY t (hb.trans (hσg (i, b))) ((h (i, !b)).small.trans hb')
    · intro i Y hY S t ht htL d' M' H hH
      have hY0 : Y ∈ Ioo 0 width := ⟨hσ.trans_le hY.1, hY.2.trans_lt (by linarith)⟩
      have h1 := eventually_sectionRemainder_frames hv hz hS h hcw hA hw hY0
        (hmem i Y ⟨hY0.1.le, hY0.2.le⟩ S) htL ht
        (fun α j => ⟨(hgap t ht j).1.le, (hgap t ht j).2.trans (hδ5.trans (hη₁' α))⟩)
        (fun j => ⟨(hgap t ht j).1, (hgap t ht j).2.trans hδ4⟩) (fun j => by
          obtain ⟨q, R, hq, hball⟩ := hballs i Y hY (markTime t j + S)
          refine ⟨q, R, hq, fun s hs => ?_⟩
          rw [timeShift_apply, add_right_comm]
          exact hball s ⟨hs.1, hs.2.trans ((hgap t ht j).2.trans hδ3)⟩) hG hH
      have h2 := (continuous_moveMarks H).tendsto (stripTuple E 0 S Y t)
      rw [show (fun j => H j ((stripTuple E 0 S Y t).1 j)) =
        fun j => timeShift (z i Y) S (markTime t j) from
          funext fun j => (hH.frame j).1] at h2
      filter_upwards [h1, h2.eventually (hRΦ _ (hcoreK i Y S hY).2 _ htL fun _ => rfl)]
        with ζ' h3 h4
      rw [← h3, h4]
  obtain ⟨u, hu, hdecay'⟩ := hweights
  refine ⟨fun _ => m + 1, fun _ => N, fun _ _ => closedMotions (m + 1) G, u, fun _ => θ,
    fun _ => ρ', fun _ => ?_, fun i => ?_, ?_⟩
  · exact ⟨hθ.smooth, hθ.compact, fun t ht => Finset.sum_pos (fun j _ => (hθ.gap t ht j).1)
      Finset.univ_nonempty, contDiff_infty.mpr hρ'.smooth, hρ'.compact, fun s hs => by
        have h1 := hρ'.support hs
        exact mem_Ioi.mpr (by linarith [h1.1]), hρ'.near_one, hθ.law⟩
  · have h1 : ∑ α ∈ Finset.univ.filter (fun α : κ × Bool => α.1 = i), endMass (P α) =
        ∑ b : Bool, ((h (i, b)).stripEnd hcw).mass := by
      rw [Finset.sum_filter, Fintype.sum_prod_type,
        Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun i' _ hi' =>
          Finset.sum_eq_zero fun b _ => if_neg hi']
      exact Finset.sum_congr rfl fun b _ => if_pos rfl
    rw [h1]
    exact hu i
  · refine (congrArg RapidDecay (funext fun k => ?_)).mp (hdecay.add hdecay')
    change dirichletTrace B (sectionRemainder A θ w) k - _ + (_ + _) =
      dirichletTrace B (sectionRemainder A θ w) k + _
    abel

end HearingTetrahedra.Wave.RowEvaluation
