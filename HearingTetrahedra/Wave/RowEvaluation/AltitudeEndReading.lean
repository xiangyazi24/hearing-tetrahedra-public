import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkApexOnly
import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndTight
import HearingTetrahedra.Wave.RowEvaluation.IncomingBandEnd
import HearingTetrahedra.Wave.RowEvaluation.OpticalEndCore
import HearingTetrahedra.Wave.RowEvaluation.OpticalRow

/-!
# The two ends of an altitude band

The band hypothesis of the altitude rows is divided into the chains at the two ends and the
remainder. The tight end sections are built here on the straight windows before the edges. At
each end, the reading of the sections by a chain with a pole, the value at the base point and
the reading of that value by the delay give the glide profile with the coefficient
`-endMass / (4π)` and the whole circle of the row.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- The rays of period `L` outside one carrier form a compact set. -/
private theorem isCompact_rays_outside (hv : AffineIndependent ℝ v) (hs : WaveShape v)
    (hL : 0 < L) (hfirst : (L : WithTop ℝ) ≤ firstActive v) {K : Set Path}
    (hK : K ∈ carriers v L) : IsCompact (rays v L \ K) := by
  obtain ⟨hfin, hdisj, hcomp⟩ := finiteCarriers v hv hs L hL hfirst
  have h : rays v L \ K = ⋃₀ (carriers v L \ {K}) := by
    ext y
    constructor
    · rintro ⟨hy, hyK⟩
      obtain ⟨K', hK', hyK'⟩ := exists_carrier hy
      exact mem_sUnion.2 ⟨K', ⟨hK', fun h => hyK (h ▸ hyK')⟩, hyK'⟩
    · rintro ⟨K', ⟨hK', hne⟩, hyK'⟩
      exact ⟨carrier_subset hK' hyK', fun hyK =>
        Set.disjoint_left.1 (hdisj hK' hK fun h => hne h) hyK' hyK⟩
  rw [h]
  exact (hfin.subset sdiff_subset).isCompact_sUnion fun K' hK' => hcomp K' hK'.1

/-- **Tight end sections at one end of an altitude band.** For every small distance before the
edge at the end `b` there is a time on the end member, at most this far before the edge, such that
the end member is straight around it and there are tight sections of the band about the ray that
starts there, for all small radii. -/
theorem exists_altitude_endSections (hv : AffineIndependent ℝ v) (hs : WaveShape v) (hL : 0 < L)
    (hfirst : (L : WithTop ℝ) ≤ firstActive v) {n : ℕ} {hv' : AffineIndependent ℝ v}
    {hL' : 0 < L} {rows : Fin n → PhysicalRow v hv' L hL'} {K : Set Path}
    (hK : K ∈ carriers v L) {carried : Finset (Fin n)} {x : ℝ → Path} {width : ℝ}
    {endRow : Bool → Fin n} {middle : Option (Fin n)}
    (data : AltitudeStraightData rows K carried x width endRow middle) {b : Bool} {nv : Point}
    {tA ξ₀ : ℝ} (hwin : IncomingWindow v x width b 0 nv tA ξ₀) {ξ : ℝ} (hξ : ξ ∈ Ioc 0 ξ₀) :
    ∃ h ∈ Ioc 0 ξ, ∃ e : Point, ‖e‖ = 1 ∧ ⟪nv, e⟫ = 0 ∧
      (∀ u ∈ Icc (h - ξ₀) h, timeShift (x (endParam width b)) (tA - h) u =
        timeShift (x (endParam width b)) (tA - h) 0 + u • e) ∧
      ∃ R : ℝ, 0 < R ∧ ∀ r₀ ∈ Ioc 0 R, ∀ r₁ size : ℝ, 0 < r₁ → 0 < size →
        ∃ (X : RaySection v L) (P : SectionProfile) (inner outer η₀ : ℝ), 0 < η₀ ∧
          EndSectionAt (timeShift (x (endParam width b)) (tA - h)) nv r₀ r₁ size X P inner outer
            η₀ ∧ P.frame 0 = e ∧
          ∀ y' ∈ X.passing, ∃ t ∈ Icc 0 width, y' ∈ range (timeShift (x t)) := by
  have hw : 0 < width := data.band.width_pos
  have hKrays := carrier_subset hK
  have h0w : (0 : ℝ) ∈ Icc 0 width := ⟨le_rfl, hw.le⟩
  have hmem (s : ℝ) (hs : s ∈ Icc 0 width) (c : ℝ) : timeShift (x s) c ∈ K := by
    rw [data.union]
    exact mem_iUnion₂.2 ⟨s, hs, c, rfl⟩
  obtain ⟨e, he, hne, line⟩ := hwin.line
  change ∀ t ∈ Icc (tA - ξ₀) tA, x (endParam width b) t =
    x (endParam width b) tA + (t - tA) • e at line
  obtain ⟨τ', d₀, e₀, E'⟩ := hwin.exists_bandEnd hw hξ
  obtain ⟨τ, hτ, hτ', hτξ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ τ' ∧ τ ≤ ξ :=
    ⟨min τ' ξ, lt_min E'.window_pos hξ.1, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨h, hh⟩ : ∃ z : ℝ, z = ξ - τ / 2 := ⟨_, rfl⟩
  have hh0 : 0 < h := by linarith [hξ.1]
  have hhξ : h ≤ ξ := by linarith
  have hbase : tA - ξ + τ / 2 = tA - h := by rw [hh]; ring
  have hline (u : ℝ) (hu : u ∈ Icc (h - ξ₀) h) :
      x (endParam width b) (tA - h + u) = x (endParam width b) (tA - h) + u • e := by
    have h1 := line (tA - h + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h2 := line (tA - h) ⟨by linarith [hξ.2], by linarith⟩
    rw [h1, h2]
    module
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s => if b then width - s else s := ⟨_, rfl⟩
  have hgc : Continuous g := by
    rw [hg]
    cases b
    · exact continuous_id
    · exact continuous_const.sub continuous_id
  have hgI (s : ℝ) (hs : s ∈ Icc 0 width) : g s ∈ Icc 0 width := by
    rw [hg]
    cases b
    · exact hs
    · exact ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  have hgg (s : ℝ) : g (g s) = s := by
    rw [hg]
    cases b
    · rfl
    · exact sub_sub_cancel _ _
  have hg0 : g 0 = endParam width b := by
    rw [hg]
    cases b
    · rfl
    · exact sub_zero _
  obtain ⟨X₀, hX₀c, hX₀⟩ : ∃ X₀ : ℝ → Path, Continuous X₀ ∧ ∀ t ∈ Icc 0 width, X₀ t = x t := by
    refine ⟨IccExtend hw.le ((Icc 0 width).domRestrict x), ?_, fun t ht => ?_⟩
    · exact (continuousOn_iff_continuous_domRestrict.1 data.continuous).Icc_extend'
    · rw [IccExtend_of_mem hw.le _ ht]
      rfl
  obtain ⟨z, hz⟩ : ∃ z : ℝ → Path, z = fun s => X₀ (g s) := ⟨_, rfl⟩
  have hzx (s : ℝ) (hs : s ∈ Icc 0 width) : z s = x (g s) := by rw [hz]; exact hX₀ _ (hgI s hs)
  have hz0 : z 0 = x (endParam width b) := by rw [hzx 0 h0w, hg0]
  have hd (t : ℝ) (ht : t ∈ Icc 0 d₀) : t ∈ Icc 0 width := ⟨ht.1, ht.2.trans E'.strip_le⟩
  have htime (t : ℝ) (ht : t ∈ Icc (tA - ξ) (tA - ξ + τ)) : t ∈ Icc (tA - ξ) (tA - ξ + τ') :=
    ⟨ht.1, ht.2.trans (by linarith)⟩
  have hsame (s : ℝ) (hs : s ∈ Icc 0 width) :
      directedFamily x 0 (if b then width - s else s) = z s := by
    rw [hzx s hs, hg]
    rfl
  have E : BandEnd v z width d₀ (tA - ξ) τ e₀ nv :=
    { strip_pos := E'.strip_pos
      strip_le := E'.strip_le
      window_pos := hτ
      unit_along := E'.unit_along
      unit_across := E'.unit_across
      orthogonal := E'.orthogonal
      straight := fun t ht u hu => by
        have h1 := E'.straight t ht u (htime u hu)
        rwa [hsame t (hd t ht), hsame 0 h0w] at h1
      inside := fun t ht u hu => by
        have h1 := E'.inside t ht u (htime u hu)
        rwa [hsame t (hd t ht)] at h1 }
  have he₀ : e₀ = e := by
    have h1 := E.straight 0 ⟨le_rfl, E.strip_pos.le⟩ (tA - ξ + τ) ⟨by linarith, le_rfl⟩
    rw [zero_smul, add_zero, add_sub_cancel_left, hz0] at h1
    have h2 := line (tA - ξ + τ) ⟨by linarith [hξ.2], by linarith⟩
    have h3 := line (tA - ξ) ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
    rw [h2, h3] at h1
    have h5 : τ • e₀ = τ • e := by
      have h6 : τ • e₀ = x (endParam width b) tA + (tA - ξ + τ - tA) • e -
          (x (endParam width b) tA + (tA - ξ - tA) • e) := by
        rw [h1, add_sub_cancel_left]
      rw [h6]
      module
    exact smul_right_injective Point hτ.ne' h5
  have hrays (t : ℝ) (ht : t ∈ Icc 0 width) (c : ℝ) : timeShift (z t) c ∈ rays v L := by
    rw [hzx t ht]
    exact hKrays (hmem _ (hgI t ht) c)
  have hrest := isCompact_rays_outside hv hs hL hfirst hK
  have hcover : ∀ y ∈ rays v L, y ∈ rays v L \ K ∨
      ∃ t ∈ Icc 0 width, ∃ c, y = timeShift (z t) c := by
    intro y hy
    by_cases hyK : y ∈ K
    swap
    · exact Or.inl ⟨hy, hyK⟩
    rw [data.union] at hyK
    obtain ⟨t, ht, c, rfl⟩ := mem_iUnion₂.1 hyK
    exact Or.inr ⟨g t, hgI t ht, c, by rw [hzx _ (hgI t ht), hgg]⟩
  have hdisj : ∀ y ∈ rays v L \ K, ∀ t ∈ Icc 0 width, ∀ c, y ≠ timeShift (z t) c := by
    intro y hy t ht c h'
    refine hy.2 ?_
    rw [h', hzx t ht]
    exact hmem _ (hgI t ht) c
  obtain ⟨r₀, hr₀, hsec⟩ := exists_tight_endSection (z := z) (hz ▸ hX₀c.comp hgc) E hL
    (R := rays v L \ K) hrest sdiff_subset hcover hdisj hrays
    (fun t ht u hu h' => by
      rw [hzx t ht, hzx u hu] at h'
      have h1 := data.injective _ (hgI t ht) _ (hgI u hu) h'
      rw [← hgg t, ← hgg u, h1])
    (fun t ht c h' => by
      rw [hzx t ht] at h'
      exact data.primitive _ (hgI t ht) c h')
  have hyO : timeShift (z 0) (tA - ξ + τ / 2) = timeShift (x (endParam width b)) (tA - h) := by
    rw [hz0, hbase]
  have hy0 : timeShift (x (endParam width b)) (tA - h) 0 = x (endParam width b) (tA - h) := by
    rw [timeShift_apply, zero_add]
  have hray (u : ℝ) (hu : u ∈ Icc (h - ξ₀) h) : timeShift (x (endParam width b)) (tA - h) u =
      timeShift (x (endParam width b)) (tA - h) 0 + u • e := by
    rw [hy0, timeShift_apply, add_comm u, hline u hu]
  refine ⟨h, ⟨hh0, hhξ⟩, e, he, hne, hray, r₀, hr₀, fun r hr r₁ size hr₁ hsize => ?_⟩
  obtain ⟨ℓ, hℓ, hℓs, hℓh, hℓξ⟩ : ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ < size ∧ 2 * ℓ ≤ h ∧ ℓ ≤ ξ₀ - h := by
    have hgap : 0 < ξ₀ - h := by linarith [hξ.2]
    refine ⟨min (min (size / 2) (h / 2)) (ξ₀ - h),
      lt_min (lt_min (by linarith) (by linarith)) hgap,
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith), ?_, min_le_right _ _⟩
    have := (min_le_left (min (size / 2) (h / 2)) (ξ₀ - h)).trans (min_le_right _ _)
    linarith
  obtain ⟨X, P, inner, outer, η₀, hP, ho', _, hPo, hP0, hP1, hs0, hs1, hpass, hη₀, hflat⟩ :=
    hsec r₁ hr₁ ℓ hℓ
  obtain ⟨hf, htight⟩ := hflat η₀ ⟨hη₀, le_rfl⟩
  rw [hyO] at htight
  have hPbase : P.origin = timeShift (x (endParam width b)) (tA - h) 0 := by
    rw [hPo, hy0, hz0, hbase]
  refine ⟨X, P, inner, outer, η₀, hη₀,
    { flat := hf
      profile := hP
      small := ho'.trans hℓs
      origin := hPbase
      across := hP1
      step := ⟨ℓ, hℓ, hℓs, fun u hu => hs0 u (by linarith), hs1, fun u hu => ?_⟩
      tight := ⟨htight.near, fun y' hy' hc =>
        htight.full y' hy' fun t ht => (hc t ht).trans hr.2⟩ },
    hP0.trans he₀, fun y' hy' => ?_⟩
  · rw [hPbase, hP0, he₀]
    exact hray u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · obtain ⟨t, ht, c, hc⟩ := hpass y' hy'
    exact ⟨g t, hgI t ht, c, by rw [← hzx t ht]; exact hc⟩

/-- **The chain at one end of an altitude band**, at the ray `y` with velocity `e` and transverse
vector `nv`: a chain with a pole at `y 0` that reads the sections tight about `y`, the value `Φ M`
at its base point for the transverse integral `M`, and the reading of this value by the delay as
`-M / (8π)` times the glide profile plus the whole circle of the row. -/
def AltitudeEndChainRead (B : DirichletEigenbasis (tetrahedronInterior v)) (y : Path)
    (nv e : Point) (row : Row) (L : ℝ) : Prop :=
  ∃ (r : ℕ) (D : EndLink r) (Φ : ℝ → ℝ → ℂ), D.base = y 0 ∧ D.frame 0 = e ∧
    D.ReadsSections v L y B ∧
    (∀ M, Measurable (Φ M) ∧ ∃ (A : ℝ) (m : ℕ), ∀ l, ‖Φ M l‖ ≤ A * (1 + l ^ 2) ^ m) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ χ : ℝ → ℝ, CircleCutoff χ δ → ∀ (M : ℝ) (ρ : ℝ → ℝ) (ε : ℝ),
      WindowCutoff ρ L ε → RapidDecay fun k =>
        delayReading (fun T => ((T * ρ T : ℝ) : ℂ)) (Φ M) k -
          (((-(M / (8 * Real.pi)) : ℝ) : ℂ) * glideProfile L k + rowCircle χ L row k)) ∧
    ∀ R₀ : ℝ, 0 < R₀ → ∃ (b b₁ : Point → ℝ) (rb size : ℝ), IsAperture b D.base R₀ ∧
      IsAperture b₁ D.base R₀ ∧ 0 < rb ∧ 0 < size ∧
      (∀ z ∈ Metric.ball D.base rb, b z = 1 ∧ b₁ z = 1) ∧
      ∀ (X : RaySection v L) (P : SectionProfile) (inner outer η₀ r₀ r₁ : ℝ), 0 < η₀ →
        EndSectionAt y nv r₀ r₁ size X P inner outer η₀ → P.frame 0 = e →
        ∃ η₁ : ℝ, 0 < η₁ ∧ D.BaseValue b (fun z => P.profile (P.across z) * b₁ z) P.step η₁
          (Φ (∫ t, P.profile t))

/-- **The reading of an end section from its chain.** Reading of the sections, value at the base
point and reading of the value by the delay give the reading of the section at the row. -/
theorem AltitudeEndChainRead.sectionRead {B : DirichletEigenbasis (tetrahedronInterior v)}
    {y : Path} {nv e : Point} {row : Row} (h : AltitudeEndChainRead B y nv e row L) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    ∃ r₁ size : ℝ, 0 < r₁ ∧ 0 < size ∧
      ∀ (X : RaySection v L) (P : SectionProfile) (inner outer η₀ : ℝ), 0 < η₀ →
        EndSectionAt y nv r₀ r₁ size X P inner outer η₀ → P.frame 0 = e →
        AltitudeSectionRead B X (endMass P) row := by
  obtain ⟨r, D, Φ, hbase, hframe, reads, growth, ⟨δ, hδ, value⟩, base⟩ := h
  obtain ⟨t₁, ht₁, read⟩ := reads r₀ hr₀
  obtain ⟨b, b₁, rb, size, hb, hb₁, hrb, hsize, hone, basev⟩ := base t₁ ht₁
  have hr₁ : 0 < min (rb / 3) t₁ := lt_min (by linarith) ht₁
  refine ⟨min (rb / 3) t₁, size, hr₁, hsize, fun X P inner outer η₀ hη₀ E he => ?_⟩
  obtain ⟨η₁, hη₁, hbv⟩ := basev X P inner outer η₀ r₀ _ hη₀ E he
  obtain ⟨ε, η, hε, hη, sum⟩ := read b b₁ hb hb₁ _ hr₁ (min_le_right _ _)
    (fun z hz => hone z (Metric.ball_subset_ball
      (by linarith [min_le_left (rb / 3) t₁]) hz)) X P inner outer η₀ hη₀ E.flat E.profile
    (E.origin.trans hbase.symm) (he.trans hframe.symm) E.tight η₁ _ hη₁ (growth _).1 (growth _).2
    hbv
  refine ⟨δ, ε, η, hδ, hε, hη, fun χ hχ ρ hρ m θ hθ w hw => ⟨0, ?_⟩⟩
  refine rapidDecay_of_eq ((sum ρ hρ m θ hθ w hw).add
    (value χ hχ (∫ t, P.profile t) ρ ε hρ)) fun k => ?_
  have hmass : -((∫ t, P.profile t) / (8 * Real.pi)) = -(endMass P / (4 * Real.pi)) := by
    rw [E.profile.integral_eq]
    ring
  rw [hmass, Polynomial.eval_zero]
  push_cast
  ring

/-- **The chain at a tied end.** At each end with a tied perpendicular row there are straight
windows before an edge such that at every small distance before it there is a chain that reads the
row. -/
def AltitudeTiedEndChain : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (B : DirichletEigenbasis (tetrahedronInterior v))
      (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        (∀ i, ProperOwner (rows i)) → ∀ K ∈ carriers v L, ∀ (carried : Finset (Fin n))
          (x : ℝ → Path) (width : ℝ) (endRow : Bool → Fin n),
          AltitudeStraightData rows K carried x width endRow none → ∀ b : Bool,
            TiedPerpendicular (rows (endRow b)).row →
            ∃ (nv : Point) (tA ξ₀ x₁ : ℝ), IncomingWindow v x width b 0 nv tA ξ₀ ∧ 0 < x₁ ∧
              ∀ h ∈ Ioc 0 x₁, ∀ e : Point, ‖e‖ = 1 → ⟪nv, e⟫ = 0 →
                (∀ u ∈ Icc (h - ξ₀) h, timeShift (x (endParam width b)) (tA - h) u =
                  timeShift (x (endParam width b)) (tA - h) 0 + u • e) →
                AltitudeEndChainRead B (timeShift (x (endParam width b)) (tA - h)) nv e
                  (rows (endRow b)).row L

/-- **The chain at the apex end of a band with one tie.** The same at the end `0` when its row is
the apex row. -/
def AltitudeApexEndChain : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (B : DirichletEigenbasis (tetrahedronInterior v))
      (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        (∀ i, ProperOwner (rows i)) → ∀ K ∈ carriers v L, ∀ (carried : Finset (Fin n))
          (x : ℝ → Path) (width : ℝ) (endRow : Bool → Fin n),
          AltitudeStraightData rows K carried x width endRow none →
            (rows (endRow false)).row.owner = .apex →
            ∃ (nv : Point) (tA ξ₀ x₁ : ℝ), IncomingWindow v x width false 0 nv tA ξ₀ ∧ 0 < x₁ ∧
              ∀ h ∈ Ioc 0 x₁, ∀ e : Point, ‖e‖ = 1 → ⟪nv, e⟫ = 0 →
                (∀ u ∈ Icc (h - ξ₀) h, timeShift (x (endParam width false)) (tA - h) u =
                  timeShift (x (endParam width false)) (tA - h) 0 + u • e) →
                AltitudeEndChainRead B (timeShift (x (endParam width false)) (tA - h)) nv e
                  (rows (endRow false)).row L

/-- The end of the section `α`. -/
def altitudeEnd (α : Fin 2) : Bool := decide (α = 1)

/-- **The remainder of an altitude band** beside one tight section at each end, both with small
radii. -/
def AltitudeEndRemainder : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (B : DirichletEigenbasis (tetrahedronInterior v))
      (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        (∀ i, ProperOwner (rows i)) → ∀ K ∈ carriers v L, ∀ (carried : Finset (Fin n))
          (x : ℝ → Path) (width : ℝ) (endRow : Bool → Fin n),
          AltitudeStraightData rows K carried x width endRow none →
            ∃ ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ (nv : Fin 2 → Point) (tA ξ₀ h : Fin 2 → ℝ),
              (∀ α, IncomingWindow v x width (altitudeEnd α) 0 (nv α) (tA α) (ξ₀ α)) →
              (∀ α, 0 < h α ∧ h α ≤ ξ₀ α ∧ h α ≤ ξ₁) →
              ∃ R : ℝ, 0 < R ∧ ∀ r₀ ∈ Ioc 0 R, ∃ r₁ size : ℝ, 0 < r₁ ∧ 0 < size ∧
                ∀ (X : Fin 2 → RaySection v L) (P : Fin 2 → SectionProfile)
                  (inner outer η₀ : Fin 2 → ℝ), (∀ α, 0 < η₀ α) →
                  (∀ α, EndSectionAt
                    (timeShift (x (endParam width (altitudeEnd α))) (tA α - h α)) (nv α) r₀ r₁
                    size (X α) (P α) (inner α) (outer α) (η₀ α)) →
                  ∃ η ε : ℝ, 0 < η ∧ 0 < ε ∧ BandRemainder v L B K η ε X (fun _ => (0 : Fin 1))
                    (fun α => endMass (P α)) width

/-- **The sections of an altitude band** from the chains at its ends and the remainder. -/
theorem altitudeCarriedSections_of_ends (tied : AltitudeTiedEndChain)
    (apexEnd : AltitudeApexEndChain) (remainder : AltitudeEndRemainder) :
    AltitudeCarriedSections := by
  classical
  intro v hv hs B L hL hfirst n rows census proper K hK carried x width endRow data
  have chains : ∀ α : Fin 2, ∃ (nv : Point) (tA ξ₀ x₁ : ℝ),
      IncomingWindow v x width (altitudeEnd α) 0 nv tA ξ₀ ∧ 0 < x₁ ∧
        ∀ h ∈ Ioc 0 x₁, ∀ e : Point, ‖e‖ = 1 → ⟪nv, e⟫ = 0 →
          (∀ u ∈ Icc (h - ξ₀) h, timeShift (x (endParam width (altitudeEnd α))) (tA - h) u =
            timeShift (x (endParam width (altitudeEnd α))) (tA - h) 0 + u • e) →
          AltitudeEndChainRead B (timeShift (x (endParam width (altitudeEnd α))) (tA - h)) nv e
            (rows (endRow (altitudeEnd α))).row L := by
    intro α
    have T := tied v hv hs B L hL hfirst n rows census proper K hK carried x width endRow data
    fin_cases α
    · change ∃ (nv : Point) (tA ξ₀ x₁ : ℝ), IncomingWindow v x width false 0 nv tA ξ₀ ∧ _
      rcases data.bottom with ⟨ho, -⟩ | ht
      · exact apexEnd v hv hs B L hL hfirst n rows census proper K hK carried x width endRow
          data ho
      · exact T false ht
    · exact T true data.top
  choose nv tA ξ₀ x₁ hwin hx₁ chain using chains
  obtain ⟨ξ₁, hξ₁, hrem⟩ := remainder v hv hs B L hL hfirst n rows census proper K hK carried x
    width endRow data
  have hξ (α : Fin 2) : ∃ ξ, ξ ∈ Ioc 0 (ξ₀ α) ∧ ξ ≤ x₁ α ∧ ξ ≤ ξ₁ :=
    ⟨min (ξ₀ α) (min (x₁ α) ξ₁), ⟨lt_min (hwin α).pos (lt_min (hx₁ α) hξ₁), min_le_left _ _⟩,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  choose ξ hξI hξx hξ1 using hξ
  choose h hh e he hne hray Rs hRs sec using fun α =>
    exists_altitude_endSections hv hs hL hfirst.symm.le hK data (hwin α) (hξI α)
  obtain ⟨R, hR, hrem⟩ := hrem nv tA ξ₀ h hwin fun α =>
    ⟨(hh α).1, (hh α).2.trans (hξI α).2, (hh α).2.trans (hξ1 α)⟩
  have hmin (f : Fin 2 → ℝ) (hf : ∀ α, 0 < f α) : ∃ c, 0 < c ∧ ∀ α, c ≤ f α :=
    ⟨min (f 0) (f 1), lt_min (hf 0) (hf 1), fun α => by
      fin_cases α
      exacts [min_le_left _ _, min_le_right _ _]⟩
  obtain ⟨r₀, hr₀, hr₀le⟩ := hmin (fun α => min R (Rs α)) fun α => lt_min hR (hRs α)
  obtain ⟨r₁R, sizeR, hr₁R, hsizeR, hrem⟩ :=
    hrem r₀ ⟨hr₀, (hr₀le 0).trans (min_le_left _ _)⟩
  have reads (α : Fin 2) := (chain α (h α) ⟨(hh α).1, (hh α).2.trans (hξx α)⟩ (e α) (he α)
    (hne α) (hray α)).sectionRead hr₀
  choose r₁e sizee hr₁e hsizee read using reads
  obtain ⟨r₁, hr₁, hr₁le⟩ := hmin (fun α => min r₁R (r₁e α)) fun α => lt_min hr₁R (hr₁e α)
  obtain ⟨size, hsize, hsizele⟩ := hmin (fun α => min sizeR (sizee α))
    fun α => lt_min hsizeR (hsizee α)
  choose X P inner outer η₀ hη₀ E frame _ using fun α =>
    sec α r₀ ⟨hr₀, (hr₀le α).trans (min_le_right _ _)⟩ r₁ size hr₁ hsize
  obtain ⟨η, ε, hη, hε, hR'⟩ := hrem X P inner outer η₀ hη₀ fun α =>
    (E α).mono ((hr₁le α).trans (min_le_left _ _)) ((hsizele α).trans (min_le_left _ _))
  refine ⟨2, X, fun α => endMass (P α), fun α => endRow (altitudeEnd α), ?_, ?_,
    fun α => exists_sampling_realizes (X α) hL (hη₀ α) (E α).flat.separates,
    ⟨η, ε, hη, hε, hR'⟩,
    fun α => read α (X α) (P α) (inner α) (outer α) (η₀ α) (hη₀ α)
      ((E α).mono ((hr₁le α).trans (min_le_right _ _))
        ((hsizele α).trans (min_le_right _ _))) (frame α)⟩
  · intro α β hαβ
    have hne' := data.ne
    fin_cases α <;> fin_cases β
    · rfl
    · exact absurd hαβ hne'
    · exact absurd hαβ.symm hne'
    · rfl
  · rw [data.carried_eq]
    ext i
    simp [altitudeEnd, Fin.exists_fin_two, eq_comm]

/-- **The carriers of altitude rows**, from the chains at the ends of the bands and the
remainder. -/
theorem evaluationOf_altitudeRow_of_ends (forbidden : ForbiddenTrace)
    (comparison : LocalComparison) (regular : ModelsRegular) (isolation : PeriodIsolation)
    (tied : AltitudeTiedEndChain) (apexEnd : AltitudeApexEndChain)
    (remainder : AltitudeEndRemainder) : EvaluationOf AltitudeRow :=
  evaluationOf_altitudeRow_of_sections forbidden comparison regular isolation apexOnlyGeometry
    (altitudeCarriedSections_of_ends tied apexEnd remainder)

end HearingTetrahedra.Wave.RowEvaluation
