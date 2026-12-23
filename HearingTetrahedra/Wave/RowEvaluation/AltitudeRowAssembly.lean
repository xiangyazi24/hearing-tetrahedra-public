import HearingTetrahedra.Wave.ImageEvaluation.SectionCover
import HearingTetrahedra.Wave.OrbitCover.AltitudeStraight
import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkChain
import HearingTetrahedra.Wave.RowEvaluation.BandPiece

/-!
# Evaluation of the carriers of altitude rows

The carrier of an altitude row is the apex ray alone or a straight band of retracing members.
The apex ray alone gives the circle integral of its row. A band of width `w` gives the glide
profile with the coefficient `-w / (4π)` and the circle integral of every carried row, each with
weight one. The band is divided into one section at each carried row and a remainder.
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

/-- **The geometry of the apex ray alone.** If the apex row is the only carried row, then the ray
has the data of the apex chain, with one directed orbit. -/
def ApexOnlyGeometry : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        (∀ i, ProperOwner (rows i)) → ∀ K ∈ carriers v L, ∀ a : Fin n,
          (∀ i, i = a ↔ PeriodicTrace.Carries v L K (rows i).contact) → (rows a).row.owner = .apex →
          AltitudeRow (rows a).row →
          ∃ (r : ℕ) (D : ApexChain r) (O : DirectedOrbit v L), D.Fits (rows a).row L ∧
            HasLinkModels v (r := r) (Fin.cons D.base D.center)
              (linkDelay D.firstDelay D.delay)
              (linkModels (.edgeProduct (rows a).row.key.angle) D.model)
              (linkPlaces D.edge D.place) ∧
            OrbitCover K (fun _ : Unit => O) ∧ O.path 0 = D.base ∧ O.dir = D.frame 0 ∧
            (∀ l, D.center l.castSucc = O.path (lateTime L D.delay l)) ∧
            ∀ y ∈ rays v L, y 0 = O.path 0 →
              (∀ l, y (lateTime L D.delay l) = O.path (lateTime L D.delay l)) → y = O.path

/-- **The reading of one section of an altitude band** at the row `row`: summed over the marks,
minus the transverse mass over `4π` times the glide profile, a multiple of the pure oscillation,
and the whole circle of the row. -/
def AltitudeSectionRead (B : DirichletEigenbasis (tetrahedronInterior v)) (X : RaySection v L)
    (mass : ℝ) (row : Row) : Prop :=
  ∃ δ ε η : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < η ∧
    ∀ χ : ℝ → ℝ, CircleCutoff χ δ → ∀ ρ : ℝ → ℝ, WindowCutoff ρ L ε →
      ∀ (m : ℕ) (θ : (Fin (m + 2) → ℝ) → ℝ), Sampling θ ρ η →
        ∀ w : Fin (m + 2) → MarkedPoint (m + 1) → ℝ,
          (∀ j, X.Realizes ε (rotatedLaw θ j) (w j)) →
          ∃ q : Polynomial ℂ, RapidDecay fun k =>
            (∑ j, dirichletTrace B (w j) k) +
              ((mass / (4 * Real.pi) : ℝ) : ℂ) * glideProfile L k -
              q.eval (k : ℂ) * Complex.exp (Complex.I * ((k * L : ℝ) : ℂ)) -
              rowCircle χ L row k

/-- **The sections of an altitude band.** A straight altitude carrier has one section for every
carried row, such that the sections are realized by all fine samplings, every section is read at
its row and the rest of the band is a remainder. -/
def AltitudeCarriedSections : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (B : DirichletEigenbasis (tetrahedronInterior v))
      (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        (∀ i, ProperOwner (rows i)) → ∀ K ∈ carriers v L, ∀ (carried : Finset (Fin n))
          (x : ℝ → Path) (width : ℝ) (endRow : Bool → Fin n),
          AltitudeStraightData rows K carried x width endRow none →
          ∃ (q : ℕ) (X : Fin q → RaySection v L) (mass : Fin q → ℝ) (row : Fin q → Fin n),
            Function.Injective row ∧ Finset.univ.image row = carried ∧
            (∀ α, ∃ η₁ ε₁ : ℝ, 0 < η₁ ∧ 0 < ε₁ ∧ ∀ e, e ≤ ε₁ → ∀ η, η ≤ η₁ →
              ∀ (m : ℕ) (θ : (Fin (m + 2) → ℝ) → ℝ) (ρ : ℝ → ℝ), Sampling θ ρ η →
                tsupport ρ ⊆ Ioo (L - e) (L + e) →
                ∀ j, ∃ w, (X α).Realizes e (rotatedLaw θ j) w) ∧
            (∃ η ε : ℝ, 0 < η ∧ 0 < ε ∧
              BandRemainder v L B K η ε X (fun _ => (0 : Fin 1)) mass width) ∧
            ∀ α, AltitudeSectionRead B (X α) (mass α) (rows (row α)).row

/-- A sampling with a fine mesh is a sampling with every coarser mesh. -/
private theorem sampling_le {m : ℕ} {θ : (Fin (m + 1) → ℝ) → ℝ} {ρ : ℝ → ℝ} {η η' : ℝ}
    (h : Sampling θ ρ η) (he : η ≤ η') : Sampling θ ρ η' :=
  ⟨h.smooth, h.compact, fun s hs j => ⟨(h.gap s hs j).1, (h.gap s hs j).2.trans_le he⟩,
    h.total, h.law⟩

/-- A realization for a window is a realization for every larger window. -/
private theorem realizes_le {m : ℕ} {X : RaySection v L} {ε ε' : ℝ}
    {Φ : (Fin (m + 2) → ℝ) → ℝ} {w : MarkedPoint (m + 1) → ℝ} (h : X.Realizes ε Φ w)
    (hε : ε ≤ ε') : X.Realizes ε' Φ w :=
  ⟨h.smooth, h.compact, h.gap, fun z hz => (h.window z hz).trans_le hε, h.passing, h.other⟩

/-- There is no fine sampling with one mark. -/
private theorem no_sampling_one {θ : (Fin 1 → ℝ) → ℝ} {ρ : ℝ → ℝ} {η ε : ℝ}
    (hθ : Sampling θ ρ η) (hρ : WindowCutoff ρ L ε) (hη : η ≤ L / 2) (hε : ε ≤ L / 2) :
    False := by
  have hρc : Continuous ρ := (hρ.smooth 0).continuous
  have h1 : 0 < ∫ t, ρ t * ρ t :=
    (hρc.mul hρc).integral_pos_of_hasCompactSupport_nonneg_nonzero (hρ.compact.mul_left)
      (fun t => mul_self_nonneg _) (x := L) (by rw [hρ.near_one.eq_of_nhds]; simp)
  have h2 := hθ.law (fun t => (ρ t : ℂ)) (Complex.continuous_ofReal.comp hρc)
  have h3 : ∀ s, (θ s : ℂ) * (ρ (∑ j, s j) : ℂ) = 0 := fun s => by
    by_cases hs : θ s = 0
    · simp [hs]
    by_cases hr : ρ (∑ j, s j) = 0
    · rw [hr, Complex.ofReal_zero, mul_zero]
    have h4 := (hθ.gap s (subset_tsupport _ hs) 0).2
    have h5 := (hρ.support (subset_tsupport _ hr)).1
    rw [Fin.sum_univ_one] at h5
    linarith
  simp only [h3, integral_zero, ← Complex.ofReal_mul] at h2
  rw [integral_complex_ofReal] at h2
  exact h1.ne (by exact_mod_cast h2)

/-- The trace of a selected weight is the trace of the remainder and the traces of the
realizations of the sections. -/
private theorem dirichletTrace_split {m : ℕ} (B : DirichletEigenbasis (tetrahedronInterior v))
    {ι : Type*} [Fintype ι] {a : MarkedPoint m → ℝ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) {w : ι → Fin (m + 1) → MarkedPoint m → ℝ}
    (hw : ∀ α j, ContDiff ℝ ∞ (w α j)) (hwc : ∀ α j, HasCompactSupport (w α j)) (k : ℝ) :
    dirichletTrace B a k =
      dirichletTrace B (fun z => a z - ∑ α, ∑ j, w α j (rotate j z)) k +
        ∑ α, ∑ j, dirichletTrace B (w α j) k := by
  have hr (j : Fin (m + 1)) : ContDiff ℝ ∞ (rotate (m := m) j) := by
    unfold rotate
    exact (contDiff_pi.2 fun i => (contDiff_apply ℝ Point _).comp contDiff_fst).prodMk
      (contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ _).comp contDiff_snd)
  let h (j : Fin (m + 1)) : MarkedPoint m ≃ₜ MarkedPoint m :=
    { toFun := rotate j
      invFun := rotate (-j)
      left_inv := fun z => by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [rotate]
      right_inv := fun z => by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [rotate]
      continuous_toFun := (hr j).continuous
      continuous_invFun := (hr (-j)).continuous }
  have h1 (α : ι) (j : Fin (m + 1)) : ContDiff ℝ ∞ fun z => w α j (rotate j z) :=
    (hw α j).comp (hr j)
  have h2 (α : ι) (j : Fin (m + 1)) : HasCompactSupport fun z => w α j (rotate j z) :=
    (hwc α j).comp_homeomorph (h j)
  have h3 (α : ι) : ContDiff ℝ ∞ fun z => ∑ j, w α j (rotate j z) :=
    ContDiff.sum fun j _ => h1 α j
  have h4 (α : ι) : HasCompactSupport fun z => ∑ j, w α j (rotate j z) :=
    hasCompactSupport_sum _ _ fun j _ => h2 α j
  have h5 : ContDiff ℝ ∞ fun z => ∑ α, ∑ j, w α j (rotate j z) := ContDiff.sum fun α _ => h3 α
  have h6 : HasCompactSupport fun z => ∑ α, ∑ j, w α j (rotate j z) :=
    hasCompactSupport_sum _ _ fun α _ => h4 α
  rw [dirichletTrace_sub B ha hac h5 h6, dirichletTrace_sum B Finset.univ
    (fun α _ => h3 α) (fun α _ => h4 α)]
  have h7 (α : ι) : dirichletTrace B (fun z => ∑ j, w α j (rotate j z)) k =
      ∑ j, dirichletTrace B (w α j) k := by
    rw [dirichletTrace_sum B Finset.univ (fun j _ => h1 α j) (fun j _ => h2 α j)]
    exact Finset.sum_congr rfl fun j _ => dirichletTrace_rotate B j (w α j) k
  simp only [h7, sub_add_cancel]

/-- **The sum over the sections of a retraced band.** There is one directed family, so the glide
coefficient is `-width / (4π)`. -/
theorem carrierEvaluation_of_sections (B : DirichletEigenbasis (tetrahedronInterior v))
    (hL : 0 < L) {K : Set Path} {n : ℕ} (rows : Fin n → Row) {carried : Finset (Fin n)}
    {q : ℕ} {X : Fin q → RaySection v L} {mass : Fin q → ℝ} {row : Fin q → Fin n}
    (inj : Function.Injective row) (image : Finset.univ.image row = carried) {width : ℝ}
    (realized : ∀ α, ∃ η₁ ε₁ : ℝ, 0 < η₁ ∧ 0 < ε₁ ∧ ∀ e, e ≤ ε₁ → ∀ η, η ≤ η₁ →
      ∀ (m : ℕ) (θ : (Fin (m + 2) → ℝ) → ℝ) (ρ : ℝ → ℝ), Sampling θ ρ η →
        tsupport ρ ⊆ Ioo (L - e) (L + e) → ∀ j, ∃ w, (X α).Realizes e (rotatedLaw θ j) w)
    (remainder : ∃ η ε : ℝ, 0 < η ∧ 0 < ε ∧
      BandRemainder v L B K η ε X (fun _ => (0 : Fin 1)) mass width)
    (reading : ∀ α, AltitudeSectionRead B (X α) (mass α) (rows (row α))) :
    CarrierEvaluation B L K rows carried := by
  obtain ⟨ηR, εR, hηR, hεR, G, E, p, -, hR⟩ := remainder
  choose δa εa ηa hδa hεa hηa hA using reading
  choose ηb εb hηb hεb hreal using realized
  have hmin (f : Fin q → ℝ) (hf : ∀ α, 0 < f α) (c : ℝ) (hc : 0 < c) :
      ∃ d, 0 < d ∧ d ≤ c ∧ ∀ α, d ≤ f α := by
    obtain ⟨d, hd, h⟩ := exists_pos_le_all hf
    exact ⟨min d c, lt_min hd hc, min_le_right _ _, fun α => (min_le_left _ _).trans (h α)⟩
  obtain ⟨δ, hδ, -, hδle⟩ := hmin δa hδa 1 one_pos
  obtain ⟨ε, hε, hε', hεle⟩ := hmin (fun α => min (εa α) (εb α))
    (fun α => lt_min (hεa α) (hεb α)) (min εR (L / 2)) (lt_min hεR (by linarith))
  obtain ⟨η, hη, hη', hηle⟩ := hmin (fun α => min (ηa α) (ηb α))
    (fun α => lt_min (hηa α) (hηb α)) (min ηR (L / 2)) (lt_min hηR (by linarith))
  obtain ⟨hε1, hε2⟩ := le_min_iff.1 hε'
  obtain ⟨hη1, hη2⟩ := le_min_iff.1 hη'
  refine ⟨((-(width / (4 * Real.pi)) : ℝ) : ℂ), δ, ε, η, hδ, hε, hη, ?_⟩
  intro χ hχ ρ hρ m θ hθ A hAsel
  cases m with
  | zero => exact (no_sampling_one hθ hρ hη2 hε2).elim
  | succ m =>
    have hwin : tsupport ρ ⊆ Ioo (L - ε) (L + ε) := hρ.support
    choose w hw using fun α j => hreal α ε ((hεle α).trans (min_le_right _ _)) η
      ((hηle α).trans (min_le_right _ _)) m θ ρ hθ hwin j
    obtain ⟨nn, N, M, u, Θ, ρ', hlaw, hweights, hrest⟩ := hR m θ ρ (sampling_le hθ hη1)
      (hρ.mono hε1)
      A hAsel w (fun α j => realizes_le (hw α j) hε1)
    choose p' hp' using fun α => hA α χ (hχ.mono (hδle α)) ρ
      (hρ.mono ((hεle α).trans (min_le_left _ _))) m θ
      (sampling_le hθ ((hηle α).trans (min_le_left _ _))) (w α)
      (fun j => realizes_le (hw α j) ((hεle α).trans (min_le_left _ _)))
    have hband := (hweights 0).rapidDecay_band (hlaw 0) hL
    refine ⟨∑ α, p' α, ?_⟩
    have htotal := (hrest.add (RapidDecay.sum Finset.univ fun α _ => hp' α)).add
      (rapidDecay_neg hband)
    refine rapidDecay_of_eq htotal fun k => ?_
    have hsplit := dirichletTrace_split B (a := fun z => A z * θ z.2)
      (hAsel.smooth.mul (hθ.smooth.comp contDiff_snd)) hAsel.compact.mul_right
      (fun α j => (hw α j).smooth) (fun α j => (hw α j).compact) k
    have hfilter : Finset.univ.filter (fun _ : Fin q => (0 : Fin 1) = 0) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ => rfl
    have hconst : ((L * (width - ∑ α, mass α) : ℝ) : ℂ) / ((4 * Real.pi * L : ℝ) : ℂ) =
        ((width / (4 * Real.pi) : ℝ) : ℂ) - ∑ α, ((mass α / (4 * Real.pi) : ℝ) : ℂ) := by
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
      push_cast
      rw [← Finset.sum_div]
      field_simp
    have hcirc : ∑ α, rowCircle χ L (rows (row α)) k = ∑ i ∈ carried, rowCircle χ L (rows i) k := by
      rw [← image, Finset.sum_image fun a _ b _ h => inj h]
    dsimp only
    rw [Fin.sum_univ_one, hfilter, hconst]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Polynomial.eval_finsetSum, sub_mul]
    simp only [← Finset.sum_mul]
    rw [hcirc, hsplit, Complex.ofReal_neg]
    ring

/-- **The carriers of altitude rows** have the circle integrals of the carried rows and, for a
band of width `w`, the glide profile with the coefficient `-w / (4π)`. -/
theorem evaluationOf_altitudeRow_of_sections (forbidden : ForbiddenTrace) (comparison : LocalComparison)
    (regular : ModelsRegular) (isolation : PeriodIsolation) (apex : ApexOnlyGeometry)
    (sections : AltitudeCarriedSections) : EvaluationOf AltitudeRow := by
  classical
  intro v hv hs B L hL hfirst n rows census proper K hK carried hcarried hex
  rcases altitudeStraightCover_twoRows v hv hs L hL hfirst n rows census proper K hK carried hcarried
    hex with ⟨a, hone, hapex⟩ | ⟨x, width, endRow, data⟩
  · have halt : AltitudeRow (rows a).row := by
      obtain ⟨i, hi, h⟩ := hex
      rw [hone, Finset.mem_singleton] at hi
      exact hi ▸ h
    obtain ⟨r, D, O, fits, models, orbit, base, dir, centers, place⟩ :=
      apex v hv hs L hL hfirst n rows census proper K hK a
        (fun i => by rw [← hcarried, hone, Finset.mem_singleton]) hapex halt
    obtain ⟨δ, ε, η, hδ, hε, hη, h⟩ := fits.evaluation hv hL forbidden comparison regular models
      orbit (isolation v hv hs L hL hfirst.ge) base dir centers place B
    refine ⟨0, δ, ε, η, hδ, hε, hη, fun χ hχ ρ hρ m θ hθ A hA => ⟨0, ?_⟩⟩
    refine rapidDecay_of_eq (h χ hχ ρ hρ m θ hθ A hA) fun k => ?_
    simp only [hone, Finset.sum_singleton, Polynomial.eval_zero, zero_mul, sub_zero]
  · obtain ⟨q, X, mass, row, inj, image, realized, remainder, reading⟩ :=
      sections v hv hs B L hL hfirst n rows census proper K hK carried x width endRow data
    exact carrierEvaluation_of_sections B hL (fun i => (rows i).row) inj image realized
      remainder reading

end HearingTetrahedra.Wave.RowEvaluation
