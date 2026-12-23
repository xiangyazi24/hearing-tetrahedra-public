import HearingTetrahedra.Wave.RowEvaluation.OpticalRowStatements
import HearingTetrahedra.Wave.RowEvaluation.BandPiece
import HearingTetrahedra.Wave.OrbitCover.SectionWindows
import HearingTetrahedra.Wave.OrbitCover.FaceContact

/-!
# The evaluation of an optical two-mirror row

The carrier of an optical two-mirror row is a straight band of some width `w` with one such row
at each end. Its trace is cut into four flat end sections, one for each direction and each end,
and the remainder. Every end section of transverse mass `b` gives `-b / (4π)` times the glide
profile and half of the circle of the row at its end. The remainder of one direction gives
`-(w - b₀ - b₁) / (4π)` times the glide profile. The total is `-w / (2π)` times the glide
profile and the circles of the two rows.

The theorem `evaluationOf_opticalTwoMirror_of_sections` takes the statements on
the cover, the sections, the remainder and the reading at the ends as hypotheses.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Rigidity HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- A realization for a window is a realization for every larger window. -/
private theorem realizes_mono {m : ℕ} {X : RaySection v L} {ε ε' : ℝ}
    {Φ : (Fin (m + 2) → ℝ) → ℝ} {w : MarkedPoint (m + 1) → ℝ} (h : X.Realizes ε Φ w)
    (he : ε ≤ ε') : X.Realizes ε' Φ w :=
  ⟨h.smooth, h.compact, h.gap, fun z hz => (h.window z hz).trans_le he, h.passing, h.other⟩

/-- A sampling with a fine mesh is a sampling with every coarser mesh. -/
private theorem sampling_mono {m : ℕ} {θ : (Fin (m + 1) → ℝ) → ℝ} {ρ : ℝ → ℝ} {η η' : ℝ}
    (h : Sampling θ ρ η) (he : η ≤ η') : Sampling θ ρ η' :=
  ⟨h.smooth, h.compact, fun s hs j => ⟨(h.gap s hs j).1, (h.gap s hs j).2.trans_le he⟩,
    h.total, h.law⟩

/-- A flat section, whose windows separate, has realizations for all fine samplings. -/
theorem exists_sampling_realizes (X : RaySection v L) (hL : 0 < L) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hsep : ∃ (r : ℕ) (V : Fin r → Set ℝ), (∀ i, IsOpen (V i) ∧ (V i).Nonempty) ∧
      X.Separates V η₀) :
    ∃ η₁ ε₁ : ℝ, 0 < η₁ ∧ 0 < ε₁ ∧ ∀ e, e ≤ ε₁ → ∀ η, η ≤ η₁ →
      ∀ (m : ℕ) (θ : (Fin (m + 2) → ℝ) → ℝ) (ρ : ℝ → ℝ), Sampling θ ρ η →
        tsupport ρ ⊆ Ioo (L - e) (L + e) →
        ∀ j, ∃ w, X.Realizes e (rotatedLaw θ j) w := by
  obtain ⟨r, V, hV, hsep⟩ := hsep
  -- move every window into one period
  have hI (i : Fin r) : ∃ (a b : ℝ) (k : ℤ), a < b ∧ Ioo a b ⊆ Ioo 0 L ∧
      ∀ u ∈ Ioo a b, u + k * L ∈ V i := by
    obtain ⟨t, ht⟩ := (hV i).2
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 (hV i).1 t ht
    set s := toIcoMod hL 0 t with hs
    have hs' : s ∈ Ico 0 L := by simpa using toIcoMod_mem_Ico hL 0 t
    refine ⟨s, min (s + d) L, toIcoDiv hL 0 t, lt_min (by linarith) hs'.2,
      Ioo_subset_Ioo hs'.1 (min_le_right _ _), fun u hu => hball ?_⟩
    have h1 : s + toIcoDiv hL 0 t * L = t := by
      have h := toIcoMod_add_toIcoDiv_zsmul hL 0 t
      rwa [zsmul_eq_mul] at h
    have h2 : u < s + d := hu.2.trans_le (min_le_left _ _)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1]
  choose a b k hab hsub hmove using hI
  have hsep' : X.Separates (fun i => Ioo (a i) (b i)) η₀ := by
    intro y hy y' hy' s hs h0 h1 hw
    refine hsep y hy y' hy' s hs h0 h1 fun i => ?_
    obtain ⟨u, hu, he⟩ := hw i
    refine ⟨u + k i * L, hmove i u hu, ?_⟩
    have p1 := PeriodicRay.periodic (X.passing_subset hy)
    have p2 := PeriodicRay.periodic (X.other_subset hy')
    rw [p1.int_mul (k i) u, p2.int_mul (k i) u]
    exact he
  obtain ⟨q, W, ε₁, hε₁, _, _, hWsep, hD, hfine⟩ := exists_windowData_of_intervals X hL hη₀ hη₀
    (V := fun i => Ioo (a i) (b i)) (fun i => ⟨a i, b i, hab i, rfl, hsub i⟩) hsep'
  refine ⟨W.η, ε₁, hfine.pos, hε₁, fun e he η hη m θ ρ hθ hρ j => ?_⟩
  have hθ' := sampling_mono hθ hη
  have hR : ∀ T ∈ tsupport ρ, T ∈ {T | |T - L| < ε₁} := fun T hT => by
    have h := hρ hT
    change |T - L| < ε₁
    rw [abs_lt]
    constructor <;> linarith [h.1, h.2]
  have hfineρ : W.Fine W.η (tsupport ρ) :=
    ⟨hfine.pos, hfine.le, fun T hT => hfine.long T (hR T hT), fun l => by
      obtain ⟨c, hc, hcV, hcT⟩ := hfine.interval l
      exact ⟨c, hc, hcV, fun T hT => hcT T (hR T hT)⟩,
      fun a' ha' hlt T hT => hfine.mem a' ha' hlt T (hR T hT)⟩
  have hD' : Admissible L W.η e (W.D ∩ {p | |p.2 - L| < e}) := fun p hp => ⟨(hD p hp.1).1, hp.2⟩
  have hclear : Clear W.V (W.D ∩ {p | |p.2 - L| < e}) (tsupport (rotatedLaw θ j)) := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hfineρ.clear hθ' j s hs
    have h4 := hρ ((Sampling.rotated hθ' j hs).2)
    refine ⟨h1, ⟨h2, ?_⟩, h3⟩
    change |(∑ i, s i) - L| < e
    rw [abs_lt]
    constructor <;> linarith [h4.1, h4.2]
  exact X.exists_realizes (hWsep.mono W.V_subset) hD' (contDiff_rotatedLaw hθ.smooth j)
    (hasCompactSupport_rotatedLaw hθ.compact j) hclear

/-- There is no fine sampling with one mark. -/
private theorem false_of_sampling_one {θ : (Fin 1 → ℝ) → ℝ} {ρ : ℝ → ℝ} {η ε : ℝ}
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

/-- The bounds of a tight end section can be enlarged. -/
theorem EndSectionAt.mono {y : Path} {nv : Point} {r₀ r₁ r₁' size size' : ℝ}
    {X : RaySection v L} {P : SectionProfile} {inner outer η₀ : ℝ}
    (h : EndSectionAt y nv r₀ r₁ size X P inner outer η₀) (hr : r₁ ≤ r₁') (hs : size ≤ size') :
    EndSectionAt y nv r₀ r₁' size' X P inner outer η₀ := by
  obtain ⟨ℓ, hℓ, hℓs, h0, h1, h2⟩ := h.step
  exact ⟨h.flat, h.profile, h.small.trans_le hs, h.origin, h.across,
    ⟨ℓ, hℓ, hℓs.trans_le hs, h0, h1, h2⟩,
    ⟨fun y' hy' t ht hw u hu => (h.tight.near y' hy' t ht hw u hu).trans hr, h.tight.full⟩⟩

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

/-- **The evaluation of the optical two-mirror rows.** The glide coefficient of a band of width
`w` is `-w / (2π)`, and the carrier has the circles of the rows at both ends. -/
theorem evaluationOf_opticalTwoMirror_of_sections (cover : OpticalStraightCover)
    (sections : OpticalTightSections) (remainder : OpticalBandRemainder)
    (reading : OpticalEndReading) : EvaluationOf OpticalTwoMirror := by
  intro v hv hs B L hL hfirst n rows census proper K hK carried hcarried hex
  obtain ⟨x, width, endRow, data⟩ :=
    cover v hv hs L hL hfirst n rows census proper K hK carried hcarried hex
  choose nv tA ξ₀ hwin using fun α : Fin 2 × Bool => data.incoming α.2 α.1
  obtain ⟨ξ₁, hξ₁, hrem⟩ := remainder v hv hs B L hL hfirst n rows census proper K hK
    carried x width endRow data
  choose ξ hξpos hξle hξ1 hread using fun α => reading v hv hs B L hL hfirst n rows census
    proper K hK carried x width endRow data α (nv α) (tA α) (ξ₀ α) (hwin α) ξ₁ hξ₁
  obtain ⟨R, hR, hrem⟩ := hrem nv tA ξ₀ ξ hwin fun α => ⟨hξpos α, hξle α, hξ1 α⟩
  choose Re hRe hex' using fun α => sections v hv hs L hL hfirst n rows census proper K hK
    carried x width endRow data α (nv α) (tA α) (ξ₀ α) (hwin α) (ξ α) ⟨hξpos α, hξle α⟩
  have hmin (f : Fin 2 × Bool → ℝ) (hf : ∀ α, 0 < f α) : ∃ c, 0 < c ∧ ∀ α, c ≤ f α :=
    ⟨Finset.univ.inf' Finset.univ_nonempty f,
      (Finset.lt_inf'_iff _).2 fun α _ => hf α,
      fun α => Finset.inf'_le _ (Finset.mem_univ α)⟩
  obtain ⟨r₀, hr₀, hr₀le⟩ := hmin (fun α => min R (Re α)) fun α => lt_min hR (hRe α)
  obtain ⟨r₁R, sizeR, hr₁R, hsizeR, hrem⟩ :=
    hrem r₀ ⟨hr₀, (hr₀le (0, false)).trans (min_le_left _ _)⟩
  choose r₁e sizee hr₁e hsizee hread using fun α => hread α r₀ hr₀
  obtain ⟨r₁, hr₁, hr₁le⟩ := hmin (fun α => min r₁R (r₁e α)) fun α => lt_min hr₁R (hr₁e α)
  obtain ⟨size, hsize, hsizele⟩ := hmin (fun α => min sizeR (sizee α))
    fun α => lt_min hsizeR (hsizee α)
  choose X P inner outer η₀ hη₀ hsec using fun α =>
    hex' α r₀ ⟨hr₀, (hr₀le α).trans (min_le_right _ _)⟩ r₁ size hr₁ hsize
  obtain ⟨ηR, εR, hηR, hεR, G, E, p, _, hR'⟩ := hrem X P inner outer η₀ hη₀ fun α =>
    (hsec α).mono ((hr₁le α).trans (min_le_left _ _)) ((hsizele α).trans (min_le_left _ _))
  choose δa εa ηa hδa hεa hηa hA using fun α => hread α (X α) (P α) (inner α) (outer α)
    (η₀ α) (hη₀ α)
    ((hsec α).mono ((hr₁le α).trans (min_le_right _ _)) ((hsizele α).trans (min_le_right _ _)))
  choose ηb εb hηb hεb hreal using fun α =>
    exists_sampling_realizes (X α) hL (hη₀ α) (hsec α).flat.separates
  obtain ⟨δ, hδ, hδle⟩ := hmin δa hδa
  obtain ⟨ε, hε, hεle⟩ := hmin (fun α => min (εa α) (min (εb α) (min εR (L / 2))))
    fun α => lt_min (hεa α) (lt_min (hεb α) (lt_min hεR (by linarith)))
  obtain ⟨η, hη, hηle⟩ := hmin (fun α => min (ηa α) (min (ηb α) (min ηR (L / 2))))
    fun α => lt_min (hηa α) (lt_min (hηb α) (lt_min hηR (by linarith)))
  have hεa' (α : Fin 2 × Bool) : ε ≤ εa α := (hεle α).trans (min_le_left _ _)
  have hεb' (α : Fin 2 × Bool) : ε ≤ εb α :=
    (hεle α).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε' : ε ≤ εR ∧ ε ≤ L / 2 := le_min_iff.1
    ((hεle (0, false)).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hηa' (α : Fin 2 × Bool) : η ≤ ηa α := (hηle α).trans (min_le_left _ _)
  have hηb' (α : Fin 2 × Bool) : η ≤ ηb α :=
    (hηle α).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη' : η ≤ ηR ∧ η ≤ L / 2 := le_min_iff.1
    ((hηle (0, false)).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨((-(width / (2 * Real.pi)) : ℝ) : ℂ), δ, ε, η, hδ, hε, hη, ?_⟩
  intro χ hχ ρ hρ m θ hθ A hAsel
  cases m with
  | zero => exact (false_of_sampling_one hθ hρ hη'.2 hε'.2).elim
  | succ m =>
    have hwin : tsupport ρ ⊆ Ioo (L - ε) (L + ε) := hρ.support
    choose w hw using fun α j => hreal α ε (hεb' α) η (hηb' α) m θ ρ hθ hwin j
    obtain ⟨nn, N, M, u, Θ, ρ', hlaw, hweights, hrest⟩ := hR' m θ ρ (sampling_mono hθ hη'.1)
      (hρ.mono hε'.1) A hAsel w (fun α j => realizes_mono (hw α j) hε'.1)
    choose q hq using fun α => hA α χ (hχ.mono (hδle α)) ρ
      (hρ.mono (hεa' α)) m θ (sampling_mono hθ (hηa' α)) (w α)
      (fun j => realizes_mono (hw α j) (hεa' α))
    have hband (d : Fin 2) := (hweights d).rapidDecay_band (hlaw d) hL
    refine ⟨∑ α, q α, ?_⟩
    have htotal := (hrest.add (RapidDecay.sum Finset.univ fun α _ => hq α)).add
      (rapidDecay_neg (RapidDecay.sum Finset.univ fun d _ => hband d))
    refine rapidDecay_of_eq htotal fun k => ?_
    have hsplit := dirichletTrace_split B (a := fun z => A z * θ z.2)
      (hAsel.smooth.mul (hθ.smooth.comp contDiff_snd)) hAsel.compact.mul_right
      (fun α j => (hw α j).smooth) (fun α j => (hw α j).compact) k
    -- the glide coefficients
    have hconst (d : Fin 2) :
        ((L * (width - ∑ α ∈ Finset.univ.filter (fun α : Fin 2 × Bool => α.1 = d),
          endMass (P α)) : ℝ) : ℂ) / ((4 * Real.pi * L : ℝ) : ℂ) =
        ((width / (4 * Real.pi) : ℝ) : ℂ) -
          ∑ α ∈ Finset.univ.filter (fun α : Fin 2 × Bool => α.1 = d),
            ((endMass (P α) / (4 * Real.pi) : ℝ) : ℂ) := by
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
      push_cast
      rw [← Finset.sum_div]
      field_simp
    have hmass : ∑ d : Fin 2, ∑ α ∈ Finset.univ.filter (fun α : Fin 2 × Bool => α.1 = d),
        ((endMass (P α) / (4 * Real.pi) : ℝ) : ℂ) =
        ∑ α, ((endMass (P α) / (4 * Real.pi) : ℝ) : ℂ) :=
      Finset.sum_fiberwise _ Prod.fst _
    -- the circles of the two rows
    have hcirc : ∑ α : Fin 2 × Bool, (1 / 2 : ℂ) * rowCircle χ L (rows (endRow α.2)).row k =
        ∑ i ∈ carried, rowCircle χ L (rows i).row k := by
      rw [data.carried_eq, Finset.sum_pair data.ne, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Fin.sum_univ_two]
      ring
    have hwidth : ((-(width / (2 * Real.pi)) : ℝ) : ℂ) =
        -∑ _d : Fin 2, ((width / (4 * Real.pi) : ℝ) : ℂ) := by
      rw [Fin.sum_univ_two]
      push_cast
      ring
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hconst, sub_mul, Finset.sum_mul,
      Polynomial.eval_finsetSum]
    simp only [← Finset.sum_mul]
    rw [hmass, hcirc, hsplit, hwidth]
    ring

end HearingTetrahedra.Wave.RowEvaluation
