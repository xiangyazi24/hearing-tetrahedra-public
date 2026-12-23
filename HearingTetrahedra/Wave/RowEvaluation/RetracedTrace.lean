import HearingTetrahedra.Wave.RowEvaluation.RetracedChoices

/-!
# The choices for a retraced perpendicular

The cutoff in the directions is chosen from the front of the edge, the density and the clear
path. The apertures of the marks between are chosen from the last mark backwards. Then the
apertures at the base point, the step function and the laws of the delays are chosen.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The aperture `c` is smooth with support near `x` and is one near `x`. -/
def IsAperture (c : Point → ℝ) (x : Point) (R : ℝ) : Prop :=
  ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ tsupport c ⊆ Metric.ball x R ∧ c =ᶠ[𝓝 x] 1

/-- An aperture in a larger ball. -/
theorem IsAperture.mono {c : Point → ℝ} {x : Point} {R R' : ℝ} (h : IsAperture c x R)
    (hR : R ≤ R') : IsAperture c x R' :=
  ⟨h.1, h.2.1, h.2.2.1.trans (Metric.ball_subset_ball hR), h.2.2.2⟩

/-- The points where an aperture does not vanish. -/
theorem IsAperture.norm_le {c : Point → ℝ} {x : Point} {R : ℝ} (h : IsAperture c x R) {y : Point}
    (hy : c y ≠ 0) : ‖y - x‖ ≤ R := by
  have h1 := h.2.2.1 (subset_tsupport c hy)
  rw [Metric.mem_ball, dist_eq_norm] at h1
  exact h1.le

namespace RetracedRay

variable {r : ℕ} {D : RetracedRay r} {row : Row} {L : ℝ}

/-- **The chain of a retraced perpendicular.** There are apertures in arbitrarily small balls about
the centres of the marks such that, for every step function and all sufficiently concentrated
laws of the delays, the trace of the chain is the circle integral of the row up to rapid decay. -/
theorem Fits.exists_chain (h : D.Fits row L) (hL : 0 < L) (front : WedgeFrontKernel)
    (regular : ModelsRegular) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ R' : ℝ, 0 < R' →
      ∃ c : Fin (r + 3) → Point → ℝ, (∀ j, IsAperture (c j) (D.markCenter j) R') ∧
        ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r₁, 0 < r₁ → r₁ < r₀ → ∀ f, StepFunction r₁ f →
          ∃ t : ℝ, 0 < t ∧ ∀ δ ε η, δ ≤ t → ε ≤ t → η ≤ t → ∀ κ ρ g,
            DelayLaws D.delay L δ ε η κ ρ g → ∀ χ, CircleCutoff χ δ₀ → RapidDecay fun k =>
              chainTrace (fun j => (D.models row j).modes (D.places j))
                (fun z => ((D.chainWeight c κ g f z : ℝ) : ℂ)) k - rowCircle χ L row k := by
  obtain ⟨δ₀, hδ₀, hlimit⟩ := exists_retraced_limit h.half h.azimuth_lt h.value h.angle hL
  refine ⟨δ₀, hδ₀, fun R' hR' => ?_⟩
  obtain ⟨s, hs⟩ := exists_smoothCosine
  obtain ⟨ρ₂, R, hρ₂, hR, hclear⟩ := h.exists_clear hs
  obtain ⟨ε₁, hε₁, hfront⟩ := h.exists_front front hs
  have hb0 := abs_lt.mp h.azimuth_lt
  have hν0 : (1 : ℝ) ≠ Real.cos (Real.pi * row.key.nu) := by
    have h3 := den_zero_ne row.key
    rw [Key.den, Real.arctan_zero, mul_zero, Real.cos_zero] at h3
    exact sub_ne_zero.mp h3
  have hν1 : Real.cos (row.key.nu * (2 * D.azimuth)) ≠ Real.cos (Real.pi * row.key.nu) := by
    have h3 := h.regular
    rw [Key.den, Real.arctan_tan hb0.1 hb0.2] at h3
    have h4 : row.key.nu * (2 * D.azimuth) = 2 * row.key.nu * D.azimuth := by ring
    rw [h4]
    exact sub_ne_zero.mp h3
  obtain ⟨ε₂, hε₂, hdensity⟩ := exists_edgeDensity hν0 hν1
  let ρ₃ := min ρ₂ (1 / 8)
  have hρ₃ : 0 < ρ₃ := lt_min hρ₂ (by norm_num)
  obtain ⟨b, hb, _, hbs, rb, hrb, hb1⟩ := exists_cutoff (0 : Dir)
    (lt_min hε₁ (lt_min hε₂ hρ₃))
  have hb1' : b =ᶠ[𝓝 0] 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : Dir) hrb] with d hd
    exact hb1 d hd
  obtain ⟨hq, hqs⟩ := hdensity b hb (hbs.trans (Metric.ball_subset_ball
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hqs' : tsupport (edgeDensity row.key.nu D.azimuth b) ⊆ Metric.closedBall 0 ρ₃ :=
    hqs.trans (hbs.trans ((Metric.ball_subset_ball ((min_le_right _ _).trans
      (min_le_right _ _))).trans Metric.ball_subset_closedBall))
  obtain ⟨ρ₁, hρ₁, t₁, ht₁, hone₁⟩ := exists_window (D.reach + D.start) hε₁
  obtain ⟨δ₁, hδ₁, hfront⟩ := hfront ρ₁ hρ₁ b hb
    (hbs.trans (Metric.ball_subset_ball (min_le_left _ _))) hb1'
  obtain ⟨e1, e2⟩ := contDiff_edge D.edge hs D.azimuth
  have hunit : ∀ d₀ ∈ Metric.closedBall (0 : Dir) ρ₃,
      ∀ᶠ d in 𝓝 d₀, ‖edgeDir D.edge s D.azimuth d‖ = 1 := by
    intro d₀ hd₀
    have h3 : ‖d₀‖ < 1 / 4 := (mem_closedBall_zero_iff.mp hd₀).trans_lt
      ((min_le_right _ _).trans_lt (by norm_num))
    filter_upwards [continuous_norm.continuousAt.eventually (Iio_mem_nhds h3)] with d hd
    exact norm_edgeDir D.edge hs D.azimuth (sq_add_sq_lt hd 0 1)
  have hclear' := hclear.mono (Metric.closedBall_subset_closedBall (min_le_left ρ₂ (1 / 8))) le_rfl
  obtain ⟨c, hc, δ₂, hδ₂, hpath⟩ := exists_path_transport (isCompact_closedBall (0 : Dir) ρ₃) hR
    hclear' e1 e2 hunit (min R' (min δ₁ R)) (lt_min hR' (lt_min hδ₁ hR))
  rw [h.returns] at hpath
  obtain ⟨c₂, h2c⟩ : ∃ c₂, IsAperture c₂ D.base (min R' δ₂) :=
    exists_aperture D.base (lt_min hR' hδ₂)
  obtain ⟨ε₃, hsection⟩ := sectionData_retraced h.frame h.turn row.key.skewPos h.angle hL hs hq
    (hqs'.trans (Metric.closedBall_subset_closedBall (min_le_right _ _)))
  obtain ⟨c₀, h0s, h0c, h0b, r₀, hr₀, h0one, hstep⟩ := exists_base_moment hsection
    (AffineIsometryEquiv.refl ℝ Point) (c := fun y => (c₂ y : ℂ))
    (Complex.ofRealCLM.contDiff.comp h2c.1) (h2c.2.1.comp_left (g := Complex.ofReal) rfl)
    (by filter_upwards [h2c.2.2.2] with y hy; simp [hy])
    (R' := min R' (min δ₁ δ₂)) (lt_min hR' (lt_min hδ₁ hδ₂)) hδ₀
  have h0a : IsAperture c₀ D.base (min R' (min δ₁ δ₂)) := by
    refine ⟨h0s, h0c, h0b, ?_⟩
    filter_upwards [Metric.ball_mem_nhds D.base hr₀] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact h0one y hy
  let c' : Fin (r + 3) → Point → ℝ :=
    Fin.cons c₀ (Fin.snoc (α := fun _ => Point → ℝ) c c₂)
  have c1 (j : Fin (r + 1)) : c' j.castSucc.succ = c j := by
    simp only [c', Fin.cons_succ, Fin.snoc_castSucc]
  have c2 : c' (Fin.last (r + 2)) = c₂ := by
    rw [← Fin.succ_last]
    simp only [c', Fin.cons_succ, Fin.snoc_last]
  have m1 (j : Fin (r + 1)) : D.markCenter j.castSucc.succ = D.center j.castSucc := by
    simp only [markCenter, Fin.cons_succ]
  have m2 : D.markCenter (Fin.last (r + 2)) = D.base := by
    rw [← Fin.succ_last]
    simp only [markCenter, Fin.cons_succ, h.returns]
  have hap (j) : IsAperture (c' j) (D.markCenter j) R' := by
    refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
    · exact h0a.mono (min_le_left _ _)
    · rw [Fin.succ_last, c2, m2]
      exact h2c.mono (min_le_left _ _)
    · rw [c1, m1]
      exact IsAperture.mono (hc j) (min_le_left _ _)
  have hfirst : IsAperture (c' (0 : Fin (r + 2)).succ) (D.center 0) (min R' (min δ₁ R)) := by
    have h3 := hc 0
    rw [← c1] at h3
    exact h3
  refine ⟨c', hap, r₀, hr₀, fun r₁ hr₁ hr₁' f hf => ?_⟩
  obtain ⟨β, hβ, hβs, hβ1, η₁, hη₁, hbase⟩ := hstep r₁ hr₁ hr₁' f hf
  obtain ⟨κ₁, k1, k2, k3, t₂, ht₂, hone₂⟩ := exists_cutoff (0 : ℝ) hη₁
  let t := min (t₁ / (3 * (r + 1))) (min t₂ δ₂)
  have hr1 : (0 : ℝ) < r + 1 := by positivity
  have ht : 0 < t := lt_min (by positivity) (lt_min ht₂ hδ₂)
  have ht3 : t * (3 * (r + 1)) ≤ t₁ := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hrt : (r + 1) * t ≤ t₁ / 3 := by linarith
  have ht4 : t ≤ t₁ / 3 := (le_mul_of_one_le_left ht.le (by
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])).trans hrt
  refine ⟨t, ht, fun δ ε η hδ hε hη κ ρ g hlaws χ hχ => ?_⟩
  refine h.rapidDecay_chain regular hlimit hs hb hb1' hq hqs'
    (ρ₁ := ρ₁) ⟨contDiff_infty.mpr hρ₁.smooth, hρ₁.compact⟩ hfront (c := c')
    (fun j => ⟨(hap j).1, (hap j).2.1⟩)
    (hfirst.2.2.1.trans (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))))
    (h0a.2.2.1.trans (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))))
    (δ₂ := δ₂) (by simpa only [c1] using hpath)
    (fun y hy => (h0a.norm_le hy).trans ((min_le_right _ _).trans (min_le_right _ _)))
    (fun y hy => ?_) (fun y hy => ?_) hf hβ hβs hβ1 (κ₁ := κ₁) ⟨k1, k2⟩ (η₁ := η₁) ?_ ?_
    (t₁ := t₁) (t₂ := t₂) hone₁ (fun s hs => hone₂ s (by rwa [Real.dist_eq]))
    ((mul_le_mul_of_nonneg_left hδ hr1.le).trans hrt)
    (hδ.trans ((min_le_right _ _).trans (min_le_right _ _))) (hε.trans ht4) (hη.trans ht4)
    (hη.trans ((min_le_right _ _).trans (min_le_left _ _))) hlaws hχ
  · rw [c2] at hy
    exact (h2c.norm_le hy).trans (min_le_right _ _)
  · refine hclear.2.1 y (Metric.ball_subset_ball ?_ (hfirst.2.2.1 (subset_tsupport _ hy)))
    exact (min_le_right _ _).trans (min_le_right _ _)
  · refine k3.trans fun s hs => ?_
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hs
    exact ⟨hs.1.le, hs.2.le⟩
  · rw [c2]
    exact hbase

end RetracedRay

end HearingTetrahedra.Wave.RowEvaluation
