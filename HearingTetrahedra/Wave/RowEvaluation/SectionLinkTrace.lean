import HearingTetrahedra.Wave.RowEvaluation.LinkMoment
import HearingTetrahedra.Wave.RowEvaluation.LinkTransport
import HearingTetrahedra.Wave.RowEvaluation.SectionLinkChain

/-!
# The trace of an isolated closed ray

The apertures of the marks between are chosen from the last mark backwards. Then the apertures
at the base point, the step function and the laws of the delays are chosen. With these choices
the trace of the chain is the integral over the closed directions, and hence the prescribed
function, up to rapid decay.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

namespace SectionLink

variable {r : ℕ} {D : SectionLink r} {L : ℝ} {target : (ℝ → ℝ) → ℝ → ℂ}

/-- The later gaps are treated by images. -/
theorem Fits.byImages (h : D.Fits L target) : ∀ j, (D.model j).ByImages := by
  obtain ⟨R, _, h1⟩ := h.clear
  exact h1.byImages

/-- The modes of all gaps are regular. -/
theorem Fits.modes_regular (h : D.Fits L target) (regular : ModelsRegular) (j : Fin (r + 3)) :
    (D.modes j).Regular := by
  refine Fin.cases h.regular (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
  · simp only [modes, Fin.cons_succ, Fin.snoc_last]
    exact regular .free trivial _
  · simp only [modes, Fin.cons_succ, Fin.snoc_castSucc]
    refine regular _ ?_ _
    have h1 := h.byImages j
    cases hj : D.model j with
    | free => trivial
    | image n => trivial
    | wedge β => rw [hj] at h1; exact h1.elim
    | edgeProduct β => rw [hj] at h1; exact h1.elim

/-- The trace of the chain with fixed apertures and a fixed step function. The hypotheses are the
transport along the path and the integral at the base point. -/
theorem Fits.rapidDecay_chain (h : D.Fits L target) (regular : ModelsRegular) {δ₀ : ℝ}
    {ρ₁ : ℝ → ℝ} (hρ₁ : ContDiff ℝ ∞ ρ₁ ∧ HasCompactSupport ρ₁) {δ₁ δ₂ : ℝ}
    (hfront : HasFront D.first (fun t => (ρ₁ t : ℂ)) (edgeKernel D.dir D.shift D.density)
      (D.center 0) D.base δ₁)
    {c : Fin (r + 3) → Point → ℝ} (hc : ∀ j, ContDiff ℝ ∞ (c j) ∧ HasCompactSupport (c j))
    (hs₁ : tsupport (c (0 : Fin (r + 2)).succ) ⊆ Metric.ball (D.center 0) δ₁)
    (hs₀ : tsupport (c 0) ⊆ Metric.ball D.base δ₁)
    (hpath : PassesPath D.model D.place D.image D.delay D.base D.base D.dir D.shift
      (tsupport D.density) (fun j => c j.castSucc.succ) δ₂)
    (hs₀' : ∀ y, c 0 y ≠ 0 → ‖y - D.base‖ ≤ δ₂)
    (hs₂ : ∀ y, c (Fin.last (r + 2)) y ≠ 0 → ‖y - D.base‖ ≤ δ₂)
    (hchamber : ∀ y, c (0 : Fin (r + 2)).succ y ≠ 0 → D.place 0 y ∈ (D.model 0).images.chamber)
    {f : ℝ → ℝ} {r₁ : ℝ} (hf : StepFunction r₁ f) {β : ℝ → ℂ} (hβ : ContDiff ℝ ∞ β)
    (hβs : tsupport β ⊆ Metric.ball 0 δ₀) {κ₁ : ℝ → ℝ}
    (hκ₁ : ContDiff ℝ ∞ κ₁ ∧ HasCompactSupport κ₁) {η₁ : ℝ} (hη₁ : tsupport κ₁ ⊆ Icc (-η₁) η₁)
    (hbase : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ → ℂ, Continuous κ →
      (∃ A, 0 ≤ A ∧ TestBound κ A) → tsupport κ ⊆ Icc (-η₁) η₁ → ∀ k : ℝ, 1 ≤ k →
        ‖baseIntegral (AffineIsometryEquiv.refl ℝ Point) (c 0)
          (fun y => (c (Fin.last (r + 2)) y : ℂ)) f D.base (D.frame 0) κ k
          (fun x => dirWave (pullDir D.turn D.dir) (pullShift D.turn D.dir D.shift) D.density k
            x.1 x.2) - ((2 * Real.pi / k : ℝ) : ℂ) ^ 2 * ((∫ s : ℝ, (s : ℂ) * κ s) * ∫ u : ℝ,
              wave k (D.length (0, u)) * D.amplitude β u)‖ ≤ C / k ^ N * ∫ s, ‖κ s‖)
    {t₁ t₂ : ℝ} (h1 : ∀ s, |s - D.firstDelay| ≤ t₁ → ρ₁ s = 1)
    (h2 : ∀ s, |s - 0| ≤ t₂ → κ₁ s = 1) {δ ε η : ℝ} (hδ : (r + 1) * δ ≤ t₁ / 3)
    (hδ' : δ ≤ δ₂) (hε : ε ≤ t₁ / 3) (hη : η ≤ t₁ / 3) (hη' : η ≤ t₂)
    {κ : Fin (r + 1) → ℝ → ℝ} {ρ : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hlaws : DelayLaws D.delay L δ ε η κ ρ g) :
    RapidDecay fun k => chainTrace D.modes
      (fun z => ((linkWeight D.base (D.frame 0) c κ g f z : ℝ) : ℂ)) k -
        D.sectionIntegral β (fun T => ((T * ρ T : ℝ) : ℂ)) k := by
  have hS := h.chart_data
  let E := D.chain c ρ₁ κ₁ κ g f
  obtain ⟨_, l1, l2⟩ := chain_law (D := D) c ρ₁ κ₁ κ g f
  have hE : E.Admissible := admissible_chain h.byImages hc hρ₁ hκ₁ (fun j => ⟨hlaws.smooth j,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hlaws.support j)⟩)
    hlaws.joint_smooth hlaws.joint_compact hf hchamber
  have hmodes : E.modes = D.modes := chain_modes c ρ₁ κ₁ κ g f
  have hreg (j) : (E.modes j).Regular := by
    rw [hmodes]
    exact h.modes_regular regular j
  have hlw (j : Fin (r + 1)) : E.lw j.castSucc.succ = fun s => (κ j s : ℂ) := by
    funext s
    rw [LinkData.lw, l1]
  have hKm (l : ℝ) : Measurable (edgeKernel D.dir D.shift D.density l) :=
    ((continuous_dirWave h.dir_smooth h.shift_smooth hS.density.continuous hS.compact l).const_mul
      _).measurable
  have hKb (l : ℝ) : ∃ c, ∀ z, ‖edgeKernel D.dir D.shift D.density l z‖ ≤ c :=
    ⟨‖frontConst l‖ * ∫ d, ‖D.density d‖, fun z => by
      rw [edgeKernel, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_dirWave_le _ _ _ _ _ _) (norm_nonneg _)⟩
  let ς := pathSign D.model D.image
  let V := LinkData.movedFront D.dir D.shift D.density D.turn ς
  have hVm (l : ℝ) : Measurable (V l) :=
    ((continuous_dirWave_pair hS.dir hS.shift hS.density.continuous hS.compact l).mul
      continuous_const).measurable
  have hVb (l : ℝ) : ∃ c, ∀ z, ‖V l z‖ ≤ c :=
    ⟨(∫ d, ‖D.density d‖) * ‖ς * frontConst l‖, fun z => by
      simp only [V, LinkData.movedFront]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_dirWave_le _ _ _ _ _ _) (norm_nonneg _)⟩
  have hsend : E.Sends (edgeKernel D.dir D.shift D.density) V :=
    LinkData.sends_edge (D := E) hS.density hS.compact subset_rfl (g := D.image) (a := D.delay)
      (δ := δ₂) hpath (G := D.turn) h.turn_eq hs₀' hs₂
      (fun j => by
        rw [hlw]
        exact Complex.ofRealCLM.contDiff.comp (hlaws.smooth j))
      (fun j => by
        rw [hlw]
        exact (hlaws.complex j).1.trans (Metric.closedBall_subset_closedBall hδ'))
      (fun j => by
        rw [hlw]
        exact (hlaws.complex j).2)
  have hfront' : HasFront E.first (E.lw 0) (edgeKernel D.dir D.shift D.density) (D.center 0)
      E.base δ₁ := hfront
  have hmain := hE.exists_main hreg hKm hKb hVm hVb hfront' hs₁ hs₀ hsend
    (fun s S hg => by
      rw [l2]
      have h3 := (hlaws.joint_support (subset_tsupport g hg)).1
      refine h2 s ?_
      rw [sub_zero, abs_of_pos h3.1]
      exact h3.2.le.trans hη')
    (η := η₁) (by rwa [l2]) (LinkData.movedFront_moment hbase ς)
  have hch : ContDiff ℝ ∞ fun u : ℝ => ((0 : Plane), u) := contDiff_const.prodMk contDiff_id
  have hχ' : ContDiff ℝ ∞ fun u : ℝ => D.chart (0, u) := hS.chart.comp hch
  have hA : Continuous fun u => ς * D.amplitude β u := by
    refine continuous_const.mul ((hβ.continuous.mul ((hS.jacobian.comp hch).continuous.mul
      (hS.density.comp hχ').continuous)).mul (Complex.continuous_ofReal.comp ?_))
    exact ((hS.dir.comp hχ').continuous).inner continuous_const
  have hAc : HasCompactSupport fun u => ς * D.amplitude β u := by
    have hβc : HasCompactSupport β := (isCompact_closedBall (0 : ℝ) δ₀).of_isClosed_subset
      (isClosed_tsupport _) (hβs.trans Metric.ball_subset_closedBall)
    exact hβc.mul_right.mul_right.mul_left
  have hjt : lawMoment E.jt = fun T => ((T * ρ T : ℝ) : ℂ) := hlaws.moment
  have hγ : ContDiff ℝ ∞ (lawMoment E.jt) := by
    rw [hjt]
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_id.mul (contDiff_infty.mpr hlaws.window.smooth))
  have hγc : HasCompactSupport (lawMoment E.jt) := by
    rw [hjt]
    exact (hlaws.window.compact.mul_left (f := fun T => T)).comp_left (g := Complex.ofReal) rfl
  have h3 := hE.rapidDecay hreg (hS.length.comp hch).continuous hA hAc hγ hγc hmain
  have h5 : (fun z : MarkedPoint (r + 2) => ((linkWeight D.base (D.frame 0) c κ g f z : ℝ) : ℂ)) =
      fun z => E.weight z.1 * (E.jt (z.2 (Fin.last (r + 2)), ∑ j, z.2 j) * ∏ j, E.lw j (z.2 j)) :=
    funext fun z => linkWeight_eq c (fun s hg hκ => cutoffs_one h.total h1 h2 hδ hε hη hη'
      hlaws.support hlaws.window hlaws.joint_support s hg hκ) z
  rw [h5, ← hmodes]
  refine (congrArg RapidDecay (funext fun k => ?_)).mpr h3
  congr 1
  rw [sectionIntegral, hjt, ← mul_assoc, mul_comm _ (1 / (2 * (Real.pi : ℂ))), mul_assoc,
    ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [Function.comp_apply, ς]
  ring

/-- **The trace of an isolated closed ray.** If the data of a closed ray satisfy the conditions for
the length `L` and the prescribed function `target`, then the chain of the ray has this function
as its trace, up to rapid decay. -/
theorem Fits.linkRead (h : D.Fits L target) (regular : ModelsRegular) :
    LinkRead D.markCenter (D.frame 0) D.delay L (fun c κ g f => chainTrace D.modes
      (fun z => ((linkWeight D.base (D.frame 0) c κ g f z : ℝ) : ℂ))) target := by
  have hS := h.chart_data
  obtain ⟨δ₀, hδ₀, hlimit⟩ := h.limit
  obtain ⟨R, hR, hclear⟩ := h.clear
  obtain ⟨ρ₁, hρ₁, hρ₁c, ⟨t₁, ht₁, hone₁⟩, δ₁, hδ₁, hfront⟩ := h.front
  refine ⟨δ₀, hδ₀, 1, one_pos, fun R' hR' _ => ?_⟩
  obtain ⟨c, hc, hcx, δ₂, hδ₂, hpath⟩ := exists_axial_transport hS.compact.isCompact hR
    hclear h.dir_smooth h.shift_smooth h.unit (min R' (min δ₁ R)) (lt_min hR' (lt_min hδ₁ hR))
  rw [h.returns] at hpath
  obtain ⟨c₂, h2c, h2x⟩ := exists_axial_aperture D.base (lt_min hR' hδ₂)
  replace h2c : IsAperture c₂ D.base (min R' δ₂) := h2c
  obtain ⟨c₀, h0s, h0c, h0b, h0x, r₀, hr₀, h0one, hstep⟩ := exists_axial_moment hS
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
  have hax (j) (hj : j ≠ 0) (w) : IsAxial (c' j) (D.markCenter j) w := by
    revert hj
    refine Fin.cases (fun h => absurd rfl h) (fun j _ => Fin.lastCases ?_ (fun j => ?_) j) j
    · rw [Fin.succ_last, c2, m2]
      exact h2x w
    · rw [c1, m1]
      exact hcx j w
  have hfirst : IsAperture (c' (0 : Fin (r + 2)).succ) (D.center 0) (min R' (min δ₁ R)) := by
    have h3 := hc 0
    rw [← c1] at h3
    exact h3
  refine ⟨c', hap, fun j hj => by subst hj; exact h0x, hax, r₀, hr₀, fun r₁ hr₁ hr₁' f hf => ?_⟩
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
  have h6 := h.rapidDecay_chain regular (δ₀ := δ₀) (ρ₁ := ρ₁) ⟨hρ₁, hρ₁c⟩ hfront (c := c')
    (fun j => ⟨(hap j).1, (hap j).2.1⟩)
    (hfirst.2.2.1.trans (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))))
    (h0a.2.2.1.trans (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))))
    (δ₂ := δ₂) (by simpa only [c1] using hpath)
    (fun y hy => (h0a.norm_le hy).trans ((min_le_right _ _).trans (min_le_right _ _)))
    (fun y hy => by
      rw [c2] at hy
      exact (h2c.norm_le hy).trans (min_le_right _ _))
    (fun y hy => by
      refine hclear.2.1 y (Metric.ball_subset_ball ?_ (hfirst.2.2.1 (subset_tsupport _ hy)))
      exact (min_le_right _ _).trans (min_le_right _ _))
    hf hβ hβs (κ₁ := κ₁) ⟨k1, k2⟩ (η₁ := η₁)
    (k3.trans fun s hs => by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hs
      exact ⟨hs.1.le, hs.2.le⟩)
    (by rw [c2]; exact hbase)
    (t₁ := t₁) (t₂ := t₂) hone₁ (fun s hs => hone₂ s (by rwa [Real.dist_eq]))
    ((mul_le_mul_of_nonneg_left hδ hr1.le).trans hrt)
    (hδ.trans ((min_le_right _ _).trans (min_le_right _ _))) (hε.trans ht4) (hη.trans ht4)
    (hη.trans ((min_le_right _ _).trans (min_le_left _ _))) hlaws
  have h7 := h6.add (hlimit β hβ hβs hβ1 ρ (contDiff_infty.mpr hlaws.window.smooth)
    hlaws.window.near_one _ (fun T => rfl) χ hχ)
  refine (congrArg RapidDecay (funext fun k => ?_)).mpr h7
  exact (sub_add_sub_cancel _ _ _).symm

end SectionLink

end HearingTetrahedra.Wave.RowEvaluation
