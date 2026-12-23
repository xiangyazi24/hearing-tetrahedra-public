import HearingTetrahedra.Wave.ImageEvaluation.ItineraryAxis

/-!
# The trace of an isolated orbit that is unfolded by images

The weight of the normal form has marks near the places of the orbit. Finite propagation speed
replaces the gaps by the groups of the itinerary. Only the group elements of the itinerary unfold
marks near the places to a closed line, so the trace is a constant multiple of the pure
oscillation with the period of the orbit, up to rapid decay. If no choice of group elements unfolds
the orbit, the trace decays rapidly.
-/

noncomputable section

open Filter MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {q : ℕ} {v : Fin 4 → Point} {L : ℝ} {O : DirectedOrbit v L} {a : Fin q → ℝ}

/-- The durations are not negative, and all but the first are positive. -/
theorem gapDuration_pos (ha : ∀ l, 0 < a l) (hsum : ∑ l, a l < L) :
    gapDuration L a 0 = 0 ∧ ∀ j : Fin (q + 1), 0 < gapDuration L a j.succ := by
  refine ⟨rfl, fun j => Fin.cases ?_ (fun l => ?_) j⟩
  · change 0 < L - 0 - ∑ l, a l
    linarith
  · rw [show gapDuration L a l.succ.succ = a l from delayPoint_later a (0, L) l]
    exact ha l

private theorem gapDuration_nonneg (ha : ∀ l, 0 < a l) (hsum : ∑ l, a l < L) (j : Fin (q + 2)) :
    0 ≤ gapDuration L a j :=
  Fin.cases (gapDuration_pos ha hsum).1.ge (fun j => ((gapDuration_pos ha hsum).2 j).le) j

/-- The support of the weight of an orbit. -/
theorem orbitWeight_support {f : ℝ → ℝ} {c : Fin (q + 2) → Point → ℝ} {g : ℝ × ℝ → ℝ}
    {κ : Fin q → ℝ → ℝ} {z : MarkedPoint (q + 1)} (hz : z ∈ tsupport (orbitWeight O f c g κ)) :
    z.2 ∈ tsupport (productLaw g κ) ∧ ∀ j, z.1 j ∈ tsupport (c j) := by
  have h1 : IsClosed {z : MarkedPoint (q + 1) | z.2 ∈ tsupport (productLaw g κ) ∧
      ∀ j, z.1 j ∈ tsupport (c j)} := by
    have h2 : {z : MarkedPoint (q + 1) | ∀ j, z.1 j ∈ tsupport (c j)} =
        ⋂ j, {z | z.1 j ∈ tsupport (c j)} := by
      ext z
      simp
    have h3 : IsClosed {z : MarkedPoint (q + 1) | ∀ j, z.1 j ∈ tsupport (c j)} := by
      rw [h2]
      exact isClosed_iInter fun j =>
        (isClosed_tsupport _).preimage ((continuous_apply j).comp continuous_fst)
    exact ((isClosed_tsupport _).preimage continuous_snd).inter h3
  refine closure_minimal (fun z hz => ?_) h1 hz
  have h2 := mul_ne_zero_iff.mp hz
  exact ⟨subset_tsupport _ (mul_ne_zero_iff.mp h2.1).1, fun j =>
    subset_tsupport _ (Finset.prod_ne_zero_iff.mp h2.2 j (Finset.mem_univ j))⟩

namespace GapGroups

/-- The size of the balls around the places in which the marks are not
unfolded by a given set of choices. -/
private theorem exists_place_radius (I : GapGroups O a) (ha : ∀ l, 0 < a l)
    (hsum : ∑ l, a l < L) {S : Set (∀ j, (I.group j).Element)}
    (hS : ∀ γ ∈ S, ∃ j, dist (O.path (placeTime L a j)) (imageMotion (I.group j) (I.place j) (γ j)
      (O.path (placeTime L a (j + 1)))) ≠ gapDuration L a j) : ∃ R : ℝ, 0 < R ∧
      (∀ j, Metric.closedBall (O.path (placeTime L a j)) (gapDuration L a j + 2 * R) ⊆
        I.region j) ∧
      (∀ j, Metric.ball (O.path (placeTime L a j)) R ⊆ (tetrahedronInterior v : Set Point)) ∧
      (∀ j, Metric.ball (O.path (placeTime L a (j + 1))) R ⊆ I.region j) ∧
      ∀ γ ∈ S, ∃ j, 8 * R ≤ |dist (O.path (placeTime L a j))
        (imageMotion (I.group j) (I.place j) (γ j) (O.path (placeTime L a (j + 1)))) -
          gapDuration L a j| := by
  classical
  have h1 (j) : ∃ μ : ℝ, 0 < μ ∧
      Metric.closedBall (O.path (placeTime L a j)) (gapDuration L a j + μ) ⊆ I.region j := by
    obtain ⟨μ, hμ, h⟩ := (isCompact_closedBall (O.path (placeTime L a j))
      (gapDuration L a j)).exists_cthickening_subset_open (I.isOpen j) (I.reach j)
    refine ⟨μ, hμ, ?_⟩
    rwa [cthickening_closedBall hμ.le (gapDuration_nonneg ha hsum j), add_comm] at h
  have h2 (j) : ∃ μ : ℝ, 0 < μ ∧ Metric.ball (O.path (placeTime L a j)) μ ⊆
      (tetrahedronInterior v : Set Point) :=
    Metric.isOpen_iff.mp (tetrahedronInterior v).isOpen _ (I.inside j)
  have h3 (j) : ∃ μ : ℝ, 0 < μ ∧ Metric.ball (O.path (placeTime L a (j + 1))) μ ⊆ I.region j :=
    Metric.isOpen_iff.mp (I.isOpen j) _ (I.next j)
  have h4 (γ : ∀ j, (I.group j).Element) : ∃ μ : ℝ, 0 < μ ∧ (γ ∈ S → ∃ j, μ ≤
      |dist (O.path (placeTime L a j)) (imageMotion (I.group j) (I.place j) (γ j)
        (O.path (placeTime L a (j + 1)))) - gapDuration L a j|) := by
    by_cases hγ : γ ∈ S
    · obtain ⟨j, hj⟩ := hS γ hγ
      exact ⟨_, abs_pos.mpr (sub_ne_zero.mpr hj), fun _ => ⟨j, le_rfl⟩⟩
    · exact ⟨1, one_pos, fun h => absurd h hγ⟩
  choose μ₁ hμ₁ h1 using h1
  choose μ₂ hμ₂ h2 using h2
  choose μ₃ hμ₃ h3 using h3
  choose μ₄ hμ₄ h4 using h4
  obtain ⟨R₁, hR₁, hle₁⟩ := exists_pos_le_all hμ₁
  obtain ⟨R₂, hR₂, hle₂⟩ := exists_pos_le_all hμ₂
  obtain ⟨R₃, hR₃, hle₃⟩ := exists_pos_le_all hμ₃
  obtain ⟨R₄, hR₄, hle₄⟩ := exists_pos_le_all hμ₄
  obtain ⟨R, hR, l1, l2, l3, l4⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ R₁ / 2 ∧ R ≤ R₂ ∧ R ≤ R₃ ∧ R ≤ R₄ / 8 :=
    ⟨min (R₁ / 2) (min R₂ (min R₃ (R₄ / 8))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨R, hR, fun j => ?_, fun j => ?_, fun j => ?_, fun γ hγ => ?_⟩
  · exact (Metric.closedBall_subset_closedBall (by linarith [hle₁ j])).trans (h1 j)
  · exact (Metric.ball_subset_ball (l2.trans (hle₂ j))).trans (h2 j)
  · exact (Metric.ball_subset_ball (l3.trans (hle₃ j))).trans (h3 j)
  · obtain ⟨j, hj⟩ := h4 γ hγ
    exact ⟨j, le_trans (by linarith [hle₄ γ]) hj⟩

/-- **Localization at an orbit.** For cutoffs and laws with small supports, the trace of the weight
of an orbit is the trace of the chain of the reflection groups, up to rapid decay, and the choices
of group elements in `S`, which change the length of a gap of the orbit, do not unfold any tuple in
the support of the weight. -/
theorem localized (I : GapGroups O a) (hL : 0 < L) (ha : ∀ l, 0 < a l) (hsum : ∑ l, a l < L)
    (B : DirichletEigenbasis (tetrahedronInterior v)) {S : Set (∀ j, (I.group j).Element)}
    (hS : ∀ γ ∈ S, ∃ j, dist (O.path (placeTime L a j)) (imageMotion (I.group j) (I.place j) (γ j)
      (O.path (placeTime L a (j + 1)))) ≠ gapDuration L a j) :
    ∃ R Λ₀ : ℝ, 0 < R ∧ 0 < Λ₀ ∧ ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      ∀ c : Fin (q + 2) → Point → ℝ, (∀ j, ContDiff ℝ ∞ (c j)) →
      (∀ j, tsupport (c j) ⊆ Metric.ball (O.path (placeTime L a j)) R) →
      ∀ Λ, 0 < Λ → Λ ≤ Λ₀ → ∀ κ : Fin q → ℝ → ℝ, (∀ l, ContDiff ℝ ∞ (κ l)) →
      (∀ l, tsupport (κ l) ⊆ Metric.closedBall (a l) (Λ / (q + 3))) →
      ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g →
      tsupport g ⊆ Ioo 0 (Λ / (q + 3)) ×ˢ Ioo (L - Λ / (q + 3)) (L + Λ / (q + 3)) →
      (∀ s ∈ tsupport (productLaw g κ), 0 < ∑ j, s j ∧ ∀ j, |s j - gapDuration L a j| ≤ Λ) ∧
      HasCompactSupport (productLaw g κ) ∧
      JointTest (fun z => ((orbitWeight O f c g κ z : ℝ) : ℂ)) ∧
      (∀ z ∈ tsupport (fun z => ((orbitWeight O f c g κ z : ℝ) : ℂ)),
        z.2 ∈ tsupport (productLaw g κ)) ∧
      (∀ z, ((orbitWeight O f c g κ z : ℝ) : ℂ) ≠ 0 → chamberCut I.group I.place z.1 = 1) ∧
      (∀ γ ∈ S, ∀ z ∈ tsupport (fun z => ((orbitWeight O f c g κ z : ℝ) : ℂ)), ∀ ν,
        ¬ UnfoldsAlong (chainMotion I.group I.place γ) ν z) ∧
      RapidDecay fun k => dirichletTrace B (orbitWeight O f c g κ) k -
        chainTrace (fun j => placedGap (I.group j) (I.place j))
          (fun z => ((orbitWeight O f c g κ z : ℝ) : ℂ)) k := by
  obtain ⟨R, hR, hRreg, hRin, hRnext, hRother⟩ := I.exists_place_radius ha hsum hS
  obtain ⟨d0, hdpos⟩ := gapDuration_pos ha hsum
  obtain ⟨d₁, hd₁, hdle⟩ := exists_pos_le_all hdpos
  have hq3 : (0 : ℝ) < q + 3 := by positivity
  refine ⟨R, min R (min (d₁ / 2) (L / 2)), hR, by positivity,
    fun f hf c hc hcs Λ hΛ hΛ₀ κ hκ hκs g hg hgs => ?_⟩
  have l1 : Λ ≤ R := hΛ₀.trans (min_le_left _ _)
  have l3 : Λ ≤ d₁ / 2 := hΛ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l4 : Λ ≤ L / 2 := hΛ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hΔ : 0 ≤ Λ / (q + 3) := by positivity
  have hΔΛ : (q + 3) * (Λ / (q + 3)) = Λ := mul_div_cancel₀ _ hq3.ne'
  have hΔle : Λ / (q + 3) ≤ Λ := div_le_self hΛ.le (by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
  have hlaw (s) (hs : s ∈ tsupport (productLaw g κ)) :
      0 < s 0 ∧ 0 < ∑ j, s j ∧ ∀ j, |s j - gapDuration L a j| ≤ Λ := by
    obtain ⟨h1, h2, h3⟩ := productLaw_delays hΔ hgs hκs hs
    refine ⟨h1, by linarith, fun j => ?_⟩
    rw [← hΔΛ]
    exact h3 j
  let w := orbitWeight O f c g κ
  have hsupp (z) (hz : z ∈ tsupport w) := orbitWeight_support hz
  have hball (z) (hz : z ∈ tsupport w) (j) :
      z.1 j ∈ Metric.ball (O.path (placeTime L a j)) R := hcs j ((hsupp z hz).2 j)
  have hP : ContDiff ℝ ∞ (productLaw g κ) := contDiff_productLaw hg hκ
  have hPc : HasCompactSupport (productLaw g κ) := by
    refine HasCompactSupport.intro (isCompact_univ_pi fun j : Fin (q + 2) =>
      isCompact_closedBall (gapDuration L a j) Λ) fun s hs => ?_
    refine image_eq_zero_of_notMem_tsupport fun h => hs fun j _ => ?_
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact (hlaw s h).2.2 j
  have hwsm : ContDiff ℝ ∞ w := by
    have hco (j : Fin (q + 2)) : ContDiff ℝ ∞ fun z : MarkedPoint (q + 1) => z.1 j :=
      (contDiff_apply ℝ Point j).comp contDiff_fst
    exact ((hP.comp contDiff_snd).mul ((hf.comp (O.contDiff_coord.comp (hco 1))).sub
      (hf.comp (O.contDiff_coord.comp (hco 0))))).mul
        (contDiff_prod fun j _ => (hc j).comp (hco j))
  have hwc : HasCompactSupport w := by
    refine HasCompactSupport.intro ((isCompact_univ_pi fun j : Fin (q + 2) =>
      isCompact_closedBall (O.path (placeTime L a j)) R).prod hPc.isCompact) fun z hz => ?_
    refine image_eq_zero_of_notMem_tsupport fun h => hz ⟨fun j _ => ?_, (hsupp z h).1⟩
    exact Metric.ball_subset_closedBall (hball z h j)
  have hpositive (z) (hz : z ∈ tsupport w) (j) : 0 < z.2 j := by
    have h1 := hlaw _ (hsupp z hz).1
    refine Fin.cases h1.1 (fun i => ?_) j
    have h2 := (abs_le.mp (h1.2.2 i.succ)).1
    linarith [hdle i]
  have hsub : tsupport (fun z => ((w z : ℝ) : ℂ)) ⊆ tsupport w :=
    tsupport_comp_subset Complex.ofReal_zero w
  have hw : JointTest fun z => ((w z : ℝ) : ℂ) :=
    ⟨Complex.ofRealCLM.contDiff.comp hwsm, hwc.comp_left (g := Complex.ofReal) Complex.ofReal_zero⟩
  have hmodel : RapidDecay fun k => dirichletTrace B w k -
      chainTrace (fun j => placedGap (I.group j) (I.place j)) (fun z => ((w z : ℝ) : ℂ)) k := by
    have h0 := rapidDecay_chain_sub_chain (m := q + 1) (by omega) (F := fun _ => eigenGap B)
      (G := fun j => placedGap (I.group j) (I.place j)) (fun _ => regular_eigenGap B)
      (fun j => regular_placedGap (I.isChamber j) (I.place j)) hw
      (C := fun j => Metric.closedBall (O.path (placeTime L a j)) R)
      (fun j => isCompact_closedBall _ _) (r := fun j => gapDuration L a j + Λ)
      (fun z hz j => by
        have h1 := hsub (subset_tsupport _ hz)
        refine ⟨Metric.ball_subset_closedBall (hball z h1 j), (hpositive z h1 j).le, ?_⟩
        linarith [(abs_le.mp ((hlaw _ (hsupp z h1).1).2.2 j)).2])
      (fun j => by
        have h1 := gapDuration_nonneg ha hsum j
        refine sameWaves_placedGap B (I.isChamber j) (I.place j) (I.isOpen j) (I.agree j)
          (isCompact_closedBall _ _) (by linarith) ?_
        rw [cthickening_closedBall (by linarith) hR.le]
        exact (Metric.closedBall_subset_closedBall (by linarith)).trans (hRreg j))
    simp only [chainTrace_eigenGap B hw] at h0
    exact h0
  have hcut : ∀ z, ((w z : ℝ) : ℂ) ≠ 0 →
      chamberCut I.group I.place z.1 = 1 := by
    intro z hz
    have h1 := hball z (hsub (subset_tsupport _ hz))
    have h2 (j x) (hx : x ∈ (tetrahedronInterior v : Set Point)) (hx' : x ∈ I.region j) :
        I.place j x ∈ (I.group j).chamber := by
      have h3 : x ∈ (tetrahedronInterior v : Set Point) ∩ I.region j := ⟨hx, hx'⟩
      rw [I.agree j] at h3
      exact h3.1
    rw [chamberCut]
    refine Finset.prod_eq_one fun j _ => ?_
    have h4 : Metric.ball (O.path (placeTime L a j)) R ⊆ I.region j :=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
        (by linarith [gapDuration_nonneg ha hsum j]))).trans (hRreg j)
    rw [indicator_of_mem (h2 j _ (hRin _ (h1 (j + 1))) (hRnext j (h1 (j + 1)))),
      indicator_of_mem (h2 j _ (hRin _ (h1 j)) (h4 (h1 j)))]
    simp
  refine ⟨fun s hs => (hlaw s hs).2, hPc, hw, fun z hz => (hsupp z (hsub hz)).1, hcut, ?_, hmodel⟩
  intro γ hγ z hz ν hu
  obtain ⟨j, hj⟩ := hRother γ hγ
  have hz' := hsub hz
  let G := imageMotion (I.group j) (I.place j) (γ j)
  have h1 : dist (z.1 j) (G (z.1 (j + 1))) = |z.2 j| := by
    have h2 : G (z.1 (j + 1)) - z.1 j = z.2 j • ν j := (hu j).2.1
    rw [dist_comm, dist_eq_norm, h2, norm_smul, (hu j).1, mul_one, Real.norm_eq_abs]
  have h2 := (hlaw _ (hsupp z hz').1).2.2 j
  rw [abs_of_pos (hpositive z hz' j)] at h1
  have h3 : dist (z.1 j) (O.path (placeTime L a j)) < R := hball z hz' j
  have h4 : dist (G (z.1 (j + 1))) (G (O.path (placeTime L a (j + 1)))) < R := by
    rw [G.dist_map]
    exact hball z hz' (j + 1)
  have h5 := abs_le.mp h2
  have h6 := dist_triangle4 (O.path (placeTime L a j)) (z.1 j) (G (z.1 (j + 1)))
    (G (O.path (placeTime L a (j + 1))))
  have h7 := dist_triangle4 (z.1 j) (O.path (placeTime L a j))
    (G (O.path (placeTime L a (j + 1)))) (G (z.1 (j + 1)))
  rw [dist_comm (O.path (placeTime L a j)) (z.1 j)] at h6
  rw [dist_comm (G (O.path (placeTime L a (j + 1)))) (G (z.1 (j + 1)))] at h7
  have h8 : |dist (O.path (placeTime L a j)) (G (O.path (placeTime L a (j + 1)))) -
      gapDuration L a j| ≤ 3 * R := by
    rw [abs_le]
    constructor <;> linarith [h5.1, h5.2]
  linarith [hj.trans h8]

/-- **An orbit that no choice of group elements unfolds has a rapidly decaying trace.** -/
theorem rapidDecay_trace (I : GapGroups O a) (hI : I.NotUnfolded) (hL : 0 < L)
    (ha : ∀ l, 0 < a l) (hsum : ∑ l, a l < L) (B : DirichletEigenbasis (tetrahedronInterior v)) :
    ∃ R : ℝ, 0 < R ∧ ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      ∀ c : Fin (q + 2) → Point → ℝ, (∀ j, ContDiff ℝ ∞ (c j)) →
      (∀ j, tsupport (c j) ⊆ Metric.ball (O.path (placeTime L a j)) R) →
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ κ : Fin q → ℝ → ℝ, (∀ l, ContDiff ℝ ∞ (κ l)) →
      (∀ l, tsupport (κ l) ⊆ Metric.closedBall (a l) Δ) → ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g →
      tsupport g ⊆ Ioo 0 Δ ×ˢ Ioo (L - Δ) (L + Δ) →
      RapidDecay (dirichletTrace B (orbitWeight O f c g κ)) := by
  obtain ⟨R, Λ, hR, hΛ, h⟩ := I.localized hL ha hsum B (S := univ) fun γ _ => hI γ
  refine ⟨R, hR, fun f hf c hc hcs => ⟨Λ / (q + 3), by positivity, fun κ hκ hκs g hg hgs => ?_⟩⟩
  obtain ⟨-, -, hw, -, hcut, hother, hmodel⟩ :=
    h f hf c hc hcs Λ hΛ le_rfl κ hκ hκs g hg hgs
  refine (congrArg RapidDecay (funext fun k => ?_)).mp
    (hmodel.add (rapidDecay_groupChain I.group I.place hw hcut fun γ => hother γ (mem_univ γ)))
  ring

end GapGroups

namespace ImageItinerary

/-- Near a tuple on the axis the weight of the orbit is a step in the coordinate along the axis
times the law of the delays. -/
private theorem weight_near_axis (I : ImageItinerary O a) (hI : I.Isolated) {r₁ Λ : ℝ}
    (hr₁ : 0 < r₁) (hrad : 2 * r₁ < I.radius) (hΛ : (q + 2) * Λ ≤ r₁ / 2) {f : ℝ → ℝ}
    (hf : StepFunction r₁ f) {c : Fin (q + 2) → Point → ℝ}
    (hc1 : ∀ j u, |u| ≤ 2 * r₁ → c j =ᶠ[𝓝 (O.path (placeTime L a j + u))] 1) {g : ℝ × ℝ → ℝ}
    {κ : Fin q → ℝ → ℝ}
    (hlaw : ∀ s ∈ tsupport (productLaw g κ), ∀ j, |s j - gapDuration L a j| ≤ Λ)
    {z : MarkedPoint (q + 1)} (hz : UnfoldsAlong I.motion I.dir z) :
    orbitWeight O f c g κ =ᶠ[𝓝 z] fun z =>
      lineStep I.dir f 0 1 (O.path 0) (O.path 0) z.1 * productLaw g κ z.2 := by
  have hstep (x : Fin (q + 2) → Point) : lineStep I.dir f 0 1 (O.path 0) (O.path 0) x =
      f (O.coord (x 1)) - f (O.coord (x 0)) := by
    rw [lineStep, lineCoord, lineCoord, I.dir_zero, I.dir_one]
    rfl
  by_cases hs : z.2 ∈ tsupport (productLaw g κ)
  swap
  · have h1 := continuous_snd.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hs)
    filter_upwards [h1] with y hy
    have hy' : productLaw g κ y.2 = 0 := hy
    rw [orbitWeight, hy']
    ring
  obtain ⟨τ, hτ, hτ1⟩ := mem_line_of_unfoldsAlong hI hz I.unfoldsAlong
  have hle (j) : |τ j - τ 0| ≤ r₁ / 2 := by
    refine (shift_sub_le hτ1 (hlaw _ hs) j).trans (le_trans (le_of_eq ?_) hΛ)
    push_cast
    ring
  by_cases h0 : |τ 0| ≤ 3 / 2 * r₁
  · have h1 (j) : |τ j| ≤ 2 * r₁ := by
      have h2 := abs_add_le (τ j - τ 0) (τ 0)
      rw [sub_add_cancel] at h2
      linarith [hle j]
    have h2 (j) : ∀ᶠ y : MarkedPoint (q + 1) in 𝓝 z, c j (y.1 j) = 1 := by
      have h3 := hc1 j (τ j) (h1 j)
      rw [I.straight j _ ((h1 j).trans_lt hrad), ← hτ j] at h3
      exact ((continuous_apply j).comp continuous_fst).continuousAt.eventually h3
    filter_upwards [eventually_all.mpr h2] with y hy
    rw [orbitWeight, hstep, Finset.prod_eq_one fun j _ => hy j]
    ring
  · have hcoord (j : Fin (q + 2)) (hj : I.dir j = O.dir) (hp : placeTime L a j = 0) :
        O.coord (z.1 j) = τ j := by
      have h1 : z.1 j = O.path 0 + τ j • O.dir := by
        rw [hτ j, hj]
        change O.path (placeTime L a j) + _ = _
        rw [hp]
      rw [h1, DirectedOrbit.coord, add_sub_cancel_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, O.norm_dir]
      ring
    have e0 := hcoord 0 I.dir_zero rfl
    have e1 := hcoord 1 I.dir_one rfl
    have hcont (j : Fin (q + 2)) :
        ContinuousAt (fun y : MarkedPoint (q + 1) => O.coord (y.1 j)) z :=
      (O.contDiff_coord.continuous.comp
        ((continuous_apply j).comp continuous_fst)).continuousAt
    have h2 := abs_le.mp (hle 1)
    have h3 : ∀ᶠ y : MarkedPoint (q + 1) in 𝓝 z, f (O.coord (y.1 1)) = f (O.coord (y.1 0)) := by
      rcases lt_or_ge (τ 0) 0 with hneg | hneg
      · have h4 : τ 0 < -(3 / 2 * r₁) := by
          rw [not_le, abs_of_neg hneg] at h0
          linarith
        have g0 : O.coord (z.1 0) < -r₁ := by linarith
        have g1 : O.coord (z.1 1) < -r₁ := by linarith
        filter_upwards [(hcont 0).tendsto.eventually_lt_const g0,
          (hcont 1).tendsto.eventually_lt_const g1] with y h5 h6
        rw [hf.zero _ h5.le, hf.zero _ h6.le]
      · have h4 : 3 / 2 * r₁ < τ 0 := by
          rwa [not_le, abs_of_nonneg hneg] at h0
        have g0 : r₁ < O.coord (z.1 0) := by linarith
        have g1 : r₁ < O.coord (z.1 1) := by linarith
        filter_upwards [(hcont 0).tendsto.eventually_const_lt g0,
          (hcont 1).tendsto.eventually_const_lt g1] with y h5 h6
        rw [hf.one _ h5.le, hf.one _ h6.le]
    filter_upwards [h3] with y hy
    rw [orbitWeight, hstep, hy]
    ring

/-- **The trace of an isolated orbit.** The trace of the weight of the normal form is a constant
multiple of the pure oscillation with the period of the orbit, up to rapid decay. -/
theorem exists_trace (I : ImageItinerary O a) (hI : I.Isolated) (hL : 0 < L)
    (ha : ∀ l, 0 < a l) (hsum : ∑ l, a l < L) (B : DirichletEigenbasis (tetrahedronInterior v)) :
    ∃ R : ℝ, 0 < R ∧ ∀ r₁, 0 < r₁ → r₁ < R → ∀ f, StepFunction r₁ f →
      ∀ c : Fin (q + 2) → Point → ℝ, (∀ j, ContDiff ℝ ∞ (c j)) →
      (∀ j, tsupport (c j) ⊆ Metric.ball (O.path (placeTime L a j)) R) →
      (∀ j u, |u| ≤ 2 * r₁ → c j =ᶠ[𝓝 (O.path (placeTime L a j + u))] 1) →
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ κ : Fin q → ℝ → ℝ, (∀ l, ContDiff ℝ ∞ (κ l)) →
      (∀ l, tsupport (κ l) ⊆ Metric.closedBall (a l) Δ) → ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g →
      tsupport g ⊆ Ioo 0 Δ ×ˢ Ioo (L - Δ) (L + Δ) →
      ∃ C : ℂ, RapidDecay fun k => dirichletTrace B (orbitWeight O f c g κ) k - C * wave k L := by
  have hS (γ) (hγ : γ ∈ {γ | γ ≠ I.element}) : ∃ j, dist (O.path (placeTime L a j))
      (imageMotion (I.group j) (I.place j) (γ j) (O.path (placeTime L a (j + 1)))) ≠
        gapDuration L a j := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hγ
    exact ⟨j, fun h => hj (I.unique j _ h)⟩
  obtain ⟨R, Λ₀, hR, hΛ₀, hloc⟩ := I.toGapGroups.localized hL ha hsum B hS
  have hrad := I.radius_pos
  refine ⟨min R (I.radius / 2), by positivity, fun r₁ hr₁ hr₁R f hf c hc hcs hc1 => ?_⟩
  have hq2 : (0 : ℝ) < q + 2 := by positivity
  have hq3 : (0 : ℝ) < q + 3 := by positivity
  have hr₂ := hr₁R.trans_le (min_le_right _ _)
  let Λ := min Λ₀ (r₁ / 2 / (q + 2))
  have hΛ : 0 < Λ := by positivity
  have l2 : Λ ≤ r₁ / 2 / (q + 2) := min_le_right _ _
  refine ⟨Λ / (q + 3), by positivity, fun κ hκ hκs g hg hgs => ?_⟩
  obtain ⟨hlaw, hPc, hw, hdelay, hcut, hother, hmodel⟩ := hloc f hf.smooth c hc
    (fun j => (hcs j).trans (Metric.ball_subset_ball (min_le_left _ _))) Λ hΛ (min_le_left _ _)
    κ hκ hκs g hg hgs
  have hP : ContDiff ℝ ∞ (productLaw g κ) := contDiff_productLaw hg hκ
  have hhc : HasCompactSupport fun s => ((productLaw g κ s : ℝ) : ℂ) :=
    hPc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hlen : lineLength (chainMotion I.group I.place I.element) I.dir = L :=
    I.lineLength_eq
  obtain ⟨C, hC⟩ := exists_image_chain I.group I.place hw hcut
    (fun z hz => (hlaw _ (hdelay z hz)).1) I.element hother I.norm_dir I.turn hI
    (hL.trans_eq hlen.symm) (h := fun s => ((productLaw g κ s : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp hP) hhc hf.smooth hf.zero hf.one 0 1 (O.path 0) (O.path 0)
    fun z hz => by
      have h1 := I.weight_near_axis hI hr₁ (by linarith) ((le_div_iff₀' hq2).mp l2) hf hc1
        (fun s hs => (hlaw s hs).2) hz
      filter_upwards [h1] with y hy
      rw [hy]
      push_cast
      rfl
  rw [hlen] at hC
  refine ⟨C, (congrArg RapidDecay (funext fun k => ?_)).mp (hmodel.add hC)⟩
  ring

end ImageItinerary

end HearingTetrahedra.Wave.ImageEvaluation
