import HearingTetrahedra.Wave.RowEvaluation.BandPieceRays
import HearingTetrahedra.Wave.RowEvaluation.BandRemainderPieces
import HearingTetrahedra.Wave.RowEvaluation.BandSectionCoord
import HearingTetrahedra.Wave.RowEvaluation.OpticalRowStatements

/-!
# The data of the end sections of a band

A tight flat section at a straight piece of an end member has the place of an end section: in one
window of times the members near the end are translates of the end member. If the rays close to the
end members belong to the carrier, then the base weight of the section vanishes near the first two
marks of every other passing ray. The members away from the ends have short pieces of one size in
balls with charts.
-/

noncomputable section

open Filter Function Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {κ : Type*} {L width : ℝ} {z : κ → ℝ → Path}

/-- **The place of an end section.** Let the end member be in the interior at the time `T`, and
let the members near the end be its translates along `n` right after this time. Then a tight
section with transverse vector `n` that starts at this point has the place of an end section, for
all small windows. -/
theorem DirectedBand.exists_endPlace (hv : AffineIndependent ℝ v) (hz : DirectedBand v L width z)
    (i : κ) (top : Bool) (T : ℝ) (n : Point)
    (hin : z i (bandEnd width top) T ∈ tetrahedronInterior v)
    (hn : ∃ τ δ : ℝ, 0 < τ ∧ 0 < δ ∧ ∀ s ∈ Icc 0 width, |s - bandEnd width top| ≤ δ →
      ∀ t ∈ Icc T (T + τ), z i s t = z i (bandEnd width top) t + |s - bandEnd width top| • n) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Ioc 0 τ₀, ∀ (r₀ r₁ r₂ size c η₀ : ℝ) (X : RaySection v L)
      (P : SectionProfile) (inner outer : ℝ), r₁ ≤ r₀ → r₀ ≤ r₂ → size ≤ c →
        EndSectionAt (timeShift (z i (bandEnd width top)) T) n r₂ r₁ size X P inner outer η₀ →
          EndPlace v L width z i top T τ r₀ c η₀ X P inner outer := by
  set e := bandEnd width top with he
  have heb : e ∈ Icc 0 width := bandEnd_mem hz.width_pos.le top
  obtain ⟨n', d, τ₁, δ₁, -, hd, -, hτ₁, hδ₁, hst⟩ := hz.straight i e heb T hin
  obtain ⟨τ₂, δ₂, hτ₂, hδ₂, hn⟩ := hn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (tetrahedronInterior v).isOpen _ hin
  have hN : 0 < 1 + ‖n‖ := by positivity
  refine ⟨min (min τ₁ (min δ₁ δ₂)) (r / 2 / (1 + ‖n‖)),
    lt_min (lt_min hτ₁ (lt_min hδ₁ hδ₂)) (by positivity), ?_⟩
  intro τ hτ r₀ r₁ r₂ size c η₀ X P inner outer h1 h2 hsize h
  have hτa : τ ≤ τ₁ := hτ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτb : τ ≤ δ₁ := hτ.2.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hτc : τ ≤ δ₂ := hτ.2.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hτr : τ * (1 + ‖n‖) ≤ r / 2 := (le_div_iff₀ hN).mp (hτ.2.trans (min_le_right _ _))
  obtain ⟨ℓ, hℓ, hℓs, h0, hone, hline⟩ := h.step
  have horigin : P.origin = z i e T := by
    rw [h.origin, timeShift_apply, zero_add]
  -- the first vector of the frame is the velocity
  have hframe : P.frame 0 = d := by
    have hs0 : 0 < min ℓ τ₁ := lt_min hℓ hτ₁
    have e1 := hline (min ℓ τ₁) ⟨by linarith, (min_le_left _ _).trans (by linarith)⟩
    have e2 := hst e heb (by rw [sub_self, abs_zero]; exact hδ₁.le) (min ℓ τ₁ + T)
      ⟨by linarith, by linarith [min_le_right ℓ τ₁]⟩
    rw [timeShift_apply, e2, horigin, sub_self, zero_smul, add_zero, add_sub_cancel_right,
      add_right_inj] at e1
    exact (smul_right_injective Point hs0.ne' e1).symm
  refine
    { flat := h.flat
      profile := h.profile
      small := h.small.trans_le hsize
      step := ⟨ℓ, (hℓs.trans_le hsize).le, h0, hone⟩
      tight :=
        { near := fun y' hy' s hs hmem t ht => (h.tight.near y' hy' s hs hmem t ht).trans h1
          full := fun y' hy' hclose => h.tight.full y' hy' fun t ht => (hclose t ht).trans h2 }
      window := fun s hs hse t ht => ?_ }
  have e1 := hst s hs (hse.trans hτb) (T + t)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e2 := hst s hs (hse.trans hτb) T ⟨by linarith, by linarith⟩
  have e3 := hn s hs (hse.trans hτc) T ⟨le_rfl, by linarith⟩
  rw [e2, sub_self, zero_smul, add_zero, add_right_inj] at e3
  have e4 : z i s (T + t) = P.origin + t • P.frame 0 + |s - e| • P.frame 1 := by
    rw [e1, e3, add_sub_cancel_left, horigin, hframe, h.across]
  refine ⟨e4, (ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv _).mp (hball ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm, e4, horigin, hframe, h.across, add_assoc, add_sub_cancel_left]
  have h3 : ‖t • d + |s - e| • n‖ ≤ τ * (1 + ‖n‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hd, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, mul_one, mul_add,
      mul_one]
    exact add_le_add (abs_le.mpr ht) (mul_le_mul_of_nonneg_right hse (norm_nonneg n))
  linarith

/-- **Passing rays off the carrier.** If the closed rays close to the end member belong to the
carrier, then the base weight of the end section vanishes near the first two marks of a passing
ray off the carrier. -/
theorem EndPlace.base_eventually_zero {i : κ} {top : Bool} {T τ r₀ c η₀ inner outer : ℝ}
    {X : RaySection v L} {P : SectionProfile} {K : Set Path}
    (h : EndPlace v L width z i top T τ r₀ c η₀ X P inner outer)
    (hiso : ∀ y ∈ rays v L,
      (∀ t ∈ Icc 0 L, dist (y t) (z i (bandEnd width top) (T + t)) ≤ r₀) → y ∈ K) :
    ∀ y ∈ X.passing, y ∉ K → ∀ s ∈ Icc 0 η₀, X.base =ᶠ[𝓝 (y 0, y s)] 0 := by
  intro y hy hyK s hs
  have h1 : (y 0, y s) ∉ tsupport P.weight := fun hmem =>
    hyK (hiso y (X.passing_subset hy) fun t ht => by
      have h2 := h.tight.near y hy s hs hmem t ht
      rwa [timeShift_apply, add_comm t] at h2)
  exact (h.flat.germ y hy s hs).trans (notMem_tsupport_iff_eventuallyEq.mp h1)

/-- **One radius of isolation for all members.** If the carrier contains all shifts of the members
and the other closed rays form a compact set, then closed rays that stay close to a member for one
period belong to the carrier. -/
theorem DirectedBand.exists_member_isolation [Finite κ] {K : Set Path} (hL : 0 < L)
    (hz : DirectedBand v L width z)
    (hmem : ∀ i, ∀ s ∈ Icc 0 width, ∀ φ : ℝ, timeShift (z i s) φ ∈ K)
    (hcomp : IsCompact (rays v L \ K)) :
    ∃ R : ℝ, 0 < R ∧ ∀ i, ∀ s ∈ Icc 0 width, ∀ (T r₀ : ℝ), r₀ ≤ R → ∀ y ∈ rays v L,
      (∀ t ∈ Icc 0 L, dist (y t) (z i s (T + t)) ≤ r₀) → y ∈ K := by
  let res : Path → C(Icc (0 : ℝ) L, Point) := fun y => y.restrict (Icc 0 L)
  have hres : Continuous res := ContinuousMap.continuous_restrict _
  let member (i : κ) (p : Icc 0 width × Icc (0 : ℝ) L) : C(Icc (0 : ℝ) L, Point) :=
    res (timeShift (z i p.1) p.2)
  have hmember (i : κ) : Continuous (member i) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h1 : Continuous fun p : Icc 0 width × Icc (0 : ℝ) L => z i p.1 :=
      (hz.continuousOn i).domRestrict.comp continuous_fst
    change Continuous fun q : (Icc 0 width × Icc (0 : ℝ) L) × Icc (0 : ℝ) L =>
      z i q.1.1 ((q.2 : ℝ) + q.1.2)
    exact continuous_eval.comp ((h1.comp continuous_fst).prodMk (by fun_prop))
  have hB : IsCompact (⋃ i, range (member i)) :=
    isCompact_iUnion fun i => isCompact_range (hmember i)
  have hdis : Disjoint (res '' (rays v L \ K)) (⋃ i, range (member i)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ h
    obtain ⟨i, ⟨⟨s, hs⟩, ⟨φ, hφ⟩⟩, h⟩ := mem_iUnion.mp h
    have heq : y = timeShift (z i s) φ := by
      have hper : Periodic (fun t => dist (y t) (timeShift (z i s) φ t)) L := fun t => by
        dsimp only
        rw [PeriodicRay.periodic hy.1 t, timeShift_apply, timeShift_apply, add_right_comm,
          PeriodicRay.periodic (hz.rays_mem i s hs)]
      ext1 t
      obtain ⟨u, hu, e⟩ := hper.exists_mem_Ico₀ hL t
      have h1 := DFunLike.congr_fun h ⟨u, Ico_subset_Icc_self hu⟩
      rw [← dist_eq_zero, e, dist_eq_zero]
      exact h1.symm
    exact hy.2 (heq ▸ hmem i s hs φ)
  obtain ⟨R, hR, hfar⟩ :=
    Metric.exists_pos_forall_lt_edist (hcomp.image hres) hB.isClosed hdis
  refine ⟨R, hR, fun i s hs T r₀ hr₀ y hy hclose => ?_⟩
  by_contra hyK
  set a := toIcoMod hL 0 T with ha
  have mema := toIcoMod_mem_Ico hL 0 T
  rw [zero_add, ← ha] at mema
  have hshift (t : ℝ) : z i s (T + t) = z i s (t + a) := by
    have h1 : T + t = t + a + toIcoDiv hL 0 T * L := by
      have h2 : a + toIcoDiv hL 0 T * L = T := by
        rw [← zsmul_eq_mul]
        exact toIcoMod_add_toIcoDiv_zsmul hL 0 T
      linear_combination -h2
    rw [h1]
    exact (PeriodicRay.periodic (hz.rays_mem i s hs)).int_mul _ _
  have h1 := hfar (res y) ⟨y, ⟨hy, hyK⟩, rfl⟩ (member i (⟨s, hs⟩, ⟨a, Ico_subset_Icc_self mema⟩))
    (mem_iUnion.mpr ⟨i, mem_range_self _⟩)
  have h2 : dist (res y) (member i (⟨s, hs⟩, ⟨a, Ico_subset_Icc_self mema⟩)) ≤ R := by
    refine (ContinuousMap.dist_le R.coe_nonneg).mpr fun t => ?_
    have h3 := hclose t t.2
    rw [hshift] at h3
    exact h3.trans hr₀
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h1
  exact absurd h2 (not_le.mpr (ENNReal.ofReal_lt_ofReal_iff'.mp h1).1)

/-- **One radius of isolation for the end members.** Closed rays that stay close to an end member,
started at the time of its section, belong to the carrier. -/
theorem DirectedBand.exists_isolation_radius [Finite κ] (hL : 0 < L)
    (hz : DirectedBand v L width z) (T : κ × Bool → ℝ) {K : Set Path}
    (hmem : ∀ i, ∀ s ∈ Icc 0 width, ∀ φ : ℝ, timeShift (z i s) φ ∈ K)
    (hcomp : IsCompact (rays v L \ K)) :
    ∃ R : ℝ, 0 < R ∧ ∀ r₀ ∈ Ioc 0 R, ∀ α : κ × Bool, ∀ y ∈ rays v L,
      (∀ t ∈ Icc 0 L, dist (y t) (z α.1 (bandEnd width α.2) (T α + t)) ≤ r₀) → y ∈ K := by
  obtain ⟨R, hR, h⟩ := hz.exists_member_isolation hL hmem hcomp
  exact ⟨R, hR, fun r₀ hr₀ α y hy hclose =>
    h α.1 _ (bandEnd_mem hz.width_pos.le α.2) (T α) r₀ hr₀.2 y hy hclose⟩

/-- **One radius for the gaps.** Pieces of one length of the members away from the ends lie in
balls with charts. -/
theorem DirectedBand.exists_chart_radius [Finite κ] (hv : AffineIndependent ℝ v) (hL : 0 < L)
    (hz : DirectedBand v L width z) {σ : ℝ} (hσ : 0 < σ)
    (hreg : ∀ i, ∀ s ∈ Icc σ (width - σ), ∀ t,
      (∃ (R : ℝ) (J : Finset (Fin 4)) (H : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point),
        0 < R ∧ GroupBall v (z i s t) R J H e) ∧ HasChart v (z i s t)) :
    ∃ h : ℝ, 0 < h ∧ ∀ i, ∀ s ∈ Icc σ (width - σ), ∀ a : ℝ, ∃ (q : Point) (R : ℝ),
      ChartBall v q R ∧ ∀ u ∈ Icc 0 h, z i s (a + u) ∈ Metric.ball q R := by
  obtain ⟨hrays, -, hchart, -⟩ :=
    hz.innerMembers_premises hv hL hσ fun i s hs t => (hreg i s hs t).2
  have hballs : ∀ y ∈ innerMembers z L width σ, ∀ t, ∃ (R : ℝ) (J : Finset (Fin 4))
      (I : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point), 0 < R ∧ GroupBall v (y t) R J I e := by
    intro y hy t
    obtain ⟨i, ⟨s, φ⟩, ⟨hs, -⟩, rfl⟩ := mem_iUnion.mp hy
    exact (hreg i s hs (t + φ)).1
  obtain ⟨h, hh, hunif⟩ :=
    exists_uniform_groupBall hL (hz.isCompact_innerMembers hσ) hrays hballs one_pos
  refine ⟨h / 2, by positivity, fun i s hs a => ?_⟩
  have hmem : z i s ∈ innerMembers z L width σ :=
    mem_iUnion.mpr ⟨i, (s, 0), ⟨hs, le_rfl, hL.le⟩, shiftPath_zero _⟩
  obtain ⟨p, R, J, I, e, hG, ⟨y, hy, t, rfl⟩, -, hR, hsub⟩ := hunif _ hmem a
  have hR0 : 0 < R := by linarith
  refine ⟨y t, R, hG.toChartBall hR0 ⟨hchart y hy t, fun k => ?_⟩, fun u hu => ?_⟩
  · exact PeriodicRay.inside (hrays hy) t k
  refine Metric.ball_subset_ball (by linarith) (hsub ?_)
  have h1 := (lipschitz_of_periodicRay (hrays hmem)).dist_le_mul (a + u) a
  rw [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hu.1] at h1
  exact Metric.mem_ball.mpr (h1.trans_lt (by linarith [hu.2]))

end HearingTetrahedra.Wave.RowEvaluation
