import HearingTetrahedra.Wave.OrbitCover.BandCompactness
import HearingTetrahedra.Wave.RowEvaluation.BandPieceRays

/-!
# The rays seen by one piece

A closed ray that visits a tuple in the support of a piece is close to the base ray of the piece.
So it lies on the carrier, its parameter is near that of the base ray, and if the large weight
vanishes near the tuples of the ends of the band, the ray belongs to the core.
-/

noncomputable section

open Filter Function Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped Topology

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L width σ σ₁ : ℝ} {ι : Type*} {z : ι → ℝ → Path} {K : Set Path}

/-- The rays off the carrier keep a positive distance from the core of the band over one period. -/
private theorem exists_core_gap [Finite ι] (hL : 0 < L) (hz : DirectedBand v L width z)
    (hmem : ∀ i, ∀ s ∈ Icc 0 width, ∀ φ : ℝ, timeShift (z i s) φ ∈ K)
    (hcomp : IsCompact (rays v L \ K)) (hσ : 0 ≤ σ) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ rays v L, ∀ x ∈ bandCore width σ z,
      (∀ t ∈ Icc 0 L, dist (y t) (x t) ≤ r) → y ∈ K := by
  have hsub : Icc σ (width - σ) ⊆ Icc 0 width := Icc_subset_Icc hσ (by linarith)
  let res : Path → C(Icc (0 : ℝ) L, Point) := fun y => y.restrict (Icc 0 L)
  have hres : Continuous res := ContinuousMap.continuous_restrict _
  let core (i : ι) (p : Icc σ (width - σ) × Icc (0 : ℝ) L) : C(Icc (0 : ℝ) L, Point) :=
    res (timeShift (z i p.1) p.2)
  have hcore (i : ι) : Continuous (core i) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h1 : Continuous fun p : Icc σ (width - σ) × Icc (0 : ℝ) L => z i p.1 :=
      ((hz.continuousOn i).mono hsub).domRestrict.comp continuous_fst
    change Continuous fun q : (Icc σ (width - σ) × Icc (0 : ℝ) L) × Icc (0 : ℝ) L =>
      z i q.1.1 ((q.2 : ℝ) + q.1.2)
    exact continuous_eval.comp ((h1.comp continuous_fst).prodMk (by fun_prop))
  have hA : IsCompact (res '' (rays v L \ K)) := hcomp.image hres
  have hB : IsCompact (⋃ i, range (core i)) := isCompact_iUnion fun i => isCompact_range (hcore i)
  have hdis : Disjoint (res '' (rays v L \ K)) (⋃ i, range (core i)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ h
    obtain ⟨i, ⟨⟨s, hs⟩, ⟨φ, hφ⟩⟩, h⟩ := mem_iUnion.mp h
    have hs' := hsub hs
    have heq : y = timeShift (z i s) φ := by
      have hper : Periodic (fun t => dist (y t) (timeShift (z i s) φ t)) L := fun t => by
        dsimp only
        rw [PeriodicRay.periodic hy.1 t, timeShift_apply, timeShift_apply, add_right_comm,
          PeriodicRay.periodic (hz.rays_mem i s hs')]
      ext1 t
      obtain ⟨u, hu, e⟩ := hper.exists_mem_Ico₀ hL t
      have h1 := DFunLike.congr_fun h ⟨u, Ico_subset_Icc_self hu⟩
      rw [← dist_eq_zero, e, dist_eq_zero]
      exact h1.symm
    exact hy.2 (heq ▸ hmem i s hs' φ)
  obtain ⟨r, hr, hfar⟩ := Metric.exists_pos_forall_lt_edist hA hB.isClosed hdis
  refine ⟨r, hr, fun y hy x hx hclose => ?_⟩
  by_contra hyK
  obtain ⟨i, s, hs, φ, rfl⟩ := hx
  have hs' := hsub hs
  set a := toIcoMod hL 0 φ with ha
  have mema := toIcoMod_mem_Ico hL 0 φ
  rw [zero_add, ← ha] at mema
  have hshift : res (timeShift (z i s) φ) = core i (⟨s, hs⟩, ⟨a, Ico_subset_Icc_self mema⟩) := by
    ext1 t
    change z i s ((t : ℝ) + φ) = z i s ((t : ℝ) + a)
    have h1 : φ = a + toIcoDiv hL 0 φ * L := by
      rw [← zsmul_eq_mul]
      exact (toIcoMod_add_toIcoDiv_zsmul hL 0 φ).symm
    conv_lhs => rw [h1, ← add_assoc]
    exact (PeriodicRay.periodic (hz.rays_mem i s hs')).int_mul _ _
  have h1 := hfar (res y) ⟨y, ⟨hy, hyK⟩, rfl⟩ (res (timeShift (z i s) φ))
    (mem_iUnion.mpr ⟨i, hshift ▸ mem_range_self _⟩)
  have h2 : dist (res y) (res (timeShift (z i s) φ)) ≤ r :=
    (ContinuousMap.dist_le r.coe_nonneg).mpr fun t => hclose t t.2
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h1
  exact absurd h2 (not_le.mpr (ENNReal.ofReal_lt_ofReal_iff'.mp h1).1)

/-- **The rays seen by one piece.** For small balls, a piece whose large weight vanishes near the
tuples of the rays outside the core sees only rays of the core. -/
theorem exists_seesBand [Finite ι] (hL : 0 < L) (hz : DirectedBand v L width z)
    (hK : ∀ y ∈ K, ∃ i, ∃ s ∈ Icc 0 width, ∃ φ : ℝ, y = timeShift (z i s) φ)
    (hmem : ∀ i, ∀ s ∈ Icc 0 width, ∀ φ : ℝ, timeShift (z i s) φ ∈ K)
    (hcomp : IsCompact (rays v L \ K)) (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ) (_hw : 2 * σ ≤ width) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∀ (ε η d : ℝ), IsolatedPeriod v L ε →
      ∀ (m : ℕ) (Φ : MarkedPoint m → ℝ)
        (P : RemainderPiece v m (bandCore width σ z) Φ η δ d),
      (∀ ζ : MarkedPoint m, ¬ Φ =ᶠ[𝓝 ζ] 0 →
        (∀ j, ζ.2 j ≤ δ) ∧ ∑ j, ζ.2 j ∈ Ioo (L - ε) (L + ε)) →
      (∀ i, ∀ s ∈ Icc σ₁ (width - σ₁), s ∉ Icc σ (width - σ) →
        ∀ (φ : ℝ) (t : Fin (m + 1) → ℝ), (∀ j, 0 < t j ∧ t j ≤ δ) → ∑ j, t j = L →
          Φ =ᶠ[𝓝 (fun j => timeShift (z i s) φ (markTime t j), t)] 0) →
      SeesBand v L δ (bandCore width σ z) (tsupport P.u) := by
  have hσ0 : 0 ≤ σ := (hσ₁.trans hσ).le
  obtain ⟨r, hr, hgap⟩ := exists_core_gap hL hz hmem hcomp hσ0
  obtain ⟨δ₁, hδ₁, hsep⟩ :=
    separatedParameters_of_directedBand hL hz (σ - σ₁) (sub_pos.mpr hσ)
  refine ⟨min (r / 5) (δ₁ / 5), lt_min (by positivity) (by positivity),
    fun δ hδ ε η d hiso m Φ P hΦ hends => ?_⟩
  have hδr : 5 * δ ≤ r := by linarith [hδ.2.trans (min_le_left _ _)]
  have hδ₁' : 5 * δ ≤ δ₁ := by linarith [hδ.2.trans (min_le_right _ _)]
  refine ⟨fun ζ hζ y hy hvis => ?_, fun ζ hζ j => (hΦ ζ (P.not_zero hζ)).1 j⟩
  obtain ⟨hle, hwin⟩ := hΦ ζ (P.not_zero hζ)
  have hdel (j) : 0 < ζ.2 j ∧ ζ.2 j ≤ δ := ⟨(P.delay_mem ζ hζ j).1, hle j⟩
  have hsum : ∑ j, ζ.2 j = L := hiso _ hwin ⟨y, hy⟩
  rw [hsum] at hy
  refine ⟨hsum, ?_⟩
  obtain ⟨i₀, s₀, hs₀, φ₀, hbase⟩ := P.base_mem
  have hsub : Icc σ (width - σ) ⊆ Icc 0 width := Icc_subset_Icc hσ0 (by linarith)
  have hbaseray : PeriodicRay v L P.base := by
    rw [hbase]
    exact periodicRay_shiftPath (hz.rays_mem _ _ (hsub hs₀)) _
  have hlip := lipschitz_of_periodicRay hy
  have hlipb := lipschitz_of_periodicRay hbaseray
  have hκ : P.κ ≤ δ := by
    linarith [P.scale_le 0, P.radius_le 0, P.scale_pos]
  have hnear : ∑ l, |P.delays l - ζ.2 l| ≤ P.κ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => abs_sub_comm _ _))
      (P.delay_near ζ hζ)
  have hclose (t : ℝ) (ht : t ∈ Icc 0 L) : dist (y t) (P.base t) ≤ 5 * δ := by
    obtain ⟨j, hj⟩ := exists_gap_of_mem (hsum ▸ ht)
    have h1 : dist (y t) (y (markTime ζ.2 j)) ≤ δ := by
      have h2 := hlip.dist_le_mul t (markTime ζ.2 j)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (by linarith [hj.1])] at h2
      linarith [hj.2, (hdel j).2]
    have h2 : dist (y (markTime ζ.2 j)) (P.p j) ≤ δ := by
      have h3 := Metric.mem_closedBall.mp (P.mem_closedBall hζ j)
      rw [hvis j] at h3
      linarith [P.radius_le j, P.radius_pos j]
    have h3 : dist (P.p j) (P.base (markTime P.delays j)) ≤ δ := by
      rw [dist_eq_norm]
      exact P.base_near j
    have h4 : dist (P.base (markTime P.delays j)) (P.base t) ≤ 2 * δ := by
      have h5 := hlipb.dist_le_mul (markTime P.delays j) t
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at h5
      have h6 := abs_le.mp ((abs_markTime_sub_le P.delays ζ.2 j).trans hnear)
      have h7 : |markTime P.delays j - t| ≤ 2 * δ :=
        abs_le.mpr ⟨by linarith [hj.2, (hdel j).2, h6.1],
          by linarith [hj.1, h6.2, (hdel j).1]⟩
      exact h5.trans h7
    linarith [dist_triangle (y t) (y (markTime ζ.2 j)) (P.base t),
      dist_triangle (y (markTime ζ.2 j)) (P.p j) (P.base t),
      dist_triangle (P.p j) (P.base (markTime P.delays j)) (P.base t)]
  have hyK : y ∈ K :=
    hgap y hy P.base P.base_mem fun t ht => (hclose t ht).trans hδr
  obtain ⟨i, s, hs, φ, hyeq⟩ := hK y hyK
  have hval (i : ι) (s φ t : ℝ) : timeShift (z i s) φ t = z i s (φ + t) := by
    rw [timeShift_apply, add_comm]
  obtain ⟨-, hss, -⟩ := hsep i i₀ s hs s₀ (hsub hs₀) φ φ₀ fun t ht => by
    rw [← hval, ← hval, ← hyeq, ← hbase]
    exact (hclose t ht).trans hδ₁'
  have hs1 : s ∈ Icc σ₁ (width - σ₁) := by
    have h := abs_le.mp hss
    exact ⟨by linarith [h.1, hs₀.1], by linarith [h.2, hs₀.2]⟩
  by_cases hcore : s ∈ Icc σ (width - σ)
  · exact ⟨i, s, hcore, φ, hyeq⟩
  have h1 := hends i s hs1 hcore φ ζ.2 hdel hsum
  have h2 : (fun j => timeShift (z i s) φ (markTime ζ.2 j), ζ.2) = ζ := by
    refine Prod.ext (funext fun j => ?_) rfl
    rw [hvis j, hyeq]
  rw [h2] at h1
  exact absurd h1 (P.not_zero hζ)

end HearingTetrahedra.Wave.RowEvaluation
