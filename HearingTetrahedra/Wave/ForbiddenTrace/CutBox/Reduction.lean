import HearingTetrahedra.Wave.ForbiddenTrace.CutBox.BoxBound
import HearingTetrahedra.Wave.ForbiddenTrace.CutBox.Refinement
import HearingTetrahedra.Wave.ForbiddenTrace.TraceReduction

/-! # The periodic trace estimate from complementary bounds on small cells

The weight of a refined word is cut into finitely many pieces, each captured by
buffers of small support. A complementary bound for all small buffers then gives
the periodic trace estimate. -/

noncomputable section
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology BigOperators SchwartzMap ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.CutBox
open PeriodicTrace ForbiddenArc ImageEvaluation

/-- All buffers are supported within `δ` of the coordinates of `z`. -/
def SmallBuffers {n : ℕ} {o : BoxCoord n → ℝ} (β : Buffers o) (z : MarkedPoint n)
    (δ : ℝ) : Prop :=
  ∀ q, tsupport (β.val q) ⊆ Ioo (coord z q - δ) (coord z q + δ)

/-- Near every point of `S`, small buffers admit a spare gap whose complementary
words decay at order `N+3`, uniformly in the frequency and the Fourier mode. -/
def CellEstimate {U : Opens Point} (B : DirichletEigenbasis U) (N : ℕ) {n : ℕ}
    (S : Set (MarkedPoint n)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, ∀ (o : BoxCoord n → ℝ) (β : Buffers o), SmallBuffers β z δ →
    ∃ (t : Fin (n+1)) (p : ℕ) (C : ℝ), 0 ≤ C ∧ ComplementBound B o β t (N+3) p C

/-- The marked tuples whose delays and positions lie in `K`. -/
def swapSet {m : ℕ} (K : Set (DelayPosition m)) : Set (MarkedPoint m) :=
  (fun z => (z.2, z.1)) ⁻¹' K

theorem isCompact_swapSet {m : ℕ} {K : Set (DelayPosition m)} (hK : IsCompact K) :
    IsCompact (swapSet K) :=
  (ContinuousLinearEquiv.prodComm ℝ (Fin (m+1) → Point)
    (Fin (m+1) → ℝ)).toHomeomorph.isCompact_preimage.mpr hK

private theorem exists_product_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {φ : X → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (M : X →L[ℝ] Y) {K : Set Y} (p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (a : CellAmplitude K ℂ) (A : ℝ), 0 ≤ A → a.BoundedBy p A →
      ∀ j ≤ p, ∀ x, ‖iteratedFDeriv ℝ j (fun y => φ y * a.val (M y)) x‖ ≤ D * A := by
  have hb (i : ℕ) : ∃ c : ℝ, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ c :=
    (hc.iteratedFDeriv i).exists_bound_of_continuous
      (hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose c hc' using hb
  let P : ℝ := ∑ i ∈ Finset.range (p+1), |c i|
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2^p * P * (1 + ‖M‖)^p, by positivity, fun a A hA ha j hj x => ?_⟩
  have hM1 : 1 ≤ 1 + ‖M‖ := le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg M)
  have hφP (i : ℕ) (hi : i ≤ p) (x : X) : ‖iteratedFDeriv ℝ i φ x‖ ≤ P :=
    (hc' i x).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |c i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))
  have haa (i : ℕ) (hi : i ≤ p) (y : Y) : ‖iteratedFDeriv ℝ i a.val y‖ ≤ A := by
    by_cases hy : y ∈ tsupport a.val
    · exact ha i hi y (a.supported hy)
    have hz : iteratedFDeriv ℝ i a.val y = 0 := by
      by_contra hne
      exact hy (support_iteratedFDeriv_subset (𝕜 := ℝ) i hne)
    rw [hz, norm_zero]
    exact hA
  have hg (i : ℕ) (hi : i ≤ p) :
      ‖iteratedFDeriv ℝ i (a.val ∘ M) x‖ ≤ A * (1 + ‖M‖)^p := by
    rw [M.iteratedFDeriv_comp_right a.smooth x (i := i) (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul (haa i hi _) ?_ (by positivity) hA
    exact (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg M)
      (le_add_of_nonneg_left zero_le_one) _).trans (pow_le_pow_right₀ hM1 hi)
  refine (norm_iteratedFDeriv_mul_le (N := ∞) hφ (a.smooth.comp M.contDiff) x
    (n := j) (by exact_mod_cast le_top)).trans ?_
  refine (Finset.sum_le_sum (g := fun i => (j.choose i : ℝ) * (P * (A * (1 + ‖M‖)^p)))
    (fun i hi => ?_)).trans ?_
  · have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hφP i (hij.trans hj) x)
      (hg (j-i) ((Nat.sub_le j i).trans hj)) (norm_nonneg _) hP) (Nat.cast_nonneg _)
  rw [← Finset.sum_mul]
  have h2 : (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)) = 2^j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [h2]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj)
    (by positivity)).trans (le_of_eq (by ring))

/-- The trace of one refined word obeys the estimate when its cells do. -/
theorem exists_word_bound {U : Opens Point} (B : DirichletEigenbasis U)
    (hU : Bornology.IsBounded (U : Set Point)) (hg : CubicGrowth (eigenFrequency B)) {m n : ℕ} {K : Set (DelayPosition m)}
    (hK : IsCompact K) {Φ : MarkedPoint n → ℂ} (hΦ : JointTest Φ)
    (L : MarkedPoint n →L[ℝ] MarkedPoint m) {N : ℕ}
    (H : CellEstimate B N (tsupport Φ ∩ L ⁻¹' swapSet K)) :
    ∃ (q : ℕ) (D : ℝ), 0 ≤ D ∧
      ∀ (a : CellAmplitude K ℂ) (A k : ℝ), 0 ≤ A → 1 ≤ k → a.BoundedBy q A →
        ‖cyclicTrace (eigenModes B) (eigenFrequency B)
          (fun z => Φ z * a.val ((L z).2, (L z).1)) k‖ * k^N ≤ D * A := by
  classical
  obtain ⟨r, hr, hsub⟩ := hU.subset_closedBall_lt 0 0
  obtain ⟨δ₀, hδ₀, H⟩ := H
  let δ : ℝ := min δ₀ (1/2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδh : δ ≤ 1/2 := min_le_right _ _
  set S : Set (MarkedPoint n) := tsupport Φ ∩ L ⁻¹' swapSet K with hSdef
  have hS : IsCompact S :=
    hΦ.2.isCompact.inter_right ((isCompact_swapSet hK).isClosed.preimage L.continuous)
  let V : MarkedPoint n → Set (MarkedPoint n) := fun x => ⋂ q, {z | |coord z q - coord x q| < δ/4}
  have hVo (x : MarkedPoint n) : IsOpen (V x) :=
    isOpen_iInter_of_finite fun q =>
      isOpen_lt ((continuous_coord q).sub continuous_const).abs continuous_const
  have hVx (x : MarkedPoint n) : x ∈ V x := mem_iInter.mpr fun q => by
    change |coord x q - coord x q| < δ/4
    rw [sub_self, abs_zero]
    positivity
  obtain ⟨F, hF, hcov⟩ := hS.elim_nhds_subcover V (fun x _ => (hVo x).mem_nhds (hVx x))
  let J := F.card
  let c : Fin J → MarkedPoint n := fun j => (F.equivFin.symm j).val
  have hcS (j : Fin J) : c j ∈ S := hF _ (F.equivFin.symm j).property
  let b : ContDiffBump (0 : ℝ) := ⟨δ/4, δ/2, by positivity, by linarith⟩
  let θ : Fin J → MarkedPoint n → ℂ := fun j z => ∏ q, (b (coord z q - coord (c j) q) : ℂ)
  let χ : Fin J → MarkedPoint n → ℂ := fun j z =>
    θ j z * ∏ i ∈ Finset.univ.filter (· < j), (1 - θ i z)
  have hcoord (q : BoxCoord n) : ContDiff ℝ ∞ (fun z : MarkedPoint n => coord z q) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) q).comp
      (flat (m := n)).symm.toContinuousLinearMap).contDiff
  have hθ (j : Fin J) : ContDiff ℝ ∞ (θ j) :=
    contDiff_prod fun q _ => Complex.ofRealCLM.contDiff.comp
      (b.contDiff.comp ((hcoord q).sub contDiff_const))
  have hχ (j : Fin J) : ContDiff ℝ ∞ (χ j) :=
    (hθ j).mul (contDiff_prod fun i _ => contDiff_const.sub (hθ i))
  have hχS (z : MarkedPoint n) (hz : z ∈ S) : ∑ j, χ j z = 1 := by
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hcov hz)
    obtain ⟨hxF, hzV⟩ := mem_iUnion.mp hx
    let j := F.equivFin ⟨x, hxF⟩
    have hcj : c j = x := by simp [c, j]
    have h1 : θ j z = 1 := by
      refine Finset.prod_eq_one fun q _ => ?_
      rw [b.one_of_mem_closedBall, Complex.ofReal_one]
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, hcj]
      exact (mem_iInter.mp hzV q : |coord z q - coord x q| < δ/4).le
    have h0 : ∏ i, (1 - θ i z) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h1, sub_self])
    have h := Finset.prod_one_sub_ordered Finset.univ (fun i => θ i z)
    rw [h0] at h
    exact (sub_eq_zero.mp h.symm).symm
  let w : Fin J → (MarkedPoint m → ℂ) → MarkedPoint n → ℂ := fun j u z =>
    (χ j z * Φ z) * u (L z)
  have hχΦ (j : Fin J) : JointTest (fun z => χ j z * Φ z) :=
    ⟨(hχ j).mul hΦ.1, hΦ.2.mul_left⟩
  -- the buffers of each piece
  let o : Fin J → BoxCoord n → ℝ := fun j q => coord (c j) q - 1/2
  let bq : (j : Fin J) → (q : BoxCoord n) → ContDiffBump (coord (c j) q) := fun j q =>
    ⟨δ/2, 3*δ/4, by positivity, by linarith⟩
  let β : ∀ j, Buffers (o j) := fun j =>
    { val := fun q => bq j q
      smooth := fun q => (bq j q).contDiff
      compact := fun q => (bq j q).hasCompactSupport
      support := fun q x hx => by
        rw [(bq j q).tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hx
        have h := abs_le.mp hx
        change -(3*δ/4) ≤ _ ∧ _ ≤ 3*δ/4 at h
        constructor <;> simp only [o] <;> linarith [h.1, h.2]
      range := fun q x => ⟨(bq j q).nonneg, (bq j q).le_one⟩
      one := fun q z hz => by
        have h0 : tsupport (0 : MarkedPoint n → ℂ) = ∅ := tsupport_eq_empty_iff.mpr rfl
        rw [h0] at hz
        exact hz.elim }
  have hsmall (j : Fin J) : SmallBuffers (β j) (c j) δ₀ := by
    intro q x hx
    change x ∈ tsupport (bq j q) at hx
    rw [(bq j q).tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hx
    have h := abs_le.mp hx
    change -(3*δ/4) ≤ _ ∧ _ ≤ 3*δ/4 at h
    have h2 : δ ≤ δ₀ := min_le_left _ _
    constructor <;> linarith [h.1, h.2]
  have hcap (j : Fin J) (u : MarkedPoint m → ℂ) (q : BoxCoord n) (z : MarkedPoint n)
      (hz : z ∈ tsupport (w j u)) : (β j).val q (coord z q) = 1 := by
    let D : Set (MarkedPoint n) := {z | |coord z q - coord (c j) q| ≤ δ/2}
    have hD : IsClosed D :=
      isClosed_le ((continuous_coord q).sub continuous_const).abs continuous_const
    have hz' : z ∈ D := by
      refine closure_minimal (fun y hy => ?_) hD hz
      have h1 : θ j y ≠ 0 :=
        left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy))
      have h2 := Finset.prod_ne_zero_iff.mp h1 q (Finset.mem_univ q)
      have h3 : coord y q - coord (c j) q ∈ Function.support b :=
        Complex.ofReal_ne_zero.mp h2
      rw [b.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h3
      exact h3.le
    change bq j q (coord z q) = 1
    refine (bq j q).one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact hz'
  -- the bound of each piece
  have hpiece (j : Fin J) : ∃ (q : ℕ) (D : ℝ), 0 ≤ D ∧
      ∀ (a : CellAmplitude K ℂ) (A k : ℝ), 0 ≤ A → 1 ≤ k → a.BoundedBy q A →
        ‖cyclicTrace (eigenModes B) (eigenFrequency B)
          (w j (fun z => a.val (z.2, z.1))) k‖ * k^N ≤ D * A := by
    obtain ⟨t, p, C, hC, hcb⟩ := H (c j) (hcS j) (o j) (β j) (hsmall j)
    obtain ⟨q, C', hC', hbb⟩ := boxBlockBound_of_complementBound B (β j) t hr
      (univ : Set (DelayPosition n)) hC hcb
    let e : DelayPosition n ≃L[ℝ] MarkedPoint n :=
      ContinuousLinearEquiv.prodComm ℝ (Fin (n+1) → ℝ) (Fin (n+1) → Point)
    let e' : MarkedPoint m ≃L[ℝ] DelayPosition m :=
      ContinuousLinearEquiv.prodComm ℝ (Fin (m+1) → Point) (Fin (m+1) → ℝ)
    let M : DelayPosition n →L[ℝ] DelayPosition m :=
      e'.toContinuousLinearMap.comp (L.comp e.toContinuousLinearMap)
    let φ : DelayPosition n → ℂ := fun y => χ j (e y) * Φ (e y)
    have hφ : ContDiff ℝ ∞ φ := (hχΦ j).1.comp e.contDiff
    have hφc : HasCompactSupport φ := (hχΦ j).2.comp_homeomorph e.toHomeomorph
    obtain ⟨D, hD, hDb⟩ := exists_product_bound hφ hφc M (K := K) q
    refine ⟨q, C' * D, mul_nonneg hC' hD, fun a A k hA hk ha => ?_⟩
    let a' : CellAmplitude (univ : Set (DelayPosition n)) ℂ :=
      ⟨fun y => φ y * a.val (M y), hφ.mul (a.smooth.comp M.contDiff), subset_univ _⟩
    have ha' : a'.BoundedBy q (D * A) := fun i hi x _ => hDb a A hA ha i hi x
    have hw : JointTest (w j (fun z => a.val (z.2, z.1))) := by
      have hu : ContDiff ℝ ∞ (fun z : MarkedPoint m => a.val (z.2, z.1)) :=
        a.smooth.comp e'.contDiff
      exact ⟨(hχΦ j).1.mul (hu.comp L.contDiff), (hχΦ j).2.mul_right⟩
    have hβ := hcap j (fun z => a.val (z.2, z.1))
    have hbud := hbb a' (D*A) k (mul_nonneg hD hA) hk ha' hw hβ
    have hk0 : 0 ≤ k := le_trans zero_le_one hk
    have h := box_trace_bound B (w j (fun z => a.val (z.2, z.1))) hw (o j)
      ((β j).attach hw hβ) hU hr hsub hk
      (summable_cyclicMode (orthonormal_eigenModes B) hg hw k)
      t 0 hbud _
      (tendsto_cutTrace (orthonormal_eigenModes B) hg hw k 0)
    exact h.trans (le_of_eq (by ring))
  choose q D hD hbound using hpiece
  refine ⟨Finset.univ.sup q, ∑ j, D j, Finset.sum_nonneg fun j _ => hD j,
    fun a A k hA hk ha => ?_⟩
  set u : MarkedPoint m → ℂ := fun z => a.val (z.2, z.1) with hu
  have hus (z : MarkedPoint m) (hz : z ∉ swapSet K) : u z = 0 :=
    image_eq_zero_of_notMem_tsupport (f := a.val) (fun h => hz (a.supported h))
  have hwj (j : Fin J) : JointTest (w j u) := by
    have h1 : ContDiff ℝ ∞ u := a.smooth.comp
      (ContinuousLinearEquiv.prodComm ℝ (Fin (m+1) → Point) (Fin (m+1) → ℝ)).contDiff
    exact ⟨(hχΦ j).1.mul (h1.comp L.contDiff), (hχΦ j).2.mul_right⟩
  have hsplit : (fun z => Φ z * u (L z)) = fun z => ∑ j, w j u z := by
    funext z
    have h : (∑ j, w j u z) = (∑ j, χ j z) * (Φ z * u (L z)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    rw [h]
    by_cases h0 : Φ z * u (L z) = 0
    · rw [h0, mul_zero]
    · have hz : z ∈ S := by
        refine ⟨subset_tsupport Φ (left_ne_zero_of_mul h0), ?_⟩
        by_contra hc
        exact right_ne_zero_of_mul h0 (hus _ hc)
      rw [hχS z hz, one_mul]
  change ‖cyclicTrace (eigenModes B) (eigenFrequency B) (fun z => Φ z * u (L z)) k‖ * k^N ≤ _
  rw [hsplit, (cyclicTrace_sum (orthonormal_eigenModes B) hg
    Finset.univ (fun j => w j u) (fun j _ => hwj j) k).2, Finset.sum_mul]
  have hk0 : 0 ≤ k := le_trans zero_le_one hk
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hk0 N)).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => hbound j a A k hA hk
    (CellAmplitude.boundedBy_mono ha (Finset.le_sup (Finset.mem_univ j)))

/-- The estimate for refined words: away from periodic rays there is a refinement of
the word all of whose cells admit the complementary estimate. -/
def RefinedCellEstimate : Prop :=
  ∀ v : Fin 4 → Point, AffineIndependent ℝ v →
    ∀ (B : DirichletEigenbasis (tetrahedronInterior v)) (m : ℕ) (K : Set (DelayPosition m)),
      IsCompact K → (∀ z ∈ K, ∀ i, 0 < z.1 i) → AwayFromPeriodicRays v K →
      ∀ N : ℕ, ∃ R : Refinement (eigenModes B) (eigenFrequency B) (swapSet K),
        ∀ g, CellEstimate B N (tsupport (R.weight g) ∩ R.map g ⁻¹' swapSet K)

theorem periodicTraceEstimate_of_refinedCellEstimate (H : RefinedCellEstimate)
    (cut : ∀ m : ℕ, Fin (m+1)) : PeriodicTraceEstimate cut := by
  classical
  intro v hv B m K hK hpos haway N
  have hU := isBounded_tetrahedronInterior v
  obtain ⟨R, hR⟩ := H v hv B m K hK hpos haway N
  let := R.fin
  have h (g : R.G) := exists_word_bound B hU (cubicGrowth_eigenFrequency B) hK (R.test g) (R.map g) (hR g)
  choose q D hD hb using h
  refine ⟨Finset.univ.sup q, ∑ g, D g, Finset.sum_nonneg fun g _ => hD g, ?_⟩
  intro a A k hA hk ha T hT
  let u : MarkedPoint m → ℂ := fun z => a.val (z.2, z.1)
  have hu : JointTest u := by
    let e : MarkedPoint m ≃L[ℝ] DelayPosition m :=
      ContinuousLinearEquiv.prodComm ℝ (Fin (m+1) → Point) (Fin (m+1) → ℝ)
    have hc : HasCompactSupport a.val := hK.of_isClosed_subset (isClosed_tsupport _) a.supported
    exact ⟨a.smooth.comp e.contDiff, hc.comp_homeomorph e.toHomeomorph⟩
  have hsub : tsupport u ⊆ swapSet K := fun z hz => a.supported
    (tsupport_comp_subset_preimage a.val
      (ContinuousLinearEquiv.prodComm ℝ (Fin (m+1) → Point) (Fin (m+1) → ℝ)).continuous hz)
  have hTu : T = cyclicTrace (eigenModes B) (eigenFrequency B) u k :=
    tendsto_nhds_unique hT
      (tendsto_cutTrace (orthonormal_eigenModes B) (cubicGrowth_eigenFrequency B) hu k (cut m))
  have hk0 : 0 ≤ k := le_trans zero_le_one hk
  rw [hTu, R.identity u hu hsub k]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hk0 N)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun g _ => hb g a A k hA hk
    (CellAmplitude.boundedBy_mono ha (Finset.le_sup (Finset.mem_univ g)))

end HearingTetrahedra.Wave.ForbiddenTrace.CutBox
