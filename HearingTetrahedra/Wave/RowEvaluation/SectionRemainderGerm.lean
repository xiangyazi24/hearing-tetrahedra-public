import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedCompressed
import HearingTetrahedra.Wave.ImageEvaluation.SectionCover
import HearingTetrahedra.Wave.RowEvaluation.RemainderGlue

/-!
# The local form of the remainder of a band near its closed tuples

Near a closed tuple of the carrier the selected weight minus the realizations of the sections at
all marks is the joint law times one minus some of the base weights of the sections. Only base
weights of marks deep in the interior enter, so this local form does not depend on the positions
near the faces.
-/

noncomputable section

open Filter Set Function
open scoped ContDiff Topology BigOperators
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L η ε : ℝ} {m : ℕ}

/-- The time of a mark, counted from another mark, agrees with its time up to periods. -/
theorem exists_markTime_cycle (s : Fin (m + 1) → ℝ) (j i : Fin (m + 1)) :
    ∃ n : ℤ, markTime s j + markTime (fun l => s (l + j)) i =
      markTime s (i + j) + n * ∑ l, s l := by
  have h0 (f : Fin (m + 1) → ℝ) : markTime f 0 = 0 := by
    have h : Finset.Iio (0 : Fin (m + 1)) = ∅ := by
      ext i
      simp
    simp [markTime, h]
  have hnext (k : Fin (m + 1)) : ∃ n : ℤ, markTime s k + s k = markTime s (k + 1) +
      n * ∑ l, s l := by
    rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
    · refine ⟨0, ?_⟩
      rw [Fin.coeSucc_eq_succ, markTime_succ]
      simp
    · refine ⟨1, ?_⟩
      have h : Finset.Iio (Fin.last m) ∪ {Fin.last m} = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton, Finset.mem_univ,
          iff_true]
        exact (Fin.le_last i).lt_or_eq
      rw [Fin.last_add_one, h0, ← h, Finset.sum_union (by simp), Finset.sum_singleton]
      unfold markTime
      push_cast
      ring
  induction i using Fin.induction with
  | zero => exact ⟨0, by simp [h0]⟩
  | succ i ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨n', hn'⟩ := hnext (i.castSucc + j)
    have h1 : i.castSucc + j + 1 = i.succ + j := by
      rw [← Fin.coeSucc_eq_succ, add_right_comm]
    rw [h1] at hn'
    refine ⟨n + n', ?_⟩
    rw [markTime_succ]
    push_cast
    linear_combination hn + hn'

/-- A tuple visited by a closed ray is visited, started at another mark, by the ray shifted to the
time of that mark. -/
theorem visits_rotate {y : Path} {z : MarkedPoint m} (hy : Function.Periodic y (∑ l, z.2 l))
    (h : PeriodicTrace.Visits y z) (j : Fin (m + 1)) : PeriodicTrace.Visits (timeShift y (markTime z.2 j)) (rotate j z) := by
  intro i
  obtain ⟨n, hn⟩ := exists_markTime_cycle z.2 j i
  change z.1 (i + j) = y (markTime (fun l => z.2 (l + j)) i + markTime z.2 j)
  rw [h (i + j), add_comm (markTime (fun l => z.2 (l + j)) i), hn]
  exact ((hy.int_mul n) _).symm

/-- A smooth cutoff that vanishes near the faces and is one deep inside. -/
private def faceCut (v : Fin 4 → Point) (d : ℝ) (x : Point) : ℝ :=
  ∏ k, Real.smoothTransition ((bary v k x - d) / d)

private theorem contDiff_faceCut (d : ℝ) : ContDiff ℝ ∞ (faceCut v d) := by
  refine contDiff_prod fun k _ => Real.smoothTransition.contDiff.comp
    ((ContDiff.sub ?_ contDiff_const).div_const _)
  have h : (fun x => bary v k x) = fun x => inner ℝ (grad v k) (x - 0) + bary v k 0 := by
    funext x
    have h1 := bary_sub v k x 0
    linarith
  change ContDiff ℝ ∞ (fun x => bary v k x)
  rw [h]
  exact ((contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))).add contDiff_const

private theorem faceCut_eq_zero {d : ℝ} (hd : 0 < d) {x : Point} (h : ∃ k, |bary v k x| < d) :
    faceCut v d x = 0 := by
  obtain ⟨k, hk⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ k) (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg ?_ hd.le))
  linarith [(abs_lt.mp hk).2]

private theorem faceCut_eq_one {d : ℝ} (hd : 0 < d) {x : Point} (h : Deep v (2 * d) x) :
    faceCut v d x = 1 := by
  refine Finset.prod_eq_one fun k _ => Real.smoothTransition.one_of_one_le
    ((one_le_div hd).mpr ?_)
  linarith [h k]

/-- The first gap of the passing rays of finitely many sections stays at a positive depth. -/
theorem exists_passing_depth (hv : AffineIndependent ℝ v) {ι : Type*} [Finite ι]
    (X : ι → RaySection v L)
    (hflight : ∀ α, ∀ y ∈ (X α).passing, ∀ s ∈ Icc 0 η, y s ∈ tetrahedronInterior v) :
    ∃ d : ℝ, 0 < d ∧ ∀ α, ∀ y ∈ (X α).passing, ∀ s ∈ Icc 0 η, Deep v d (y s) := by
  set S : Set Point := ⋃ α, (fun q : Path × ℝ => q.1 q.2) '' ((X α).passing ×ˢ Icc 0 η) with hS
  have hSc : IsCompact S := isCompact_iUnion fun α =>
    ((X α).compact_passing.prod isCompact_Icc).image continuous_eval
  have hmem : ∀ α, ∀ y ∈ (X α).passing, ∀ s ∈ Icc 0 η, y s ∈ S := fun α y hy s hs =>
    mem_iUnion.mpr ⟨α, (y, s), ⟨hy, hs⟩, rfl⟩
  have hin : ∀ x ∈ S, x ∈ tetrahedronInterior v := by
    intro x hx
    obtain ⟨α, ⟨y, s⟩, ⟨hy, hs⟩, rfl⟩ := mem_iUnion.mp hx
    exact hflight α y hy s hs
  rcases S.eq_empty_or_nonempty with h0 | hne
  · exact ⟨1, one_pos, fun α y hy s hs => absurd (hmem α y hy s hs) (by simp [h0])⟩
  have h (k : Fin 4) : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ S, d ≤ bary v k x := by
    obtain ⟨x, hx, hmin⟩ := hSc.exists_isMinOn hne (continuous_bary (v := v) k).continuousOn
    exact ⟨bary v k x,
      (ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv x).mp (hin x hx) k,
      fun z hz => hmin hz⟩
  choose d hd hle using h
  refine ⟨Finset.univ.inf' Finset.univ_nonempty d, (Finset.lt_inf'_iff _).mpr fun k _ => hd k,
    fun α y hy s hs k => ?_⟩
  exact (Finset.inf'_le d (Finset.mem_univ k)).trans (hle k _ (hmem α y hy s hs))

/-- **The local form of the remainder.** Near every closed tuple of the carrier with delays in the
support of the joint law, the remainder agrees with a function that does not depend on the
positions near the faces. -/
theorem exists_remainder_germ (hv : AffineIndependent ℝ v) {K : Set Path} {ι : Type*}
    [Fintype ι] (X : ι → RaySection v L)
    (hflight : ∀ α, ∀ y ∈ (X α).passing, ∀ s ∈ Icc 0 η, y s ∈ tetrahedronInterior v) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (m : ℕ) (θ : (Fin (m + 2) → ℝ) → ℝ) (ρ : ℝ → ℝ), Sampling θ ρ η →
      ∀ A : MarkedPoint (m + 1) → ℝ, Selects v L K θ A →
        ∀ w : ι → Fin (m + 2) → MarkedPoint (m + 1) → ℝ,
          (∀ α j, (X α).Realizes ε (rotatedLaw θ j) (w α j)) →
          ∀ y ∈ K, y ∈ rays v L → ∀ s ∈ tsupport θ, ∑ j, s j = L →
            ∃ Ψ : MarkedPoint (m + 1) → ℝ, ContDiff ℝ ∞ Ψ ∧ FaceIndependent v d₀ Ψ ∧
              (fun z => A z * θ z.2 - ∑ α, ∑ j, w α j (rotate j z))
                =ᶠ[𝓝 (fun j => y (markTime s j), s)] Ψ := by
  classical
  obtain ⟨d, hd, hdeep⟩ := exists_passing_depth hv X hflight
  have hd4 : 0 < d / 4 := by positivity
  refine ⟨d / 4, hd4, fun m θ ρ hθ A hA w hw y hyK hyr s hs hsum => ?_⟩
  set z : MarkedPoint (m + 1) := (fun j => y (markTime s j), s) with hz
  let P : Finset (ι × Fin (m + 2)) :=
    Finset.univ.filter fun q => timeShift y (markTime s q.2) ∈ (X q.1).passing
  let Ψ (u : MarkedPoint (m + 1)) : ℝ := θ u.2 * (1 - ∑ q ∈ P,
    (X q.1).base (u.1 q.2, u.1 (q.2 + 1)) * (faceCut v (d / 4) (u.1 q.2) *
      faceCut v (d / 4) (u.1 (q.2 + 1))))
  have hcoord (j : Fin (m + 2)) : ContDiff ℝ ∞ fun u : MarkedPoint (m + 1) => u.1 j :=
    (contDiff_apply ℝ Point j).comp contDiff_fst
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · refine (hθ.smooth.comp contDiff_snd).mul (contDiff_const.sub (ContDiff.sum fun q _ => ?_))
    exact ((X q.1).smooth_base.comp ((hcoord _).prodMk (hcoord _))).mul
      (((contDiff_faceCut _).comp (hcoord _)).mul ((contDiff_faceCut _).comp (hcoord _)))
  · intro j x t a ha hx
    have hz' (l : Fin (m + 2)) :
        faceCut v (d / 4) (update x j a l) = faceCut v (d / 4) (x l) := by
      rcases eq_or_ne l j with rfl | h
      · rw [update_self, faceCut_eq_zero hd4 ha, faceCut_eq_zero hd4 hx]
      · rw [update_of_ne h]
    refine congrArg (fun r => θ t * (1 - r)) (Finset.sum_congr rfl fun q _ => ?_)
    dsimp only
    rw [hz', hz']
    by_cases h1 : q.2 = j
    · rw [h1, faceCut_eq_zero hd4 hx]
      ring
    by_cases h2 : q.2 + 1 = j
    · rw [h2, faceCut_eq_zero hd4 hx]
      ring
    rw [update_of_ne h1, update_of_ne h2]
  -- the germ
  have hA1 : A =ᶠ[𝓝 z] 1 := hA.one z ⟨hs, hsum, y, hyK, fun _ => rfl⟩
  have hvis : PeriodicTrace.Visits y z := fun _ => rfl
  have hper : Function.Periodic y (∑ l, z.2 l) := by
    change Function.Periodic y (∑ l, s l)
    rw [hsum]
    exact PeriodicRay.periodic hyr
  have hterm (q : ι × Fin (m + 2)) : ∀ᶠ u in 𝓝 z, w q.1 q.2 (rotate q.2 u) =
      if q ∈ P then θ u.2 * ((X q.1).base (u.1 q.2, u.1 (q.2 + 1)) *
        (faceCut v (d / 4) (u.1 q.2) * faceCut v (d / 4) (u.1 (q.2 + 1)))) else 0 := by
    obtain ⟨α, j⟩ := q
    have hcont : Continuous (rotate (m := m + 1) j) := by
      unfold rotate
      fun_prop
    have hvr := visits_rotate hper hvis j
    have htot : ∑ l, (rotate j z).2 l = L := by
      rw [← hsum]
      exact Equiv.sum_comp (Equiv.addRight j) s
    have hray : timeShift y (markTime s j) ∈ rays v L := periodicRay_shiftPath hyr _
    by_cases hq : (α, j) ∈ P
    swap
    · have hnp : timeShift y (markTime s j) ∉ (X α).passing := fun h =>
        hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hoth := ((X α).cover hray).resolve_left hnp
      have h := hcont.continuousAt.eventually ((hw α j).other _ _ hoth hvr htot)
      filter_upwards [h] with u hu
      rw [if_neg hq, hu, Pi.zero_apply]
    have hpass : timeShift y (markTime s j) ∈ (X α).passing := (Finset.mem_filter.mp hq).2
    have h := hcont.continuousAt.eventually ((hw α j).passing _ _ hpass hvr htot)
    -- the two marks of the section are deep
    have hsj := hθ.gap s hs j
    have hdj : Deep v d (z.1 j) := by
      have h1 := hdeep α _ hpass 0 ⟨le_rfl, (hsj.1.trans hsj.2).le⟩
      rwa [timeShift_apply, zero_add] at h1
    have hdj' : Deep v d (z.1 (j + 1)) := by
      have h1 := hdeep α _ hpass (s j) ⟨hsj.1.le, hsj.2.le⟩
      have h2 := hvr 1
      have h3 : markTime (rotate j z).2 1 = s j := by
        have h4 := markTime_succ (rotate j z).2 (0 : Fin (m + 1))
        have h5 : markTime (rotate j z).2 (0 : Fin (m + 1)).castSucc = 0 := by
          have h6 : Finset.Iio ((0 : Fin (m + 1)).castSucc) = ∅ := by
            ext i
            simp
          unfold markTime
          rw [h6, Finset.sum_empty]
        rw [h5, zero_add, Fin.succ_zero_eq_one] at h4
        rw [h4]
        change s (0 + j) = s j
        rw [zero_add]
      rw [h3] at h2
      have h7 : z.1 (j + 1) = timeShift y (markTime s j) (s j) := by
        rw [← h2, add_comm j]
        rfl
      rw [h7]
      exact h1
    have hcut (l : Fin (m + 2)) (hl : Deep v d (z.1 l)) :
        ∀ᶠ u : MarkedPoint (m + 1) in 𝓝 z, faceCut v (d / 4) (u.1 l) = 1 := by
      have h1 : ∀ᶠ u : MarkedPoint (m + 1) in 𝓝 z, ∀ k, d / 2 < bary v k (u.1 l) := by
        refine eventually_all.mpr fun k => ?_
        have h2 : Continuous fun u : MarkedPoint (m + 1) => bary v k (u.1 l) :=
          (continuous_bary k).comp ((continuous_apply l).comp continuous_fst)
        exact h2.continuousAt.eventually_const_lt (lt_of_lt_of_le (half_lt_self hd) (hl k))
      filter_upwards [h1] with u hu
      refine faceCut_eq_one hd4 fun k => ?_
      linarith [hu k]
    filter_upwards [h, hcut j hdj, hcut (j + 1) hdj'] with u hu h1 h2
    rw [if_pos hq, hu, h1, h2, mul_one, mul_one]
    have h3 : rotatedLaw θ j (rotate j u).2 = θ u.2 := by
      change θ (fun i => u.2 (i - j + j)) = θ u.2
      simp only [sub_add_cancel]
    have h4 : firstTwo (rotate j u) = (u.1 j, u.1 (j + 1)) := by
      change (u.1 (0 + j), u.1 (1 + j)) = _
      rw [zero_add, add_comm 1 j]
    rw [h3, h4]
  filter_upwards [hA1, eventually_all.mpr hterm] with u hu hu'
  have h1 : ∑ α, ∑ j, w α j (rotate j u) = ∑ q ∈ P, θ u.2 *
      ((X q.1).base (u.1 q.2, u.1 (q.2 + 1)) *
        (faceCut v (d / 4) (u.1 q.2) * faceCut v (d / 4) (u.1 (q.2 + 1)))) := by
    rw [← Fintype.sum_prod_type' fun α j => w α j (rotate j u)]
    rw [Finset.sum_congr rfl fun q _ => hu' q, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hu, h1, ← Finset.mul_sum, Pi.one_apply]
  ring

end HearingTetrahedra.Wave.RowEvaluation
