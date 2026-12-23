import HearingTetrahedra.Wave.PeriodicTrace.ModelTrace
import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover
import HearingTetrahedra.Wave.RowEvaluation.RemainderModels

/-!
# The partition of the remainder of a band into pieces with image models

A compact family of periodic rays that visits no vertex and no active edge is cut into finitely
many pieces. Every piece has one image model for each mark, and its weight is invariant in each
position under the mirrors of the model of that mark. The localization of a piece uses only the
delays and the marks that are far from all faces, and these determine the ray.
-/

noncomputable section

open Filter Set
open scoped ContDiff Topology BigOperators
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- All barycentric coordinates of the point are at least `d`. -/
def Deep (v : Fin 4 → Point) (d : ℝ) (x : Point) : Prop := ∀ k, d ≤ bary v k x

/-- The barycentric coordinates depend continuously on the point. -/
theorem continuous_bary (k : Fin 4) : Continuous fun x => bary v k x := by
  have h : (fun x => bary v k x) = fun x => inner ℝ (grad v k) (x - 0) + bary v k 0 := by
    funext x
    have h1 := bary_sub v k x 0
    linarith
  rw [h]
  fun_prop

/-- The times of the marks of a closed tuple can be taken in two consecutive marks inside any
long enough time interval. -/
theorem exists_consecutive_marks {m : ℕ} {s : Fin (m + 1) → ℝ} {a b η T : ℝ}
    (hs : ∀ j, 0 < s j ∧ s j < η) (hsum : ∑ j, s j = T) (ha : 0 ≤ a) (hb : b ≤ T)
    (hab : 3 * η < b - a) :
    ∃ i : Fin m, a ≤ markTime s i.castSucc ∧ markTime s i.succ ≤ b := by
  classical
  have h0 : markTime s 0 = 0 := by
    have h : Finset.Iio (0 : Fin (m + 1)) = ∅ := by
      ext i
      simp
    simp [markTime, h]
  have hstep (i : Fin m) : markTime s i.succ = markTime s i.castSucc + s i.castSucc := by
    have h : Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) := by
      ext j
      simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.val_succ, Fin.val_castSucc,
        Fin.ext_iff]
      omega
    unfold markTime
    rw [h, Finset.sum_insert (by simp), add_comm]
  have hlast : markTime s (Fin.last m) + s (Fin.last m) = T := by
    have h : Finset.Iio (Fin.last m) ∪ {Fin.last m} = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton, Finset.mem_univ,
        iff_true]
      exact (Fin.le_last j).lt_or_eq
    rw [← hsum, ← h, Finset.sum_union (by simp), Finset.sum_singleton]
    rfl
  -- the first mark at or after `a`
  have hex : ∃ j : Fin (m + 1), a ≤ markTime s j := by
    refine ⟨Fin.last m, ?_⟩
    have := (hs (Fin.last m)).2
    have h2 := (hs (Fin.last m)).1
    linarith
  obtain ⟨j, hj, hmin⟩ := (Finset.univ.filter fun j => a ≤ markTime s j).exists_minimal
    (by obtain ⟨j, hj⟩ := hex; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
  rw [Finset.mem_filter] at hj
  have hη : 0 < η := (hs 0).1.trans (hs 0).2
  have hjle : markTime s j < a + η := by
    rcases Fin.eq_zero_or_eq_succ j with h | ⟨i, rfl⟩
    · rw [h, h0]
      linarith
    · have hlt : markTime s i.castSucc < a := by
        by_contra h
        rw [not_lt] at h
        have hle := hmin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          (Fin.castSucc_lt_succ (i := i)).le
        exact absurd (hle) (not_le.mpr Fin.castSucc_lt_succ)
      rw [hstep]
      linarith [(hs i.castSucc).2]
  have hjm : j.val < m := by
    rcases (Fin.le_last j).lt_or_eq with h | h
    · simpa [Fin.lt_def] using h
    · rw [h] at hjle
      have := (hs (Fin.last m)).2
      linarith
  refine ⟨⟨j.val, hjm⟩, ?_, ?_⟩
  · exact hj.2
  · rw [hstep]
    have h1 : (⟨j.val, hjm⟩ : Fin m).castSucc = j := by
      ext
      rfl
    rw [h1]
    linarith [(hs j).2]

/-- Each ray of a compact family that meets the interior spends a time interval of a common length
deep inside, and this interval lies in one period. -/
theorem exists_deep_interval (hv : AffineIndependent ℝ v) (hL : 0 < L) {K : Set Path}
    (hK : IsCompact K) (hrays : K ⊆ rays v L)
    (hin : ∀ y ∈ K, ∃ s, y s ∈ tetrahedronInterior v) :
    ∃ d ℓ : ℝ, 0 < d ∧ 0 < ℓ ∧ ∀ y ∈ K, ∃ a, 0 ≤ a ∧ a + ℓ ≤ L ∧
      ∀ u ∈ Icc a (a + ℓ), Deep v d (y u) := by
  -- a positive depth at one time, uniformly near each ray
  have hpt : ∀ y ∈ K, ∃ (d : ℝ) (t : ℝ), 0 < d ∧ t ∈ Ico 0 L ∧ Deep v d (y t) := by
    intro y hy
    obtain ⟨s, hs⟩ := hin y hy
    obtain ⟨t, ht, he⟩ := (PeriodicRay.periodic (hrays hy)).exists_mem_Ico₀ hL s
    rw [he] at hs
    rw [ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv] at hs
    refine ⟨Finset.univ.inf' Finset.univ_nonempty fun k => bary v k (y t), t,
      (Finset.lt_inf'_iff _).mpr fun k _ => hs k, ht, fun k => ?_⟩
    exact Finset.inf'_le (fun k => bary v k (y t)) (Finset.mem_univ k)
  rcases K.eq_empty_or_nonempty with h0 | hne
  · exact ⟨1, L, one_pos, hL, fun y hy => absurd hy (by simp [h0])⟩
  choose! d t hd ht hdeep using hpt
  let O : K → Set Path := fun y => {z | ∀ k, d y / 2 < bary v k (z (t y))}
  have hO (y : K) : IsOpen (O y) := by
    have h : O y = ⋂ k, {z : Path | d y / 2 < bary v k (z (t y))} := by
      ext z
      simp [O]
    rw [h]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt continuous_const ((continuous_bary k).comp (ContinuousEvalConst.continuous_eval_const _))
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover O hO (fun y hy => mem_iUnion.mpr
    ⟨⟨y, hy⟩, fun k => lt_of_lt_of_le (half_lt_self (hd y hy)) (hdeep y hy k)⟩)
  have hFne : F.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨z, hz, _⟩ := mem_iUnion₂.mp (hF hy)
    exact ⟨z, hz⟩
  set d₀ : ℝ := F.inf' hFne (fun y => d y / 2) with hd₀
  have hd₀0 : 0 < d₀ := (Finset.lt_inf'_iff _).mpr fun y _ => half_pos (hd y y.2)
  set G : ℝ := 1 + ∑ k, ‖grad v k‖ with hG
  have hG0 : 0 < G := by positivity
  set ℓ : ℝ := min (d₀ / (2 * G)) (L / 2) with hℓ
  have hℓ0 : 0 < ℓ := lt_min (by positivity) (half_pos hL)
  refine ⟨d₀ / 2, ℓ, half_pos hd₀0, hℓ0, fun y hy => ?_⟩
  obtain ⟨z, hzF, hz⟩ := mem_iUnion₂.mp (hF hy)
  have htz := ht z z.2
  -- the interval starts or ends at the deep time
  have hℓL : ℓ ≤ L / 2 := min_le_right _ _
  obtain ⟨a, ha0, haL, hat⟩ : ∃ a, 0 ≤ a ∧ a + ℓ ≤ L ∧
      ∀ u ∈ Icc a (a + ℓ), |u - t z| ≤ ℓ := by
    rcases le_total (t z) (L / 2) with h | h
    · refine ⟨t z, htz.1, by linarith, fun u hu => ?_⟩
      rw [abs_le]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · refine ⟨t z - ℓ, by linarith, by linarith [htz.2], fun u hu => ?_⟩
      rw [abs_le]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨a, ha0, haL, fun u hu k => ?_⟩
  have h1 : d₀ < bary v k (y (t z)) :=
    lt_of_le_of_lt (Finset.inf'_le (fun y : K => d y / 2) hzF) (hz k)
  have h2 : ‖y u - y (t z)‖ ≤ |u - t z| := by
    have h := (lipschitz_of_periodicRay (hrays hy)).dist_le_mul u (t z)
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs] using h
  have h3 := abs_real_inner_le_norm (grad v k) (y u - y (t z))
  rw [← bary_sub] at h3
  have h4 : ‖grad v k‖ ≤ G := by
    have h5 := Finset.single_le_sum (f := fun k => ‖grad v k‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ k)
    linarith
  have h6 : ‖grad v k‖ * ‖y u - y (t z)‖ ≤ G * (d₀ / (2 * G)) :=
    mul_le_mul h4 (h2.trans ((hat u hu).trans (min_le_left _ _))) (norm_nonneg _) hG0.le
  have h7 : G * (d₀ / (2 * G)) = d₀ / 2 := by
    field_simp
  have h8 := (abs_le.mp (h3.trans (h6.trans_eq h7))).1
  linarith

end HearingTetrahedra.Wave.RowEvaluation
