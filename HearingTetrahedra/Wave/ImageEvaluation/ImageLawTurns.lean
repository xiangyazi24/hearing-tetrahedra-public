import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPeriod
import HearingTetrahedra.Wave.ImageEvaluation.ImageLawEdges
import HearingTetrahedra.Wave.ImageEvaluation.ImageLawFaces
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The image law passes to the rays near a ray that visits no vertex

The image law away from the vertices. The legs of a periodic ray between its bends have
directions that depend only on the word of contact strata, since the bend points minimize the
cyclic chord sum over these strata. Hence a turn that violates the image law keeps its
directions along a sequence of rays with the same word, and passes to the limit as long as the
limit point is not a vertex.
-/

noncomputable section

open Filter Set
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.OrbitCover HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {y z : Path}

/-! ### The legs of a ray between its bends -/

/-- A ray that bends keeps bending at the same times of every period. -/
private theorem bent_add_period (hz : PeriodicRay v L z) {t : ℝ} {m : ℤ} (h : Bent z t) :
    Bent z (t + m * L) := by
  rintro ⟨x, u, hxu⟩
  have hper := PeriodicRay.periodic hz
  refine h ⟨x + ((m : ℝ) * L) • u, u, ?_⟩
  have hc : Tendsto (fun s : ℝ => s + m * L) (𝓝 t) (𝓝 (t + m * L)) :=
    (continuous_id.add continuous_const).tendsto t
  filter_upwards [hc.eventually hxu] with s hs
  rw [← (hper.int_mul m) s, hs, add_smul]
  abel

/-- Tangential conservation: at any time the two directions of a ray have the same components
along the current stratum. -/
private theorem inner_eq_of_germ (hz : PeriodicRay v L z) {c : ℝ} {a b w : Point} {δ : ℝ}
    (hδ : 0 < δ) (ha : ∀ s ∈ Icc 0 δ, z (c - s) = z c - s • a)
    (hb : ∀ s ∈ Icc 0 δ, z (c + s) = z c + s • b) (hw : w ∈ tangent v (z c)) :
    ⟪w, a⟫ = ⟪w, b⟫ := by
  obtain ⟨Γ, hΓ, _, hs⟩ := hz
  obtain ⟨α, hα⟩ := eventually_tangential_motion hΓ c (w := w) (by rwa [hs])
  simp only [hs] at hα
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp hα
  obtain ⟨h, h0, h1, h2⟩ : ∃ h : ℝ, 0 < h ∧ h < r ∧ h ≤ δ :=
    ⟨min (r / 2) δ, lt_min (by linarith) hδ, (min_le_left _ _).trans_lt (by linarith),
      min_le_right _ _⟩
  have e1 := hsub (y := c - h) (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos h0]
    exact h1)
  have e2 := hsub (y := c + h) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos h0]
    exact h1)
  rw [ha h ⟨h0.le, h2⟩, inner_sub_right, real_inner_smul_right] at e1
  rw [hb h ⟨h0.le, h2⟩, inner_add_right, real_inner_smul_right] at e2
  have e3 : h * ⟪w, a⟫ = h * ⟪w, b⟫ := by linear_combination -e1 - e2
  exact mul_left_cancel₀ h0.ne' e3

/-- **The legs of a ray.** The bend times of one period, the lengths of the legs that start there
and their directions. -/
theorem exists_legs (hL : 0 < L) (hz : PeriodicRay v L z) (hbent : ∃ t, Bent z t) :
    ∃ (n : ℕ) (t g : Fin (n + 1) → ℝ) (p : Fin (n + 1) → Point),
      (∀ i, t i ∈ Ico 0 L ∧ Bent z (t i)) ∧ (∀ u ∈ Ico 0 L, Bent z u → ∃ i, t i = u) ∧
      PeriodicTrace.contactWord v L z = List.ofFn (fun i => faces v (z (t i))) ∧
      (∀ i, 0 < g i) ∧ (∀ i, ‖p i‖ = 1) ∧
      (∀ i, ∀ s ∈ Icc 0 (g i), z (t i + s) = z (t i) + s • p i) ∧
      (∀ i, ∀ s ∈ Icc 0 (g i),
        z (t (finRotate _ i) - s) = z (t (finRotate _ i)) - s • p i) ∧
      (∀ i, z (t (finRotate _ i)) = z (t i) + g i • p i) ∧ ∑ i, g i = L := by
  classical
  have hfin := finite_bendTimes hz
  have hper := PeriodicRay.periodic hz
  have hbper (u : ℝ) (k : ℤ) (h : Bent z u) : Bent z (u + k * L) := bent_add_period hz h
  have hseg (a b : ℝ) (hab : a < b) (h : ∀ u ∈ Ioo a b, ¬ Bent z u) :
      ∃ p : Point, ‖p‖ = 1 ∧ ∀ u ∈ Icc a b, z u = z a + (u - a) • p := by
    obtain ⟨Γ, hΓ, _, hs⟩ := hz
    have e : (fun s => space (Γ s)) = z := funext hs
    obtain ⟨p, hp, hl⟩ := exists_unit_segment hΓ hab (by rwa [e])
    exact ⟨p, hp, fun u hu => by rw [← hs, ← hs]; exact hl u hu⟩
  set F := hfin.toFinset with hF
  have hmemF (u : ℝ) : u ∈ F ↔ u ∈ Ico 0 L ∧ Bent z u := by
    rw [hF, Set.Finite.mem_toFinset]
    rfl
  have hFne : F.card ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := hbent
    have h1 := hbper u (-toIcoDiv hL 0 u) hu
    have h2 : u + ((-toIcoDiv hL 0 u : ℤ) : ℝ) * L = toIcoMod hL 0 u := by
      rw [toIcoMod, zsmul_eq_mul]
      push_cast
      ring
    rw [h2] at h1
    have h3 := toIcoMod_mem_Ico hL 0 u
    rw [zero_add] at h3
    have h4 := (hmemF _).mpr ⟨h3, h1⟩
    rw [Finset.card_eq_zero.mp h0] at h4
    exact Finset.notMem_empty _ h4
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hFne
  have hword : PeriodicTrace.contactWord v L z =
      List.ofFn fun i : Fin F.card => faces v (z (F.orderEmbOfFin rfl i)) := by
    rw [PeriodicTrace.contactWord, dif_pos hfin]
  set t : Fin (n + 1) → ℝ := ⇑(F.orderEmbOfFin hn) with ht
  have hword' : PeriodicTrace.contactWord v L z = List.ofFn fun i => faces v (z (t i)) := by
    rw [hword]
    have key : ∀ (m : ℕ) (h : F.card = m),
        (List.ofFn fun i : Fin F.card => faces v (z (F.orderEmbOfFin rfl i))) =
        List.ofFn (fun i : Fin m => faces v (z (F.orderEmbOfFin h i))) := by
      rintro m rfl
      rfl
    exact key _ hn
  have htm : StrictMono t := (F.orderEmbOfFin hn).strictMono
  have htF (i : Fin (n + 1)) : t i ∈ Ico 0 L ∧ Bent z (t i) :=
    (hmemF _).mp (F.orderEmbOfFin_mem hn i)
  have hsurj (u : ℝ) (hu : u ∈ Ico 0 L) (hb : Bent z u) : ∃ j, t j = u := by
    have h : u ∈ range t := by
      rw [ht, Finset.range_orderEmbOfFin]
      exact (hmemF u).mpr ⟨hu, hb⟩
    exact h
  set σ := finRotate (n + 1) with hσ
  let τ : Fin (n + 1) → ℝ := fun i => t (σ i) + if i = Fin.last n then L else 0
  have hzτ (i : Fin (n + 1)) (a : ℝ) : z (τ i + a) = z (t (σ i) + a) := by
    simp only [τ]
    split_ifs
    · rw [add_right_comm]
      exact hper _
    · rw [add_zero]
  have hσlast : σ (Fin.last n) = 0 := finRotate_last
  have hσlt (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : (σ i).val = i.val + 1 := by
    rw [hσ, finRotate_apply, Fin.val_add_one, if_neg hi]
  have hlt (i : Fin (n + 1)) : t i < τ i := by
    by_cases hi : i = Fin.last n
    · simp only [τ, if_pos hi]
      linarith [(htF i).1.2, (htF (σ i)).1.1]
    · simp only [τ, if_neg hi, add_zero]
      apply htm
      rw [Fin.lt_def, hσlt i hi]
      omega
  have hgap (i : Fin (n + 1)) : ∀ u ∈ Ioo (t i) (τ i), ¬ Bent z u := by
    intro u hu hb
    by_cases hi : i = Fin.last n
    · have hτ : τ i = t 0 + L := by
        simp only [τ, if_pos hi]
        rw [hi, hσlast]
      rw [hτ] at hu
      by_cases huT : u < L
      · obtain ⟨j, hj⟩ := hsurj u ⟨(htF i).1.1.trans hu.1.le, huT⟩ hb
        rw [← hj, hi] at hu
        exact absurd (htm.lt_iff_lt.mp hu.1) (not_lt.mpr (Fin.le_last j))
      · have h1 := hbper u (-1) hb
        have h2 : u + ((-1 : ℤ) : ℝ) * L = u - L := by
          push_cast
          ring
        rw [h2] at h1
        have h3 : u - L < t 0 := by linarith [hu.2]
        obtain ⟨j, hj⟩ := hsurj (u - L)
          ⟨by linarith [not_lt.mp huT], h3.trans (htF 0).1.2⟩ h1
        rw [← hj] at h3
        exact absurd (htm.lt_iff_lt.mp h3) (not_lt.mpr (Fin.zero_le j))
    · have hτ : τ i = t (σ i) := by simp only [τ, if_neg hi, add_zero]
      rw [hτ] at hu
      obtain ⟨j, hj⟩ := hsurj u ⟨(htF i).1.1.trans hu.1.le, hu.2.trans (htF (σ i)).1.2⟩ hb
      rw [← hj] at hu
      have h1 := Fin.lt_def.mp (htm.lt_iff_lt.mp hu.1)
      have h2 := Fin.lt_def.mp (htm.lt_iff_lt.mp hu.2)
      rw [hσlt i hi] at h2
      omega
  choose p hp hl using fun i => hseg (t i) (τ i) (hlt i) (hgap i)
  have hzend (i : Fin (n + 1)) : z (τ i) = z (t (σ i)) := by simpa using hzτ i 0
  have hstep (i : Fin (n + 1)) : z (t (σ i)) = z (t i) + (τ i - t i) • p i := by
    rw [← hzend, hl i (τ i) (right_mem_Icc.mpr (hlt i).le)]
  have hsum : ∑ i, (τ i - t i) = L := by
    rw [Finset.sum_sub_distrib]
    simp only [τ]
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ t, Finset.sum_ite_eq' Finset.univ (Fin.last n)]
    simp
  refine ⟨n, t, fun i => τ i - t i, p, htF, hsurj, hword', fun i => sub_pos.mpr (hlt i), hp,
    fun i s hs => ?_, fun i s hs => ?_, hstep, hsum⟩
  · rw [hl i (t i + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩, add_sub_cancel_left]
  · have h1 := hzτ i (-s)
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
    rw [← h1, hstep, hl i (τ i - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    module

/-! ### Directions are determined by the word -/

/-- The cyclic chord sum of a word of strata is at least the period of the word. -/
private theorem wordPeriod_le_sum {n : ℕ} (J : Fin n → Finset Face) {x : Fin n → Point}
    (hx : ∀ i, x i ∈ closedStratum v (J i)) :
    wordPeriod v (List.ofFn J) ≤ ∑ i, dist (x (finRotate n i)) (x i) := by
  have key : ∀ (m : ℕ) (h : m = n), wordLengths v m (J ∘ Fin.cast h) = wordLengths v n J := by
    rintro m rfl
    rfl
  have e : (List.ofFn J).get = J ∘ Fin.cast List.length_ofFn := by
    funext i
    rw [List.get_eq_getElem, List.getElem_ofFn]
    rfl
  rw [wordPeriod, e, key]
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨w, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ => dist_nonneg

/-- Two periodic rays of one period whose bend points lie in the same strata have the same leg
directions. -/
private theorem directions_eq {n : ℕ} {J : Fin (n + 1) → Finset Face}
    (hmin : wordPeriod v (List.ofFn J) = L) {x x' p p' : Fin (n + 1) → Point}
    {g g' : Fin (n + 1) → ℝ} (hx : ∀ i, x i ∈ closedStratum v (J i))
    (hx' : ∀ i, x' i ∈ closedStratum v (J i)) (hg : ∀ i, 0 < g i) (hg' : ∀ i, 0 < g' i)
    (hp : ∀ i, ‖p i‖ = 1) (hp' : ∀ i, ‖p' i‖ = 1)
    (hs : ∀ i, x (finRotate _ i) = x i + g i • p i)
    (hs' : ∀ i, x' (finRotate _ i) = x' i + g' i • p' i) (hsum : ∑ i, g i = L)
    (hsum' : ∑ i, g' i = L) : p = p' := by
  set σ := finRotate (n + 1) with hσ
  have hnorm (i : Fin (n + 1)) : ‖g i • p i‖ = g i := by
    rw [norm_smul, hp, mul_one, Real.norm_of_nonneg (hg i).le]
  have hnorm' (i : Fin (n + 1)) : ‖g' i • p' i‖ = g' i := by
    rw [norm_smul, hp', mul_one, Real.norm_of_nonneg (hg' i).le]
  let m : Fin (n + 1) → Point := fun i => (1 / 2 : ℝ) • x i + (1 / 2 : ℝ) • x' i
  have hm (i : Fin (n + 1)) : m i ∈ closedStratum v (J i) :=
    convex_closedStratum v (J i) (hx i) (hx' i) (by norm_num) (by norm_num) (by norm_num)
  have hdist (i : Fin (n + 1)) :
      dist (m (σ i)) (m i) = 1 / 2 * ‖g i • p i + g' i • p' i‖ := by
    have h1 : m (σ i) - m i = (1 / 2 : ℝ) • (g i • p i + g' i • p' i) := by
      simp only [m, hs, hs']
      module
    rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hle (i : Fin (n + 1)) : ‖g i • p i + g' i • p' i‖ ≤ g i + g' i := by
    have h := norm_add_le (g i • p i) (g' i • p' i)
    rwa [hnorm, hnorm'] at h
  have h1 := wordPeriod_le_sum (v := v) J hm
  rw [hmin, ← hσ] at h1
  simp only [hdist, ← Finset.mul_sum] at h1
  have h2 : ∑ i, (g i + g' i - ‖g i • p i + g' i • p' i‖) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hle i))
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum, hsum']
    linarith
  funext i
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (hle i)).mp h2 i
    (Finset.mem_univ i)
  have h4 : ‖g i • p i + g' i • p' i‖ = ‖g i • p i‖ + ‖g' i • p' i‖ := by
    rw [hnorm, hnorm']
    linarith
  have h5 := (sameRay_iff_norm_add.mpr h4).norm_smul_eq
  rw [hnorm, hnorm', smul_smul, smul_smul, mul_comm (g' i)] at h5
  exact smul_right_injective Point (mul_pos (hg i) (hg' i)).ne' h5.symm

/-! ### The image law at a turn -/

/-- The image law at one time. -/
private def LawAt (v : Fin 4 → Point) (y : Path) (t : ℝ) : Prop :=
  ∃ M ∈ contactGroup v (contactFaces v (y t)), ∃ δ : ℝ, 0 < δ ∧
    ∀ s ∈ Ioo (t - δ) t, ∀ u ∈ Ioo t (t + δ), dist (y s) (M (y u)) = u - s

private theorem faces_eq_contactFaces (x : Point) : faces v x = contactFaces v x := by
  ext k
  rw [mem_faces]
  simp [contactFaces]

/-- The products of mirrors of the faces at a point fix the point. -/
private theorem apply_eq_of_mem (hv : AffineIndependent ℝ v) {x : Point}
    {M : Point ≃ᵃⁱ[ℝ] Point} (hM : M ∈ contactGroup v (contactFaces v x)) : M x = x := by
  induction hM using Subgroup.closure_induction with
  | mem M hM =>
    obtain ⟨k, hk, rfl⟩ := hM
    exact faceReflect_apply_of_bary hv (Finset.mem_filter.mp hk).2
  | one => rfl
  | mul a b _ _ ha hb =>
    change a (b x) = x
    rw [hb, ha]
  | inv a _ ha =>
    change a.symm x = x
    conv_lhs => rw [← ha]
    exact a.symm_apply_apply x

/-- The image law at a time is a relation between the two directions at this time. -/
private theorem lawAt_iff (hv : AffineIndependent ℝ v) {t δ : ℝ} {a b : Point} (hδ : 0 < δ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hpre : ∀ s ∈ Icc 0 δ, y (t - s) = y t - s • a)
    (hpost : ∀ s ∈ Icc 0 δ, y (t + s) = y t + s • b) :
    LawAt v y t ↔
      ∃ M ∈ contactGroup v (contactFaces v (y t)), M.linearIsometryEquiv b = a := by
  have hmot {M : Point ≃ᵃⁱ[ℝ] Point} (hM : M ∈ contactGroup v (contactFaces v (y t)))
      (s : ℝ) : M (y t + s • b) = y t + s • M.linearIsometryEquiv b := by
    rw [add_comm, ← vadd_eq_add, M.map_vadd, apply_eq_of_mem hv hM, map_smul, vadd_eq_add,
      add_comm]
  constructor
  · rintro ⟨M, hM, ε, hε, h⟩
    refine ⟨M, hM, ?_⟩
    obtain ⟨d, hd, hdδ, hdε⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ d < ε :=
      ⟨min δ (ε / 2), lt_min hδ (by linarith), min_le_left _ _,
        (min_le_right _ _).trans_lt (by linarith)⟩
    have h1 := h (t - d) ⟨by linarith, by linarith⟩ (t + d) ⟨by linarith, by linarith⟩
    rw [hpre d ⟨hd.le, hdδ⟩, hpost d ⟨hd.le, hdδ⟩, hmot hM, dist_eq_norm,
      show y t - d • a - (y t + d • M.linearIsometryEquiv b) =
        -(d • (a + M.linearIsometryEquiv b)) by module, norm_neg, norm_smul,
      Real.norm_of_nonneg hd.le, show t + d - (t - d) = d * 2 by ring] at h1
    have h2 : ‖a + M.linearIsometryEquiv b‖ = 2 := mul_left_cancel₀ hd.ne' h1
    have h3 : ‖M.linearIsometryEquiv b‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hb]
    have h4 : ‖a + M.linearIsometryEquiv b‖ = ‖a‖ + ‖M.linearIsometryEquiv b‖ := by
      rw [h2, ha, h3]
      norm_num
    have h5 := (sameRay_iff_norm_add.mpr h4).norm_smul_eq
    rw [ha, h3, one_smul, one_smul] at h5
    exact h5
  · rintro ⟨M, hM, hMb⟩
    refine ⟨M, hM, δ, hδ, fun s hs u hu => ?_⟩
    have h1 := hpre (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 := hpost (u - t) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [sub_sub_cancel] at h1
    rw [add_sub_cancel] at h2
    rw [h1, h2, hmot hM, hMb, dist_eq_norm,
      show y t - (t - s) • a - (y t + (u - t) • a) = -((u - s) • a) by module, norm_neg,
      norm_smul, ha, mul_one, Real.norm_of_nonneg (by linarith [hs.2, hu.1])]

/-- A turn that conserves the tangential direction on one face, and runs along it on one side,
is no turn. -/
private theorem eq_of_parallel {x a b : Point} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hcons : ∀ w ∈ tangent v x, ⟪w, a⟫ = ⟪w, b⟫) (hcard : (faces v x).card ≤ 1)
    (hpar : ∀ k ∈ faces v x, ⟪grad v k, a⟫ = 0) : a = b := by
  have key : a - b ∈ tangent v x → a = b := fun h => by
    have h1 := hcons _ h
    rw [← sub_eq_zero, ← inner_sub_right] at h1
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h1)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · refine key fun k hk => ?_
    rw [Finset.card_eq_zero.mp h0] at hk
    exact absurd hk (Finset.notMem_empty k)
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
  have htan (w : Point) (hw : ⟪grad v k, w⟫ = 0) : w ∈ tangent v x := fun j hj => by
    rw [hk, Finset.mem_singleton] at hj
    rwa [hj]
  have hmem : a - b ∈ (ℝ ∙ grad v k) := by
    rw [← Submodule.orthogonal_orthogonal (ℝ ∙ grad v k)]
    refine (Submodule.mem_orthogonal _ _).mpr fun w hw => ?_
    rw [inner_sub_right, hcons w (htan w
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw)), sub_self]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h2 : ⟪a - b, a⟫ = 0 := by
    rw [← hc, real_inner_smul_left, hpar k (hk ▸ Finset.mem_singleton_self k), mul_zero]
  have h3 : ‖a - b‖ ^ 2 = 0 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, ha, real_inner_comm] at h2
    rw [norm_sub_sq_real, ha, hb]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3))

/-- Off the edges a turn obeys the image law: it is straight or a mirror reflection. -/
private theorem exists_mirror_of_card_le_one {x a b : Point} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hcons : ∀ w ∈ tangent v x, ⟪w, a⟫ = ⟪w, b⟫) (hcard : (contactFaces v x).card ≤ 1) :
    ∃ M ∈ contactGroup v (contactFaces v x), M.linearIsometryEquiv b = a := by
  by_cases hab : a = b
  · exact ⟨1, one_mem _, hab ▸ rfl⟩
  have hfc := faces_eq_contactFaces (v := v) x
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [← hfc, Finset.card_eq_zero] at h0
    refine absurd (eq_of_parallel ha hb hcons (by simp [h0]) fun k hk => ?_) hab
    rw [h0] at hk
    exact absurd hk (Finset.notMem_empty k)
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
  refine ⟨faceReflect v k, Subgroup.subset_closure ⟨k, by simp [hk], rfl⟩, ?_⟩
  have htan (w : Point) (hw : ⟪grad v k, w⟫ = 0) : w ∈ tangent v x := fun j hj => by
    rw [hfc, hk, Finset.mem_singleton] at hj
    rwa [hj]
  have hmem : b - a ∈ (ℝ ∙ grad v k) := by
    rw [← Submodule.orthogonal_orthogonal (ℝ ∙ grad v k)]
    refine (Submodule.mem_orthogonal _ _).mpr fun w hw => ?_
    rw [inner_sub_right, hcons w (htan w
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw)), sub_self]
  have hspan : (ℝ ∙ (b - a)) = ℝ ∙ grad v k := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc0 : c ≠ 0 := fun h => by
      rw [h, zero_smul] at hc
      exact hab (sub_eq_zero.mp hc.symm).symm
    rw [← hc]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0) _
  have h2 := Submodule.reflection_sub (v := b) (w := a) (by rw [ha, hb])
  have h3 : (ℝ ∙ (b - a))ᗮ = (facePlane v k).direction := by
    rw [hspan, facePlane, AffineSubspace.direction_mk']
  simp only [h3] at h2
  exact h2

/-- A ray that goes straight through a time does not bend there. -/
private theorem not_bent_of_germ {c δ : ℝ} {a : Point} (hδ : 0 < δ)
    (hpre : ∀ s ∈ Icc 0 δ, z (c - s) = z c - s • a)
    (hpost : ∀ s ∈ Icc 0 δ, z (c + s) = z c + s • a) : ¬ Bent z c := by
  intro hb
  refine hb ⟨z c - c • a, a, ?_⟩
  filter_upwards [Icc_mem_nhds (by linarith : c - δ < c) (by linarith : c < c + δ)] with s hs
  rcases le_total c s with h | h
  · have h1 := hpost (s - c) ⟨by linarith, by linarith [hs.2]⟩
    rw [add_sub_cancel] at h1
    rw [h1]
    module
  · have h1 := hpre (c - s) ⟨by linarith, by linarith [hs.1]⟩
    rw [sub_sub_cancel] at h1
    rw [h1]
    module

/-! ### Passage to the limit -/

/-- **Openness of the image law away from the vertices.** Let a periodic ray with period at most
the first active time satisfy the image law and visit no vertex. Then all nearby rays of this
period satisfy the image law. -/
theorem eventually_followsImageLaw_of_no_vertex (hv : AffineIndependent ℝ v) (hs : WaveShape v)
    (hL : 0 < L) (hle : (L : WithTop ℝ) ≤ firstActive v)
    (hlaw : FollowsImageLaw v y) (hnov : ∀ t, (contactFaces v (y t)).card ≤ 2) :
    ∀ᶠ y' in 𝓝 y, PeriodicRay v L y' → FollowsImageLaw v y' := by
  classical
  by_contra hcon
  obtain ⟨z, hz, hbad⟩ := exists_seq_forall_of_frequently
    (p := fun y' => PeriodicRay v L y' ∧ ¬ FollowsImageLaw v y')
    (l := 𝓝 y) ((not_eventually.mp hcon).mono fun _ h => Classical.not_imp.mp h)
  -- a turn that violates the law, in the legs of each ray
  have hdata (m : ℕ) : ∃ (n : ℕ) (t g : Fin (n + 1) → ℝ) (p : Fin (n + 1) → Point)
      (i : Fin (n + 1)),
      (∀ i, t i ∈ Ico 0 L ∧ Bent (z m) (t i)) ∧
      PeriodicTrace.contactWord v L (z m) = List.ofFn (fun i => faces v (z m (t i))) ∧
      (∀ i, 0 < g i) ∧ (∀ i, ‖p i‖ = 1) ∧
      (∀ i, ∀ s ∈ Icc 0 (g i), z m (t i + s) = z m (t i) + s • p i) ∧
      (∀ i, ∀ s ∈ Icc 0 (g i),
        z m (t (finRotate _ i) - s) = z m (t (finRotate _ i)) - s • p i) ∧
      (∀ i, z m (t (finRotate _ i)) = z m (t i) + g i • p i) ∧ ∑ i, g i = L ∧
      ¬ LawAt v (z m) (t i) := by
    obtain ⟨hray, hnot⟩ := hbad m
    obtain ⟨c, hc⟩ : ∃ c, ¬ LawAt v (z m) c := not_forall.mp hnot
    have hbent : Bent (z m) c := by
      rintro ⟨x, u, hxu⟩
      obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp hxu
      have hval (s : ℝ) (hs : |s| < r) : z m (c + s) = z m c + s • u := by
        have h1 := hsub (y := c + s) (by rwa [Real.dist_eq, add_sub_cancel_left])
        have h2 := hsub (y := c) (by rwa [dist_self])
        rw [h1, h2]
        module
      refine hc ⟨1, one_mem _, r / 2, by positivity, fun s hs u' hu' => ?_⟩
      have hu1 : ‖u‖ = 1 := by
        obtain ⟨Γ, hΓ, _, hsp⟩ := hray
        have hfree : ∀ t ∈ Ioo (c - r / 2) (c + r / 2), ¬ Bent (fun q => space (Γ q)) t := by
          intro t ht hb
          refine hb ⟨x, u, ?_⟩
          have h1 : ∀ᶠ q in 𝓝 t, q ∈ Ioo (c - r) (c + r) :=
            Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
          filter_upwards [h1] with q hq
          rw [hsp]
          refine hsub ?_
          rw [Real.dist_eq]
          exact abs_lt.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
        obtain ⟨w, hw, hline⟩ := exists_unit_segment hΓ
          (s := c - r / 2) (r := c + r / 2) (by linarith) hfree
        have h1 := hline (c + r / 2) ⟨by linarith, le_rfl⟩
        rw [hsp, hsp, show c + r / 2 - (c - r / 2) = r by ring] at h1
        have h2 := hval (r / 2) (by rw [abs_of_pos (by positivity)]; linarith)
        have h3 := hval (-(r / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
        rw [← sub_eq_add_neg] at h3
        rw [h2, h3] at h1
        have h4 : r • u = r • w := by linear_combination (norm := module) h1
        rw [smul_right_injective Point hr.ne' h4]
        exact hw
      have h1 := hval (s - c) (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have h2 := hval (u' - c) (abs_lt.mpr ⟨by linarith [hu'.1], by linarith [hu'.2]⟩)
      rw [add_sub_cancel] at h1 h2
      change dist (z m s) (z m u') = u' - s
      rw [h1, h2, dist_eq_norm,
        show z m c + (s - c) • u - (z m c + (u' - c) • u) = -((u' - s) • u) by module,
        norm_neg, norm_smul, hu1, mul_one, Real.norm_of_nonneg (by linarith [hs.2, hu'.1])]
    obtain ⟨n, t, g, p, htF, hsurj, hword, hg, hp, hpost, hpre, hstep, hsum⟩ :=
      exists_legs hL hray ⟨c, hbent⟩
    obtain ⟨c', hc', he⟩ : ∃ c' ∈ Ico 0 L, ∃ k : ℤ, c' = c + k * L := by
      have h3 := toIcoMod_mem_Ico hL 0 c
      rw [zero_add] at h3
      refine ⟨_, h3, -toIcoDiv hL 0 c, ?_⟩
      rw [toIcoMod, zsmul_eq_mul]
      push_cast
      ring
    obtain ⟨k, rfl⟩ := he
    obtain ⟨i, hi⟩ := hsurj _ hc' (bent_add_period hray hbent)
    refine ⟨n, t, g, p, i, htF, hword, hg, hp, hpost, hpre, hstep, hsum, fun h => hc ?_⟩
    have hper := (PeriodicRay.periodic hray).int_mul k
    obtain ⟨M, hM, δ, hδ, hlawM⟩ := h
    rw [hi, hper c] at hM
    refine ⟨M, hM, δ, hδ, fun s hs u hu => ?_⟩
    have h1 := hlawM (s + k * L) (by rw [hi]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (u + k * L) (by rw [hi]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    rw [hper s, hper u] at h1
    rw [h1]
    ring
  choose n t g p i htF hword hg hp hpost hpre hstep hsum hnl using hdata
  -- finitely many words
  obtain ⟨N, hN⟩ := exists_bend_bound v L
  have hlen (m : ℕ) : (PeriodicTrace.contactWord v L (z m)).length ≤ N := by
    have hfin := finite_bendTimes (hbad m).1
    obtain ⟨Γ, hΓ, _, hsp⟩ := (hbad m).1
    have e : (fun s => space (Γ s)) = z m := funext hsp
    rw [PeriodicTrace.contactWord, dif_pos hfin, List.length_ofFn]
    refine hN Γ hΓ _ fun u hu => ?_
    rw [e]
    have h := (Set.Finite.mem_toFinset hfin).mp hu
    exact ⟨h.1, h.2⟩
  let key : ℕ → List (Finset Face) × ℕ := fun m => (PeriodicTrace.contactWord v L (z m), (i m).val)
  have hkey : ∃ q, ∃ᶠ m in atTop, key m = q := by
    have hfin : (range key).Finite := by
      refine ((finite_boundedWords (Finset Face) N).prod (finite_Iio (N + 1))).subset ?_
      rintro _ ⟨m, rfl⟩
      refine ⟨hlen m, ?_⟩
      have h1 := hlen m
      rw [hword, List.length_ofFn] at h1
      exact lt_of_lt_of_le (i m).isLt (by omega)
    by_contra! h
    have h1 : ∀ᶠ m in atTop, ∀ q ∈ range key, key m ≠ q :=
      hfin.eventually_all.mpr fun q _ => h q
    obtain ⟨m, hm⟩ := h1.exists
    exact hm (key m) ⟨m, rfl⟩ rfl
  obtain ⟨⟨w, j⟩, hq⟩ := hkey
  obtain ⟨φ, hφ, hφq⟩ := extraction_of_frequently_atTop hq
  -- the data of the common word
  have hn (m : ℕ) : n (φ m) = n (φ 0) := by
    have h1 := congrArg (fun q => q.1.length) ((hφq m).trans (hφq 0).symm)
    simp only [key, hword, List.length_ofFn] at h1
    omega
  obtain ⟨d, hd⟩ : ∃ d, d = n (φ 0) := ⟨_, rfl⟩
  have hdata' (m : ℕ) : ∃ (t g : Fin (d + 1) → ℝ) (p : Fin (d + 1) → Point) (i : Fin (d + 1)),
      i.val = j ∧ (List.ofFn fun a => faces v (z (φ m) (t a))) = w ∧
      (∀ i, t i ∈ Ico 0 L ∧ Bent (z (φ m)) (t i)) ∧ (∀ i, 0 < g i) ∧ (∀ i, ‖p i‖ = 1) ∧
      (∀ i, ∀ s ∈ Icc 0 (g i), z (φ m) (t i + s) = z (φ m) (t i) + s • p i) ∧
      (∀ i, ∀ s ∈ Icc 0 (g i),
        z (φ m) (t (finRotate _ i) - s) = z (φ m) (t (finRotate _ i)) - s • p i) ∧
      (∀ i, z (φ m) (t (finRotate _ i)) = z (φ m) (t i) + g i • p i) ∧ ∑ i, g i = L ∧
      ¬ LawAt v (z (φ m)) (t i) := by
    have h1 := congrArg Prod.fst (hφq m)
    have h2 := congrArg Prod.snd (hφq m)
    simp only [key] at h1 h2
    rw [hword] at h1
    have h3 : d = n (φ m) := hd.trans (hn m).symm
    subst h3
    exact ⟨t (φ m), g (φ m), p (φ m), i (φ m), h2, h1, htF _, hg _, hp _,
      hpost _, hpre _, hstep _, hsum _, hnl _⟩
  choose T G P I hI hW hT hG hP hPost hPre hStep hSum hNL using hdata'
  have hI0 (m : ℕ) : I m = I 0 := Fin.ext ((hI m).trans (hI 0).symm)
  have hJ (m : ℕ) (a : Fin (d + 1)) : faces v (z (φ m) (T m a)) = faces v (z (φ 0) (T 0 a)) :=
    congrFun (List.ofFn_injective ((hW m).trans (hW 0).symm)) a
  set J : Fin (d + 1) → Finset Face := fun a => faces v (z (φ 0) (T 0 a)) with hJdef
  have hstratum (m : ℕ) (a : Fin (d + 1)) : z (φ m) (T m a) ∈ closedStratum v (J a) := by
    refine ⟨PeriodicRay.inside (hbad _).1 _, fun k hk => ?_⟩
    rw [hJdef] at hk
    dsimp only at hk
    rw [← hJ m] at hk
    exact mem_faces.mp hk
  have hmin : wordPeriod v (List.ofFn J) = L := by
    have h1 := wordPeriod_contactWord hL (hbad (φ 0)).1
    have h2 : PeriodicTrace.contactWord v L (z (φ 0)) = List.ofFn J := by
      rw [hword]
      have h3 := congrArg Prod.fst (hφq 0)
      simp only [key] at h3
      rw [← hword, h3]
      exact (hW 0).symm
    rwa [h2] at h1
  have hPP (m : ℕ) : P m = P 0 :=
    directions_eq (v := v) hmin (x := fun a => z (φ m) (T m a))
      (x' := fun a => z (φ 0) (T 0 a)) (hstratum m) (hstratum 0) (hG m) (hG 0) (hP m) (hP 0)
      (hStep m) (hStep 0) (hSum m) (hSum 0)
  set σ := finRotate (d + 1) with hσ
  set i₀ := I 0 with hi₀
  set i₁ := σ.symm i₀ with hi₁
  have hσi₁ : σ i₁ = i₀ := σ.apply_symm_apply i₀
  set a := P 0 i₁ with ha
  set b := P 0 i₀ with hb
  -- the limit of the turn
  have hGle (m : ℕ) (q : Fin (d + 1)) : G m q ∈ Icc 0 L :=
    ⟨(hG m q).le, hSum m ▸ Finset.single_le_sum (fun a _ => (hG m a).le) (Finset.mem_univ q)⟩
  obtain ⟨⟨c, γ₀, γ₁⟩, -, ψ, hψ, hlim⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := L)).prod
      ((isCompact_Icc (a := (0 : ℝ)) (b := L)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := L)))).tendsto_subseq
      (x := fun m => (T m i₀, G m i₀, G m i₁)) fun m =>
        ⟨Ico_subset_Icc_self (hT m i₀).1, hGle m i₀, hGle m i₁⟩
  have hc : Tendsto (fun m => T (ψ m) i₀) atTop (𝓝 c) := hlim.fst_nhds
  have hγ₀ : Tendsto (fun m => G (ψ m) i₀) atTop (𝓝 γ₀) := hlim.snd_nhds.fst_nhds
  have hγ₁ : Tendsto (fun m => G (ψ m) i₁) atTop (𝓝 γ₁) := hlim.snd_nhds.snd_nhds
  have hzψ : Tendsto (fun m => z (φ (ψ m))) atTop (𝓝 y) :=
    hz.comp (hφ.comp hψ).tendsto_atTop
  have heval {s : ℕ → ℝ} {s₀ : ℝ} (h : Tendsto s atTop (𝓝 s₀)) :
      Tendsto (fun m => z (φ (ψ m)) (s m)) atTop (𝓝 (y s₀)) :=
    (continuous_eval.tendsto (y, s₀)).comp (hzψ.prodMk_nhds h)
  have hx : Tendsto (fun m => z (φ (ψ m)) (T (ψ m) i₀)) atTop (𝓝 (y c)) := heval hc
  have hbary (k : Face) : Continuous (bary v k) := by
    unfold bary
    fun_prop
  have hcontact : J i₀ ⊆ contactFaces v (y c) := by
    intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
    refine tendsto_nhds_unique ((hbary k).continuousAt.tendsto.comp hx)
      (tendsto_const_nhds.congr fun m => ?_)
    exact ((hstratum (ψ m) i₀).2 k hk).symm
  -- the turn lies on an edge
  have hturn (m : ℕ) : (∀ s ∈ Icc 0 (G m i₁), z (φ m) (T m i₀ - s) =
      z (φ m) (T m i₀) - s • a) ∧ (∀ s ∈ Icc 0 (G m i₀), z (φ m) (T m i₀ + s) =
      z (φ m) (T m i₀) + s • b) := by
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have h1 := hPre m i₁ s hs
      rwa [hσi₁, hPP] at h1
    · rw [hPost m i₀ s hs, hPP]
  have hcons (m : ℕ) (w' : Point) (hw : w' ∈ tangent v (z (φ m) (T m i₀))) :
      ⟪w', a⟫ = ⟪w', b⟫ := by
    refine inner_eq_of_germ (hbad _).1 (δ := min (G m i₁) (G m i₀))
      (lt_min (hG m i₁) (hG m i₀)) (fun s hs => ?_) (fun s hs => ?_) hw
    · exact (hturn m).1 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    · exact (hturn m).2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  have haunit : ‖a‖ = 1 := hP 0 i₁
  have hbunit : ‖b‖ = 1 := hP 0 i₀
  have hnoM (m : ℕ) : ¬ ∃ M ∈ contactGroup v (contactFaces v (z (φ m) (T m i₀))),
      M.linearIsometryEquiv b = a := by
    intro h
    have h1 := hNL m
    rw [hI0 m] at h1
    refine h1 ((lawAt_iff hv (δ := min (G m i₁) (G m i₀)) (lt_min (hG m i₁) (hG m i₀)) haunit
      hbunit (fun s hs => ?_) (fun s hs => ?_)).mpr h)
    · exact (hturn m).1 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    · exact (hturn m).2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  have hfc (m : ℕ) : contactFaces v (z (φ m) (T m i₀)) = J i₀ := by
    rw [← faces_eq_contactFaces]
    exact hJ m i₀
  have hcard2 : (J i₀).card = 2 := by
    have h1 : ¬ (J i₀).card ≤ 1 := fun h => by
      rw [← hfc 0] at h
      exact hnoM 0 (exists_mirror_of_card_le_one haunit hbunit (hcons 0) h)
    have h2 := (Finset.card_le_card hcontact).trans (hnov c)
    omega
  have hJy : contactFaces v (y c) = J i₀ :=
    (Finset.eq_of_subset_of_card_le hcontact (by rw [hcard2]; exact hnov c)).symm
  -- the legs next to the turn do not collapse
  have hlong (q : Fin (d + 1)) (hq : q = i₀ ∨ q = i₁)
      (hG0 : Tendsto (fun m => G (ψ m) q) atTop (𝓝 0)) : False := by
    -- the other end of the leg has its contacts in the limit
    have hother : ∀ k ∈ J (if q = i₀ then σ q else q), k ∈ J i₀ := by
      intro k hk
      rw [← hJy]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
      have h1 : Tendsto (fun m => z (φ (ψ m)) (T (ψ m) (if q = i₀ then σ q else q))) atTop
          (𝓝 (y c)) := by
        have h2 := hG0.smul_const (P 0 q)
        rw [zero_smul] at h2
        split_ifs with h
        · have h3 := hx.add h2
          rw [add_zero] at h3
          refine h3.congr fun m => ?_
          have h4 := hStep (ψ m) q
          rw [hPP, h] at h4
          rw [h]
          exact h4.symm
        · have h5 : q = i₁ := hq.resolve_left h
          have h3 := hx.sub h2
          rw [sub_zero] at h3
          refine h3.congr fun m => ?_
          have h4 := hStep (ψ m) q
          rw [hPP, h5, hσi₁] at h4
          rw [h5]
          rw [h4, add_sub_cancel_right]
      refine tendsto_nhds_unique ((hbary k).continuousAt.tendsto.comp h1)
        (tendsto_const_nhds.congr fun m => ?_)
      exact ((hstratum (ψ m) _).2 k hk).symm
    set o := if q = i₀ then σ q else q with ho
    set e := P 0 q with he
    have heu : ‖e‖ = 1 := hP 0 q
    -- the leg joins the turn to the other end
    have hleg : ∀ k ∈ J o, ⟪grad v k, e⟫ = 0 ∧
        ∀ s ∈ Icc 0 (G 0 q), bary v k (z (φ 0) (T 0 q + s)) = 0 := by
      intro k hk
      have hends : bary v k (z (φ 0) (T 0 q)) = 0 ∧ bary v k (z (φ 0) (T 0 (σ q))) = 0 := by
        have hk0 := hother k hk
        by_cases h : q = i₀
        · rw [ho, if_pos h] at hk
          refine ⟨?_, (hstratum 0 _).2 k hk⟩
          rw [h]
          exact (hstratum 0 _).2 k hk0
        · have h5 : q = i₁ := hq.resolve_left h
          rw [ho, if_neg h] at hk
          refine ⟨(hstratum 0 _).2 k hk, ?_⟩
          rw [h5, hσi₁]
          exact (hstratum 0 _).2 k hk0
      have h1 := bary_sub v k (z (φ 0) (T 0 (σ q))) (z (φ 0) (T 0 q))
      rw [hends.1, hends.2, sub_self, hStep 0 q, add_sub_cancel_left,
        real_inner_smul_right] at h1
      have h2 := (mul_eq_zero.mp h1.symm).resolve_left (hG 0 q).ne'
      refine ⟨h2, fun s hs => ?_⟩
      have h3 := bary_sub v k (z (φ 0) (T 0 q + s)) (z (φ 0) (T 0 q))
      rwa [hPost 0 q s hs, add_sub_cancel_left, real_inner_smul_right, ← he, h2, mul_zero,
        hends.1, sub_zero, ← hPost 0 q s hs] at h3
    have hsubset : J o ⊆ J i₀ := fun k hk => hother k hk
    have hcardo : (J o).card ≤ 1 := by
      by_contra hc2
      have hJo : J o = J i₀ := Finset.eq_of_subset_of_card_le hsubset (by omega)
      obtain ⟨s, hs1, hs2⟩ := offEdges_of_periodicRay hv hs hL hle (hbad (φ 0)).1
        (T 0 q) (T 0 q + G 0 q) (by linarith [hG 0 q])
      have h1 : J i₀ ⊆ contactFaces v (z (φ 0) s) := by
        intro k hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
        have h2 := (hleg k (hJo ▸ hk)).2 (s - T 0 q)
          ⟨by linarith [hs1.1], by linarith [hs1.2]⟩
        rwa [add_sub_cancel] at h2
      have h3 := Finset.card_le_card h1
      omega
    -- the turn at the other end is no turn
    have hfco : faces v (z (φ 0) (T 0 o)) = J o := hJ 0 o
    set r := σ.symm o with hr
    have hσr : σ r = o := σ.apply_symm_apply o
    have hin (s : ℝ) (hs : s ∈ Icc 0 (min (G 0 r) (G 0 o))) :
        z (φ 0) (T 0 o - s) = z (φ 0) (T 0 o) - s • P 0 r := by
      have h1 := hPre 0 r s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
      rwa [hσr] at h1
    have hout (s : ℝ) (hs : s ∈ Icc 0 (min (G 0 r) (G 0 o))) :
        z (φ 0) (T 0 o + s) = z (φ 0) (T 0 o) + s • P 0 o :=
      hPost 0 o s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
    have hδ : 0 < min (G 0 r) (G 0 o) := lt_min (hG 0 r) (hG 0 o)
    have hcons' (w' : Point) (hw : w' ∈ tangent v (z (φ 0) (T 0 o))) :
        ⟪w', P 0 r⟫ = ⟪w', P 0 o⟫ := inner_eq_of_germ (hbad _).1 hδ hin hout hw
    have hcard' : (faces v (z (φ 0) (T 0 o))).card ≤ 1 := hfco ▸ hcardo
    have hpar : ∀ k ∈ faces v (z (φ 0) (T 0 o)), ⟪grad v k, e⟫ = 0 := fun k hk =>
      (hleg k (hfco ▸ hk)).1
    have hsame : P 0 r = P 0 o := by
      by_cases h : q = i₀
      · have h1 : r = q := by
          rw [hr, ho, if_pos h, σ.symm_apply_apply]
        refine eq_of_parallel (hP 0 r) (hP 0 o) hcons' hcard' fun k hk => ?_
        rw [h1]
        exact hpar k hk
      · have h1 : o = q := by rw [ho, if_neg h]
        refine (eq_of_parallel (hP 0 o) (hP 0 r) (fun w' hw => (hcons' w' hw).symm) hcard'
          fun k hk => ?_).symm
        rw [h1]
        exact hpar k hk
    exact not_bent_of_germ hδ hin (hsame ▸ hout) (hT 0 o).2
  have hγ (q : Fin (d + 1)) (hq : q = i₀ ∨ q = i₁) (γ : ℝ)
      (h : Tendsto (fun m => G (ψ m) q) atTop (𝓝 γ)) : 0 < γ := by
    have h0 : 0 ≤ γ := ge_of_tendsto' h fun m => (hG _ _).le
    exact h0.lt_of_ne fun h1 => hlong q hq (h1 ▸ h)
  have hγ₀pos := hγ i₀ (Or.inl rfl) γ₀ hγ₀
  have hγ₁pos := hγ i₁ (Or.inr rfl) γ₁ hγ₁
  obtain ⟨δ, hδ, hδ₀, hδ₁⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < γ₀ ∧ δ < γ₁ := by
    obtain ⟨δ, h1, h2⟩ := exists_between (lt_min hγ₀pos hγ₁pos)
    exact ⟨δ, h1, h2.trans_le (min_le_left _ _), h2.trans_le (min_le_right _ _)⟩
  have hypost (s : ℝ) (hs : s ∈ Icc 0 δ) : y (c + s) = y c + s • b := by
    refine tendsto_nhds_unique (heval (hc.add_const s))
      ((hx.add_const (s • b)).congr' ?_)
    filter_upwards [hγ₀.eventually_const_lt hδ₀] with m hm
    exact ((hturn (ψ m)).2 s ⟨hs.1, hs.2.trans hm.le⟩).symm
  have hypre (s : ℝ) (hs : s ∈ Icc 0 δ) : y (c - s) = y c - s • a := by
    refine tendsto_nhds_unique (heval (hc.sub_const s))
      ((hx.sub_const (s • a)).congr' ?_)
    filter_upwards [hγ₁.eventually_const_lt hδ₁] with m hm
    exact ((hturn (ψ m)).1 s ⟨hs.1, hs.2.trans hm.le⟩).symm
  have h := (lawAt_iff hv hδ haunit hbunit hypre hypost).mp (hlaw c)
  rw [hJy, ← hfc 0] at h
  exact hnoM 0 h

/-- The image law is open in silent carriers as soon as it is open at the rays that visit a
vertex. -/
theorem imageLawOpen_of_vertex_rays
    (h : ∀ v L K, SilentCarrier v L K → ∀ y ∈ K, FollowsImageLaw v y →
      (∃ t, 3 ≤ (contactFaces v (y t)).card) →
      ∀ᶠ y' in 𝓝 y, y' ∈ K → FollowsImageLaw v y') : ImageLawOpen := by
  intro v L K hK y hy hlaw
  by_cases hvx : ∃ t, 3 ≤ (contactFaces v (y t)).card
  · exact h v L K hK y hy hlaw hvx
  have hnov (t : ℝ) : (contactFaces v (y t)).card ≤ 2 := by
    have h1 := not_exists.mp hvx t
    omega
  filter_upwards [eventually_followsImageLaw_of_no_vertex hK.independent hK.shape hK.pos hK.le
    hlaw hnov] with y' h1 hy'
  exact h1 (carrier_subset hK.carrier hy')

end HearingTetrahedra.Wave.ImageEvaluation
