import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPolygon

/-!
# Contact words of periodic rays and isolation of periods

The contact word of a periodic ray lists the exact contact strata at its bend times in one
period. Its length is bounded on bounded period intervals, and the contact points minimize the
cyclic chord sum over the product of the closed strata, so the word determines the period.
Hence the periods of periodic rays are isolated.
-/

noncomputable section

namespace HearingTetrahedra.Wave.PeriodicTrace

open Filter Set
open TetraGram hiding volume
open FourFacePaths CompressedRays OrbitCover
open scoped Topology RealInnerProductSpace ContDiff BigOperators

variable {v : Tet} {Γ : ℝ → Phase v}

/-- The bend times of a path in one period. -/
def bendTimes (y : Path) (T : ℝ) : Set ℝ := {t | t ∈ Ico 0 T ∧ Bent y t}

/-- A periodic ray has finitely many bend times in a period. -/
theorem finite_bendTimes {T : ℝ} {y : Path} (hy : PeriodicRay v T y) :
    (bendTimes y T).Finite := by
  obtain ⟨Γ, hΓ, _, hs⟩ := hy
  have e : (fun s => space (Γ s)) = y := funext hs
  obtain ⟨N, hN⟩ := exists_bend_bound v T
  by_contra h
  obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq h (N + 1)
  have h1 := hN Γ hΓ S fun t ht => by
    rw [e]
    exact hS ht
  omega

/-- The exact contact strata at the bend times of one period, in time order. -/
def contactWord (v : Tet) (T : ℝ) (y : Path) : List (Finset Face) := by
  classical
  exact if h : (bendTimes y T).Finite then
    List.ofFn fun i : Fin h.toFinset.card => faces v (y (h.toFinset.orderEmbOfFin rfl i))
  else []

/-- The cyclic chord sums of position tuples in the closed strata of a word. -/
def wordLengths (v : Tet) (n : ℕ) (J : Fin n → Finset Face) : Set ℝ :=
  {r | ∃ x : Fin n → Point, (∀ i, x i ∈ closedStratum v (J i)) ∧
    r = ∑ i, dist (x (finRotate n i)) (x i)}

/-- The period assigned to a word: the infimum of its cyclic chord sums. -/
def wordPeriod (v : Tet) (w : List (Finset Face)) : ℝ := sInf (wordLengths v w.length w.get)

private theorem wordPeriod_ofFn (v : Tet) {n : ℕ} (J : Fin n → Finset Face) :
    wordPeriod v (List.ofFn J) = sInf (wordLengths v n J) := by
  have key : ∀ (m : ℕ) (h : m = n), wordLengths v m (J ∘ Fin.cast h) = wordLengths v n J := by
    rintro m rfl
    rfl
  have e : (List.ofFn J).get = J ∘ Fin.cast List.length_ofFn := by
    funext i
    rw [List.get_eq_getElem, List.getElem_ofFn]
    rfl
  rw [wordPeriod, e, key]

/-- Near any time, the position of a ray in a direction tangent to the current stratum is a
uniform motion. -/
theorem eventually_tangential_motion (hΓ : Normalized v Γ) (c : ℝ) {w : Point}
    (hw : w ∈ tangent v (space (Γ c))) :
    ∃ α : ℝ, ∀ᶠ t in 𝓝 c, ⟪w, space (Γ t)⟫ = ⟪w, space (Γ c)⟫ + (t - c) * α := by
  set J := faces v (space (Γ c)) with hJ
  have hin : Inside v (space (Γ c)) := by
    rw [← lift_space]
    exact (lift (Γ c)).property.1
  have hoff : space (Γ c) ∈ offFaces v J := fun k hk =>
    lt_of_le_of_ne (hin k) fun h => hk (mem_faces.mpr h.symm)
  have hwo : w ∈ (gradSpan v J)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨k, hk, rfl⟩ := hx
        exact hw k hk
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  have hc : Continuous fun u => space (Γ u) := continuous_space.comp (continuous_ray hΓ)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ((isOpen_offFaces (v := v) J).preimage hc) c hoff
  have hW : ∀ t ∈ Icc (c - r / 2) (c + r / 2), space (Γ t) ∈ offFaces v J := by
    intro t ht
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hmot := tangential_motion hΓ hwo hW
  refine ⟨⟪w, momentum Γ (c - r / 2)⟫, ?_⟩
  filter_upwards [Icc_mem_nhds (by linarith : c - r / 2 < c) (by linarith : c < c + r / 2)]
    with t ht
  have h1 := (hmot t ht).2
  have h2 := (hmot c ⟨by linarith, by linarith⟩).2
  rw [h1, h2]
  ring

/-- The contact word of a periodic ray determines its positive period. -/
theorem wordPeriod_contactWord {T : ℝ} {y : Path} (hT : 0 < T) (hy : PeriodicRay v T y) :
    wordPeriod v (contactWord v T y) = T := by
  classical
  have hfin := finite_bendTimes hy
  have hper := PeriodicRay.periodic hy
  have hin := PeriodicRay.inside hy
  obtain ⟨Γ, hΓ, _, hs⟩ := hy
  have e : (fun s => space (Γ s)) = y := funext hs
  have hbper (t : ℝ) (k : ℤ) (h : Bent y t) : Bent y (t + k * T) := by
    rintro ⟨x, u, hxu⟩
    refine h ⟨x + ((k : ℝ) * T) • u, u, ?_⟩
    have hc : Tendsto (fun s : ℝ => s + k * T) (𝓝 t) (𝓝 (t + k * T)) :=
      (continuous_id.add continuous_const).tendsto t
    filter_upwards [hc.eventually hxu] with s hs'
    rw [← (hper.int_mul k) s, hs', add_smul]
    abel
  have hseg (a b : ℝ) (hab : a < b) (h : ∀ t ∈ Ioo a b, ¬ Bent y t) :
      ∃ p : Point, ‖p‖ = 1 ∧ ∀ t ∈ Icc a b, y t = y a + (t - a) • p := by
    obtain ⟨p, hp, hl⟩ := exists_unit_segment hΓ hab (by rwa [e])
    exact ⟨p, hp, fun t ht => by rw [← hs, ← hs]; exact hl t ht⟩
  set F := hfin.toFinset with hF
  have hmemF (t : ℝ) : t ∈ F ↔ t ∈ Ico 0 T ∧ Bent y t := by
    rw [hF, Set.Finite.mem_toFinset]
    rfl
  have hFne : F.card ≠ 0 := by
    intro h0
    have hno : ∀ t, ¬ Bent y t := by
      intro t ht
      have h1 := hbper t (-toIcoDiv hT 0 t) ht
      have h2 : t + ((-toIcoDiv hT 0 t : ℤ) : ℝ) * T = toIcoMod hT 0 t := by
        rw [toIcoMod, zsmul_eq_mul]
        push_cast
        ring
      rw [h2] at h1
      have h3 := toIcoMod_mem_Ico hT 0 t
      rw [zero_add] at h3
      have h4 := (hmemF _).mpr ⟨h3, h1⟩
      rw [Finset.card_eq_zero.mp h0] at h4
      exact Finset.notMem_empty _ h4
    obtain ⟨p, hp, hl⟩ := hseg 0 T hT fun t _ => hno t
    have h1 := hl T (right_mem_Icc.mpr hT.le)
    have h2 : y T = y 0 := by simpa using hper 0
    rw [h2, sub_zero] at h1
    have h3 : T • p = 0 := left_eq_add.mp h1
    rcases smul_eq_zero.mp h3 with h4 | h4
    · exact hT.ne' h4
    · rw [h4, norm_zero] at hp
      exact zero_ne_one hp
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hFne
  have hword : contactWord v T y =
      List.ofFn fun i : Fin F.card => faces v (y (F.orderEmbOfFin rfl i)) := by
    rw [contactWord, dif_pos hfin]
  set t : Fin (n + 1) → ℝ := ⇑(F.orderEmbOfFin hn) with ht
  have hword' : wordPeriod v (contactWord v T y) =
      sInf (wordLengths v (n + 1) fun i => faces v (y (t i))) := by
    rw [hword, wordPeriod_ofFn]
    have key : ∀ (m : ℕ) (h : F.card = m), wordLengths v F.card
        (fun i => faces v (y (F.orderEmbOfFin rfl i))) =
        wordLengths v m (fun i => faces v (y (F.orderEmbOfFin h i))) := by
      rintro m rfl
      rfl
    rw [key _ hn]
  have htm : StrictMono t := (F.orderEmbOfFin hn).strictMono
  have htF (i : Fin (n + 1)) : t i ∈ Ico 0 T ∧ Bent y (t i) :=
    (hmemF _).mp (F.orderEmbOfFin_mem hn i)
  have hsurj (u : ℝ) (hu : u ∈ Ico 0 T) (hb : Bent y u) : ∃ j, t j = u := by
    have h : u ∈ range t := by
      rw [ht, Finset.range_orderEmbOfFin]
      exact (hmemF u).mpr ⟨hu, hb⟩
    exact h
  set σ := finRotate (n + 1) with hσ
  let τ : Fin (n + 1) → ℝ := fun i => t (σ i) + if i = Fin.last n then T else 0
  have hyτ (i : Fin (n + 1)) (a : ℝ) : y (τ i + a) = y (t (σ i) + a) := by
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
  have hgap (i : Fin (n + 1)) : ∀ u ∈ Ioo (t i) (τ i), ¬ Bent y u := by
    intro u hu hb
    by_cases hi : i = Fin.last n
    · have hτ : τ i = t 0 + T := by
        simp only [τ, if_pos hi]
        rw [hi, hσlast]
      rw [hτ] at hu
      by_cases huT : u < T
      · obtain ⟨j, hj⟩ := hsurj u ⟨(htF i).1.1.trans hu.1.le, huT⟩ hb
        rw [← hj, hi] at hu
        exact absurd (htm.lt_iff_lt.mp hu.1) (not_lt.mpr (Fin.le_last j))
      · have h1 := hbper u (-1) hb
        have h2 : u + ((-1 : ℤ) : ℝ) * T = u - T := by
          push_cast
          ring
        rw [h2] at h1
        have h3 : u - T < t 0 := by linarith [hu.2]
        obtain ⟨j, hj⟩ := hsurj (u - T)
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
  set x : Fin (n + 1) → Point := fun i => y (t i) with hx
  have hstep (i : Fin (n + 1)) : x (σ i) - x i = (τ i - t i) • p i := by
    have h1 := hl i (τ i) (right_mem_Icc.mpr (hlt i).le)
    have h2 := hyτ i 0
    rw [add_zero, add_zero] at h2
    simp only [hx]
    rw [← h2, h1, add_sub_cancel_left]
  have hsum : ∑ i, (τ i - t i) = T := by
    rw [Finset.sum_sub_distrib]
    simp only [τ]
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ t, Finset.sum_ite_eq' Finset.univ (Fin.last n)]
    simp
  have hdist (i : Fin (n + 1)) : dist (x (σ i)) (x i) = τ i - t i := by
    rw [dist_eq_norm, hstep, norm_smul, hp, mul_one, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr (hlt i))]
  have hjump (i : Fin (n + 1)) (w : Point) (hw : w ∈ tangent v (x (σ i))) :
      ⟪w, p i⟫ = ⟪w, p (σ i)⟫ := by
    have hyc : y (τ i) = x (σ i) := by simpa using hyτ i 0
    obtain ⟨α, hα⟩ := eventually_tangential_motion hΓ (τ i) (w := w) (by rwa [hs, hyc])
    simp only [hs] at hα
    obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp hα
    obtain ⟨h, h0, h1, h2, h3⟩ : ∃ h : ℝ, 0 < h ∧ h < r ∧ h < τ i - t i ∧
        h < τ (σ i) - t (σ i) := by
      have hm : 0 < min r (min (τ i - t i) (τ (σ i) - t (σ i))) :=
        lt_min hr (lt_min (sub_pos.mpr (hlt i)) (sub_pos.mpr (hlt (σ i))))
      refine ⟨_, half_pos hm, (half_lt_self hm).trans_le (min_le_left _ _),
        (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_left _ _)),
        (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hl1 : y (τ i - h) = y (τ i) - h • p i := by
      rw [hl i (τ i - h) ⟨by linarith, by linarith⟩, hl i (τ i) (right_mem_Icc.mpr (hlt i).le)]
      module
    have hr1 : y (τ i + h) = y (τ i) + h • p (σ i) := by
      rw [hyτ i h, hyc, hl (σ i) (t (σ i) + h) ⟨by linarith, by linarith⟩, add_sub_cancel_left]
    have e1 := hsub (y := τ i - h) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos h0]
      exact h1)
    have e2 := hsub (y := τ i + h) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos h0]
      exact h1)
    rw [hl1, inner_sub_right, real_inner_smul_right] at e1
    rw [hr1, inner_add_right, real_inner_smul_right] at e2
    have e3 : h * ⟪w, p i⟫ = h * ⟪w, p (σ i)⟫ := by linear_combination -e1 - e2
    exact mul_left_cancel₀ h0.ne' e3
  have hleast : IsLeast (wordLengths v (n + 1) fun i => faces v (x i)) T := by
    constructor
    · refine ⟨x, fun i => ⟨hin (t i), fun k hk => mem_faces.mp hk⟩, ?_⟩
      rw [← hsum]
      exact Finset.sum_congr rfl fun i _ => (hdist i).symm
    · rintro _ ⟨z, hz, rfl⟩
      set d : Fin (n + 1) → Point := fun i => z i - x i with hd
      have htan (i : Fin (n + 1)) : d i ∈ tangent v (x i) := by
        intro k hk
        rw [hd, ← bary_sub, (hz i).2 k hk, mem_faces.mp hk, sub_self]
      have hle (i : Fin (n + 1)) : ⟪p i, z (σ i) - z i⟫ ≤ dist (z (σ i)) (z i) := by
        rw [dist_eq_norm]
        have h1 := real_inner_le_norm (p i) (z (σ i) - z i)
        rwa [hp, one_mul] at h1
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => hle i)
      have hsplit (i : Fin (n + 1)) : ⟪p i, z (σ i) - z i⟫ =
          (τ i - t i) + (⟪p (σ i), d (σ i)⟫ - ⟪p i, d i⟫) := by
        have h1 : z (σ i) - z i = (x (σ i) - x i) + (d (σ i) - d i) := by
          simp only [hd]
          abel
        have h2 : ⟪p i, d (σ i)⟫ = ⟪p (σ i), d (σ i)⟫ := by
          rw [real_inner_comm, hjump i _ (htan (σ i)), real_inner_comm]
        rw [h1, inner_add_right, hstep, real_inner_smul_right, real_inner_self_eq_norm_sq, hp,
          inner_sub_right, h2]
        ring
      rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, hsum,
        Finset.sum_sub_distrib, Equiv.sum_comp σ (fun j => ⟪p j, d j⟫), sub_self, add_zero]
  rw [hword']
  exact hleast.csInf_eq

/-- The periods of periodic rays are finitely many on every bounded interval. -/
theorem boundedPeriodsFinite : BoundedPeriodsFinite := by
  intro v B _
  classical
  obtain ⟨N, hN⟩ := exists_bend_bound v B
  refine ((finite_boundedWords (Finset Face) N).image (wordPeriod v)).subset ?_
  rintro T ⟨hT, y, hy⟩
  refine ⟨contactWord v T y, ?_, wordPeriod_contactWord hT.1 hy⟩
  have hfin := finite_bendTimes hy
  obtain ⟨Γ, hΓ, _, hs⟩ := hy
  have e : (fun s => space (Γ s)) = y := funext hs
  change (contactWord v T y).length ≤ N
  rw [contactWord, dif_pos hfin, List.length_ofFn]
  refine hN Γ hΓ _ fun t ht => ?_
  rw [e]
  have h := (Set.Finite.mem_toFinset hfin).mp ht
  exact ⟨⟨h.1.1, h.1.2.trans hT.2⟩, h.2⟩

/-- The periods of the periodic rays of a tetrahedron are isolated. -/
theorem periodIsolation : PeriodIsolation := periodIsolation_of_bounded_periods boundedPeriodsFinite

end HearingTetrahedra.Wave.PeriodicTrace
