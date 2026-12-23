import HearingTetrahedra.Wave.ImageEvaluation.OrbitNormalForm

/-! # Window data for a section from finitely many separating intervals

A section that separates its two families through finitely many open time intervals, in any order
and possibly overlapping, also separates them through ordered windows of the shape needed by the
normal form. The statement does not depend on the geometry of the section.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ}

/-- From separating open intervals inside one period one obtains window data with the same
separation property, a first gap bound below any given bound, and a fine sampling of all total
delays near the period. -/
theorem exists_windowData_of_intervals (X : RaySection v L) (hL : 0 < L) {mesh₀ η₀ : ℝ}
    (hmesh : 0 < mesh₀) (hη₀ : 0 < η₀) {r : ℕ} {V : Fin r → Set ℝ}
    (hV : ∀ i, ∃ a b : ℝ, a < b ∧ V i = Ioo a b ∧ V i ⊆ Ioo 0 L)
    (hsep : X.Separates V mesh₀) :
    ∃ (q : ℕ) (W : WindowData q) (ε : ℝ), 0 < ε ∧ W.η ≤ η₀ ∧ W.η ≤ mesh₀ ∧
      X.Separates W.U W.η ∧ Admissible L W.η ε W.D ∧ W.Fine W.η {T | |T - L| < ε} := by
  classical
  choose lo hi hlt heq hsub using hV
  let mid : Fin r → ℝ := fun i => (lo i + hi i) / 2
  have hmid : ∀ i, mid i ∈ Ioo 0 L := fun i => hsub i (by
    rw [heq i]
    exact ⟨by dsimp only [mid]; linarith [hlt i], by dsimp only [mid]; linarith [hlt i]⟩)
  let S : Finset ℝ := Finset.univ.image mid
  let q := S.card
  let t : Fin q → ℝ := fun l => S.orderEmbOfFin rfl l
  have ht : ∀ l, t l ∈ Ioo 0 L := fun l => by
    obtain ⟨i, _, hi'⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem rfl l)
    change S.orderEmbOfFin rfl l ∈ Ioo 0 L
    rw [← hi']
    exact hmid i
  have htmono : StrictMono t := fun a b hab => (S.orderEmbOfFin rfl).strictMono hab
  let u : ℕ → ℝ := fun n => if h : n < q then t ⟨n, h⟩ else L
  have hu : ∀ l : Fin q, u l = t l := fun l => dif_pos l.isLt
  have huq : u q = L := dif_neg (lt_irrefl q)
  let a : Fin q → ℝ := fun l => u (l + 1) - u l
  have ha : ∀ l, 0 < a l := fun l => by
    change 0 < u (l + 1) - u l
    rw [hu l, sub_pos]
    by_cases h : (l : ℕ) + 1 < q
    · rw [show u (l + 1) = t ⟨l + 1, h⟩ from dif_pos h]
      exact htmono (show (l : ℕ) < (l : ℕ) + 1 by omega)
    · rw [show u (l + 1) = L from dif_neg h]
      exact (ht l).2
  have hlate : ∀ l : Fin q, lateTime L a l = t l := fun l => by
    have h1 : ∑ j ∈ Finset.Ici l, a j = ∑ n ∈ Finset.Ico (l : ℕ) q, (u (n + 1) - u n) := by
      rw [← Fin.map_valEmbedding_Ici, Finset.sum_map]
      rfl
    rw [lateTime, h1, Finset.sum_Ico_eq_sub _ l.isLt.le, Finset.sum_range_sub,
      Finset.sum_range_sub, huq, hu l]
    ring
  have hfirst : L - ∑ j, a j = u 0 := by
    have h1 : ∑ j, a j = ∑ n ∈ Finset.range q, (u (n + 1) - u n) :=
      Fin.sum_univ_eq_sum_range (fun n => u (n + 1) - u n) q
    rw [h1, Finset.sum_range_sub, huq]
    ring
  have hu0 : 0 < u 0 := by
    by_cases h : 0 < q
    · rw [show u 0 = t ⟨0, h⟩ from dif_pos h]
      exact (ht _).1
    · rw [show u 0 = L from dif_neg h]
      exact hL
  obtain ⟨d, hd, hdu, hda, hdi⟩ : ∃ d : ℝ, 0 < d ∧ 8 * d ≤ u 0 ∧ (∀ l, 8 * d ≤ a l) ∧
      ∀ i, 8 * d ≤ hi i - lo i := by
    have key : ∀ F : Finset ℝ, F.Nonempty → (∀ x ∈ F, 0 < x) →
        ∃ d : ℝ, 0 < d ∧ ∀ x ∈ F, 8 * d ≤ x := fun F hF hpos => by
      refine ⟨F.min' hF / 8, div_pos (hpos _ (F.min'_mem hF)) (by norm_num), fun x hx => ?_⟩
      have := F.min'_le x hx
      linarith
    obtain ⟨d, hd, h⟩ := key
      (insert (u 0) (Finset.univ.image a ∪ Finset.univ.image fun i => hi i - lo i))
      (Finset.insert_nonempty _ _) (fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hu0
        rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
          exact ha l
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          linarith [hlt i])
    exact ⟨d, hd, h _ (Finset.mem_insert_self _ _),
      fun l => h _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem a (Finset.mem_univ l)))),
      fun i => h _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun i => hi i - lo i) (Finset.mem_univ i))))⟩
  obtain ⟨δ, hδ, hqδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ((q : ℝ) + 1) * δ ≤ d / 4 := by
    have hq : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    refine ⟨d / 4 / ((q : ℝ) + 1), div_pos (by linarith) hq, le_of_eq ?_⟩
    exact mul_div_cancel₀ _ hq.ne'
  let η : ℝ := min η₀ (min mesh₀ (d / 2))
  have hη : 0 < η := lt_min hη₀ (lt_min hmesh (by positivity))
  have hηd : η ≤ d / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hηmesh : η ≤ mesh₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hR : ∀ T ∈ {T : ℝ | |T - L| < d / 2}, |T - L| < d / 2 := fun _ h => h
  have hdL : 8 * d ≤ L - ∑ j, a j := hfirst.symm ▸ hdu
  let W : WindowData q := orbitWindows a ha hda hd hdL hδ hqδ hηd le_rfl hR
  have hlong : ∀ T ∈ {T : ℝ | |T - L| < d / 2}, ∀ l, lateTime L a l - 2 * d + η ≤ T ∧ η ≤ T := by
    intro T hT l
    have h1 := (abs_lt.mp (hR T hT)).1
    have h2 : lateTime L a l ≤ L := by
      rw [hlate l]
      exact (ht l).2.le
    refine ⟨by linarith, ?_⟩
    have h3 : u 0 ≤ L := by
      rw [← hfirst]
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (ha j).le
      linarith
    linarith
  refine ⟨q, W, d / 2, by positivity, min_le_left _ _, hηmesh, ?_,
    fun p hp => ⟨hp.1.2.le, hR _ hp.2⟩, ⟨hη, le_rfl, fun T hT => ?_, fun l => ?_,
      fun x hx hx' T hT => ⟨⟨hx, hx'⟩, hT⟩⟩⟩
  · intro y hy y' hy' s hs h0 hs' hw
    refine hsep y hy y' hy' s ⟨hs.1, hs.2.trans hηmesh⟩ h0 hs' fun i => ?_
    have hmem : mid i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [← Finset.mem_coe, ← S.range_orderEmbOfFin rfl] at hmem
    obtain ⟨l, hl⟩ := hmem
    have hl' : t l = mid i := hl
    obtain ⟨x, hx, he⟩ := hw l
    have hx' : |x - lateTime L a l| ≤ 3 * d := hx
    rw [hlate l, hl', abs_le] at hx'
    refine ⟨x, ?_, he⟩
    rw [heq i]
    have h1 := hdi i
    dsimp only [mid] at hx'
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  · have hT' := (abs_lt.mp (hR T hT)).1
    have h3 : u 0 ≤ L := by
      rw [← hfirst]
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (ha j).le
      linarith
    change η ≤ T
    linarith
  · have h1 : u 0 ≤ lateTime L a l := by
      rw [hlate l, ← hu l]
      by_cases h : (l : ℕ) = 0
      · rw [h]
      · have h0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) l.isLt
        rw [show u 0 = t ⟨0, h0⟩ from dif_pos h0, hu l]
        exact (htmono (show (0 : ℕ) < l by omega)).le
    refine ⟨lateTime L a l - 2 * d, by linarith, ?_, fun T hT => (hlong T hT l).1⟩
    have hW : W.η ≤ d / 2 := hηd
    exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, hW]⟩

end HearingTetrahedra.Wave.OrbitCover
