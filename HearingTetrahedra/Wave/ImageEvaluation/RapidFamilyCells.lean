import HearingTetrahedra.Wave.ImageEvaluation.RapidFamilyCell
import HearingTetrahedra.Wave.ImageEvaluation.LawContinuation
import HearingTetrahedra.Wave.ImageEvaluation.CarrierAssembly
import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover

/-!
# Cells of rays that do not follow the image law

A ray that does not follow the image law has a time at which no product of mirrors continues it
straight. This gives that the image law is closed, and a subdivision of one period into passages
whose first passage is not continued straight.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.OrbitCover HearingTetrahedra.FourFacePaths
open HearingTetrahedra.Wave.LocalModel HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.ForbiddenTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {y : Path} {J : Finset Face} {a b t : ℝ}

/-- Around a contact time a motion that fixes the contact point does not stretch a passage. -/
private theorem dist_motion_le {M : Point ≃ᵃⁱ[ℝ] Point} (hM : M (y t) = y t)
    (h : Passage v y J a b t) : dist (y a) (M (y b)) ≤ b - a := by
  have h1 : dist (y t) (M (y b)) = b - t := by
    conv_lhs => rw [← hM]
    rw [M.dist_map]
    exact h.after
  linarith [dist_triangle (y a) (y t) (M (y b)), h.before]

/-- A motion that keeps the length of a passage continues the ray straight. -/
private theorem law_of_dist_eq (hy : PeriodicRay v L y) {M : Point ≃ᵃⁱ[ℝ] Point}
    (hM : M (y t) = y t) (ha : a < t) (hb : t < b)
    (heq : dist (y a) (M (y b)) = b - a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo (t - δ) t, ∀ u ∈ Ioo t (t + δ), dist (y s) (M (y u)) = u - s := by
  have hlip := lipschitz_of_periodicRay hy
  have hd (x z : ℝ) (hxz : x ≤ z) : dist (y x) (y z) ≤ z - x := by
    have h1 := hlip.dist_le_mul x z
    rwa [NNReal.coe_one, one_mul, dist_comm x z, Real.dist_eq,
      abs_of_nonneg (by linarith)] at h1
  refine ⟨min (t - a) (b - t), lt_min (by linarith) (by linarith), fun s hs u hu => ?_⟩
  have h1 : a ≤ s := by linarith [hs.1, min_le_left (t - a) (b - t)]
  have h2 : u ≤ b := by linarith [hu.2, min_le_right (t - a) (b - t)]
  refine le_antisymm ?_ ?_
  · have h3 : dist (y t) (M (y u)) ≤ u - t := by
      conv_lhs => rw [← hM]
      rw [M.dist_map]
      exact hd t u hu.1.le
    linarith [dist_triangle (y s) (y t) (M (y u)), hd s t hs.2.le]
  · have h3 : dist (M (y u)) (M (y b)) ≤ b - u := by
      rw [M.dist_map]
      exact hd u b h2
    linarith [dist_triangle4 (y a) (y s) (M (y u)) (M (y b)), hd a s h1]

/-- The motions of the faces at a point with a chart fix the point. -/
private theorem motion_fixes {x : Point} (h : HasChart v x) {M : Point ≃ᵃⁱ[ℝ] Point}
    (hM : M ∈ contactGroup v (contactFaces v x)) : M x = x := by
  obtain ⟨I, U, e, hC⟩ := h
  obtain ⟨g, rfl⟩ := (hC.motions M).mp hM
  change e.symm (I.action g (e x)) = x
  rw [hC.fixes g, e.symm_apply_apply]

/-- **The image law is closed.** -/
theorem imageLawClosed : ImageLawClosed := by
  intro v L y hy hchart hno
  have hper : PeriodicRay v L y := hy
  unfold FollowsImageLaw at hno
  push Not at hno
  obtain ⟨t, ht⟩ := hno
  obtain ⟨ρ, hρ, hroom, hpass⟩ := exists_passage hper t
  set J := contactFaces v (y t) with hJ
  have hp := hpass (t - ρ) ⟨le_rfl, by linarith⟩ (t + ρ) ⟨by linarith, le_rfl⟩
  have hstrict : ∀ M ∈ contactGroup v J,
      dist (y (t - ρ)) (M (y (t + ρ))) < t + ρ - (t - ρ) := by
    intro M hM
    have hfix := motion_fixes (hchart t) hM
    refine (dist_motion_le hfix hp).lt_of_ne fun heq => ?_
    obtain ⟨δ, hδ, h⟩ := law_of_dist_eq hper hfix (by linarith) (by linarith) heq
    obtain ⟨s, hs, u, hu, hne⟩ := ht M hM δ hδ
    exact hne (h s hs u hu)
  obtain ⟨I, U, e, hC⟩ := hchart t
  let V : Set Path := {z | MapsTo z (Icc (t - ρ) (t + ρ)) (offFaces v J)} ∩
    ⋂ g : I.Element,
      {z | dist (z (t - ρ)) (imageMotion I e g (z (t + ρ))) < t + ρ - (t - ρ)}
  refine ⟨V, ?_, ⟨?_, ?_⟩, ?_⟩
  · refine (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc (isOpen_offFaces _)).inter
      (isOpen_iInter_of_finite fun g => isOpen_lt ?_ continuous_const)
    exact (continuous_eval_const (F := Path) (t - ρ)).dist
      ((imageMotion I e g).continuous.comp (continuous_eval_const (F := Path) (t + ρ)))
  · intro s hs
    refine hroom (mem_closedBall.mpr ?_)
    have h1 := (lipschitz_of_periodicRay hper).dist_le_mul s t
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    refine h1.trans (abs_le.mpr ⟨?_, ?_⟩) <;> linarith [hs.1, hs.2]
  · exact mem_iInter.mpr fun g => hstrict _ ((hC.motions _).mpr ⟨g, rfl⟩)
  · rintro z ⟨hz, hzV⟩ hlaw
    obtain ⟨M, hM, h⟩ := exists_motion_of_followsImageLaw (J := J) (a := t - ρ) (b := t + ρ)
      hz hlaw (by linarith) fun s hs => hzV.1 hs
    obtain ⟨g, rfl⟩ := (hC.motions M).mp hM
    exact (mem_iInter.mp hzV.2 g).ne h

/-- A time at which the ray is on at most one face. -/
private def Good (v : Fin 4 → Point) (y : Path) (t : ℝ) : Prop := (contactFaces v (y t)).card ≤ 1

/-- A passage between two times, ending at a good time. -/
private def Link (v : Fin 4 → Point) (y : Path) (s t : ℝ) : Prop :=
  (∃ c, s < t ∧ Passage v y (contactFaces v (y c)) s t c) ∧ Good v y t

/-- Good times are connected by finitely many passages. -/
private theorem reach (hy : PeriodicRay v L y) (hedge : OffEdges v y) {b B : ℝ} (hbB : b ≤ B)
    (hb : Good v y b) (hB : Good v y B) : Relation.ReflTransGen (Link v y) b B := by
  let S : Set ℝ := {t | t ∈ Icc b B ∧ Good v y t ∧ Relation.ReflTransGen (Link v y) b t}
  have hbS : b ∈ S := ⟨left_mem_Icc.mpr hbB, hb, .refl⟩
  have hbdd : BddAbove S := ⟨B, fun t ht => ht.1.2⟩
  have hsB : sSup S ≤ B := csSup_le ⟨b, hbS⟩ fun t ht => ht.1.2
  have hbs : b ≤ sSup S := le_csSup hbdd hbS
  obtain ⟨ρ, hρ, -, hpass⟩ := exists_passage hy (sSup S)
  obtain ⟨t, htS, hts⟩ := exists_lt_of_lt_csSup ⟨b, hbS⟩ (show sSup S - ρ < sSup S by linarith)
  have hle : t ≤ sSup S := le_csSup hbdd htS
  rcases hsB.lt_or_eq with h | h
  · obtain ⟨u, hu, hgood⟩ := hedge (sSup S) (min B (sSup S + ρ)) (lt_min h (by linarith))
    have huB : u < B := hu.2.trans_le (min_le_left _ _)
    have huρ : u < sSup S + ρ := hu.2.trans_le (min_le_right _ _)
    have hlink : Link v y t u := ⟨⟨sSup S, hle.trans_lt hu.1,
      hpass t ⟨hts.le, hle⟩ u ⟨hu.1.le, huρ.le⟩⟩, hgood⟩
    have huS : u ∈ S := ⟨⟨by linarith [hu.1], huB.le⟩, hgood, htS.2.2.tail hlink⟩
    exact absurd (le_csSup hbdd huS) (not_le.mpr hu.1)
  · rcases (h ▸ hle).eq_or_lt with h1 | h1
    · exact h1 ▸ htS.2.2
    · exact htS.2.2.tail ⟨⟨sSup S, h1,
        hpass t ⟨hts.le, hle⟩ B ⟨h.le, by linarith⟩⟩, hB⟩

/-- A chain of links as a sequence of times. -/
private theorem exists_seq {R : ℝ → ℝ → Prop} {b B : ℝ} (h : Relation.ReflTransGen R b B) :
    ∃ (n : ℕ) (σ : ℕ → ℝ), σ 0 = b ∧ σ n = B ∧ ∀ i < n, R (σ i) (σ (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => b, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @tail c d _ hcd ih =>
    obtain ⟨n, σ, h0, hn, hs⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then σ i else d, by simpa using h0, by simp, fun i hi => ?_⟩
    rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with h1 | h1
    · simpa only [if_pos h1.le, if_pos (Nat.succ_le_of_lt h1)] using hs i h1
    · simpa only [h1, le_refl, if_true, if_neg (Nat.not_succ_le_self n), hn] using hcd

/-- A compact ball inside an open set stays inside after a small enlargement. -/
private theorem eventually_closedBall_add_subset {x : Point} {r : ℝ} (hr : 0 ≤ r) {U : Set Point}
    (hU : IsOpen U) (h : closedBall x r ⊆ U) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), closedBall x (r + ε) ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall x r).exists_cthickening_subset_open hU h
  rw [cthickening_closedBall hδ.le hr] at hsub
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ε hε
  exact (closedBall_subset_closedBall (by linarith [mem_Iio.mp hε])).trans hsub

/-- **A ray that does not follow the image law has a cell.** -/
theorem exists_decayCell {v : Fin 4 → Point} {L : ℝ} (hv : AffineIndependent ℝ v) (hL : 0 < L)
    {y : Path} (hy : y ∈ rays v L) (hchart : ∀ t, HasChart v (y t)) (hedge : OffEdges v y)
    (hno : ¬ FollowsImageLaw v y) : Nonempty (DecayCell v L y) := by
  have hper : PeriodicRay v L y := hy
  have hshift (n : ℤ) (x : ℝ) : y (x + n • L) = y x := (hper.periodic.zsmul n) x
  unfold FollowsImageLaw at hno
  push Not at hno
  obtain ⟨t', ht'⟩ := hno
  set t := toIocMod hL 0 t' with htdef
  have htmem := toIocMod_mem_Ioc hL 0 t'
  rw [← htdef, zero_add] at htmem
  set n := toIocDiv hL 0 t' with hn
  have htt : t + n • L = t' := toIocMod_add_toIocDiv_zsmul hL 0 t'
  have hyt : y t' = y t := by rw [← htt, hshift]
  obtain ⟨ρ, hρ, -, hpass⟩ := exists_passage hper t
  set r := min ρ (min t (L / 8)) with hr
  have hr0 : 0 < r := lt_min hρ (lt_min htmem.1 (by linarith))
  have hrρ : r ≤ ρ := min_le_left _ _
  have hrt : r ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have hrL : r ≤ L / 8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨a, ha, hga⟩ := hedge (t - r) t (by linarith)
  obtain ⟨b, hb, hgb⟩ := hedge t (t + r) (by linarith)
  have hp : Passage v y (contactFaces v (y t)) a b t :=
    hpass a ⟨by linarith [ha.1], ha.2.le⟩ b ⟨hb.1.le, by linarith [hb.2]⟩
  have hstrict : ∀ M ∈ contactGroup v (contactFaces v (y t)), dist (y a) (M (y b)) < b - a := by
    intro M hM
    have hfix := motion_fixes (hchart t) hM
    refine (dist_motion_le hfix hp).lt_of_ne fun heq => ?_
    obtain ⟨δ, hδ, h⟩ := law_of_dist_eq hper hfix ha.2 hb.1 heq
    obtain ⟨s, hs, u, hu, hne⟩ := ht' M (by rw [hyt]; exact hM) δ hδ
    have h1 := h (s - n • L) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      (u - n • L) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have e (x : ℝ) : y (x - n • L) = y x := by
      have := hshift n (x - n • L)
      rwa [sub_add_cancel, eq_comm] at this
    rw [e, e] at h1
    exact hne (by rw [h1]; ring)
  have hab : a < b := ha.2.trans hb.1
  have hbB : b < a + L := by linarith [ha.1, hb.2]
  have hyL (x : ℝ) : y (x + L) = y x := hper.periodic x
  have hgB : Good v y (a + L) := by
    unfold Good
    rw [hyL]
    exact hga
  obtain ⟨m, σ, h0, hm, hs⟩ := exists_seq (reach hper hedge hbB.le hgb hgB)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    rw [h, h0] at hm
    exact hbB.ne hm
  let τ : Fin (k + 3) → ℝ := Fin.cons a fun i : Fin (k + 2) => σ i
  have hτs (i : Fin (k + 2)) : τ i.succ = σ i := Fin.cons_succ (α := fun _ => ℝ) _ _ i
  have hτ0 : τ 0 = a := rfl
  have hτ1 : τ (Fin.succ 0) = b := (hτs 0).trans h0
  have hτlast : τ (Fin.last (k + 2)) = a + L := by
    rw [← Fin.succ_last]
    exact (hτs _).trans hm
  have hstep (i : Fin (k + 2)) : ∃ c, τ i.castSucc < τ i.succ ∧
      Passage v y (contactFaces v (y c)) (τ i.castSucc) (τ i.succ) c ∧
      Good v y (τ i.castSucc) ∧ (i = 0 → c = t) := by
    induction i using Fin.cases with
    | zero =>
      refine ⟨t, ?_⟩
      rw [hτ1, Fin.castSucc_zero, hτ0]
      exact ⟨hab, hp, hga, fun _ => rfl⟩
    | succ j =>
      have hj : (j : ℕ) < k + 1 := j.isLt
      obtain ⟨⟨c, hlt, hc⟩, -⟩ := hs j hj
      have e1 : τ (Fin.succ j).castSucc = σ j := by
        rw [← Fin.succ_castSucc, hτs, Fin.val_castSucc]
      have e2 : τ (Fin.succ j).succ = σ (j + 1) := by rw [hτs, Fin.val_succ]
      refine ⟨c, ?_⟩
      rw [e1, e2]
      refine ⟨hlt, hc, ?_, fun h => absurd h (Fin.succ_ne_zero j)⟩
      rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
      · rw [h, h0]
        exact hgb
      · have h1 := (hs ((j : ℕ) - 1) (by omega)).2
        rwa [Nat.sub_add_cancel h] at h1
  choose c hlt hc hg hct using hstep
  choose I U e hC using fun i => hchart (c i)
  have hwin : ∀ g : (I 0).Element,
      dist (y a) (imageMotion (I 0) (e 0) g (y b)) < b - a := by
    intro g
    refine hstrict _ ?_
    have h1 := ((hC 0).motions _).mpr ⟨g, rfl⟩
    rwa [hct 0 rfl] at h1
  have hgap : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : Fin (k + 2), ε ≤ τ i.succ - τ i.castSucc := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr (hlt i)))] with ε hε
    exact (mem_Iio.mp hε).le
  have hroom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : Fin (k + 2),
      closedBall (y (τ i.castSucc)) (τ i.succ - τ i.castSucc + ε) ⊆
        offFaces v (contactFaces v (y (c i))) :=
    eventually_all.mpr fun i => eventually_closedBall_add_subset (sub_pos.mpr (hlt i)).le
      (isOpen_offFaces _) (hc i).room
  have hgood : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : Fin (k + 2),
      closedBall (y (τ i.castSucc)) ε ⊆ (tetrahedronInterior v : Set Point) ∨
      ∃ f : Face, bary v f (y (τ i.castSucc)) = 0 ∧
        closedBall (y (τ i.castSucc)) ε ⊆ offFaces v {f} := by
    refine eventually_all.mpr fun i => ?_
    set x := y (τ i.castSucc) with hx
    have hin : Inside v x := PeriodicRay.inside hper _
    have small {S : Set Point} (hS : IsOpen S) (hxS : x ∈ S) :
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), closedBall x ε ⊆ S := by
      have h1 := eventually_closedBall_add_subset (x := x) le_rfl hS
        (by rwa [closedBall_zero, singleton_subset_iff])
      simpa only [zero_add] using h1
    have hmem (f : Face) : f ∈ contactFaces v x ↔ bary v f x = 0 := by simp [contactFaces]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hg i : (contactFaces v x).card ≤ 1) with h | h
    · rw [Finset.card_eq_zero] at h
      have h1 : x ∈ tetrahedronInterior v :=
        (mem_tetrahedronInterior_iff_bary hv x).mpr fun f =>
          (hin f).lt_of_ne' fun h2 => by
          have h3 := (hmem f).mpr h2
          rw [h] at h3
          exact Finset.notMem_empty _ h3
      filter_upwards [small (tetrahedronInterior v).isOpen h1] with ε hε
      exact Or.inl hε
    · obtain ⟨f, hf⟩ := Finset.card_eq_one.mp h
      have h1 : x ∈ offFaces v {f} := fun f' hf' =>
        (hin f').lt_of_ne' fun h2 => by
          have h3 := (hmem f').mpr h2
          rw [hf, Finset.mem_singleton] at h3
          exact hf' h3
      have h2 : bary v f x = 0 := (hmem f).mp (by rw [hf]; exact Finset.mem_singleton_self f)
      filter_upwards [small (isOpen_offFaces _) h1] with ε hε
      exact Or.inr ⟨f, h2, hε⟩
  have hwin' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g : (I 0).Element,
      dist (y a) (imageMotion (I 0) (e 0) g (y b)) ≤ b - a - ε := by
    refine eventually_all.mpr fun g => ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr (hwin g)))] with ε hε
    linarith [mem_Iio.mp hε]
  obtain ⟨ε, h1, h2, h3, h4, hε⟩ := (hgap.and (hroom.and (hgood.and
    (hwin'.and self_mem_nhdsWithin)))).exists
  refine ⟨{
    size := k
    τ := τ
    period := by rw [hτlast, hτ0]
    start_nonneg := by rw [hτ0]; linarith [ha.1]
    start_le := by rw [hτ0]; linarith [ha.2, htmem.2]
    margin := ε
    margin_pos := hε
    gap := h1
    faces := fun i => contactFaces v (y (c i))
    group := I
    chamber := U
    place := e
    isChamber := fun i => (hC i).isChamber
    agree := fun i => (hC i).agree
    room := h2
    good := h3
    window := fun g => by
      have hτ1' : τ 1 = b := hτ1
      rw [hτ0, hτ1']
      exact h4 g
    unique := fun y' hy' hagree => ?_ }⟩
  have hper' : PeriodicRay v L y' := hy'
  have hall : ∀ j : Fin (k + 3), y' (τ j) = y (τ j) := by
    intro j
    induction j using Fin.lastCases with
    | cast i => exact hagree i
    | last =>
      have h5 := hagree 0
      rw [Fin.castSucc_zero, hτ0] at h5
      rw [hτlast, hyL, hper'.periodic a, h5]
  have hup : ∀ j : Fin (k + 3), ∀ s ∈ Icc (τ 0) (τ j), y' s = y s := by
    intro j
    induction j using Fin.induction with
    | zero =>
      intro s hs'
      rw [le_antisymm hs'.2 hs'.1]
      exact hall 0
    | succ i ih =>
      intro s hs'
      rcases le_total s (τ i.castSucc) with h | h
      · exact ih s ⟨hs'.1, h⟩
      · exact (hc i).eq_of_ends (hlt i) hper hper' (hall _) (hall _) s ⟨h, hs'.2⟩
  ext1 s
  have h5 := toIcoMod_mem_Ico hL a s
  have h6 := toIcoMod_add_toIcoDiv_zsmul hL a s
  have h7 := hup (Fin.last _) (toIcoMod hL a s) (by rw [hτ0, hτlast]; exact ⟨h5.1, h5.2.le⟩)
  rw [← h6, (hper'.periodic.zsmul _) _, (hper.periodic.zsmul _) _, h7]

end HearingTetrahedra.Wave.ImageEvaluation
