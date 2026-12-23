import HearingTetrahedra.Wave.ImageEvaluation.ContactPassage
import HearingTetrahedra.Wave.ImageEvaluation.SectionWeights

/-!
# The evaluation of a union of two disjoint sets of rays

On fine lists of marks two disjoint compact sets of rays of one period have disjoint tuples. A
selector of the union is therefore the sum of selectors of the two sets, and the traces add.
-/

noncomputable section

open Filter Set
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {K₁ K₂ : Set Path}

/-- Disjoint compact sets of rays of one period have a uniform distance. -/
private theorem exists_ray_distance (hL : 0 < L) (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hs₁ : K₁ ⊆ rays v L) (hs₂ : K₂ ⊆ rays v L) (hd : Disjoint K₁ K₂) : ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ K₁, ∀ y' ∈ K₂, ∃ t ∈ Icc 0 L, r < dist (y t) (y' t) := by
  rcases (K₁ ×ˢ K₂).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun y hy y' hy' =>
      absurd (show (y, y') ∈ K₁ ×ˢ K₂ from ⟨hy, hy'⟩) (he ▸ notMem_empty _)⟩
  let F (p : Path × Path) : ℝ := dist (p.1.restrict (Icc 0 L)) (p.2.restrict (Icc 0 L))
  have hF : Continuous F :=
    ((ContinuousMap.continuous_restrict (Icc 0 L)).comp continuous_fst).dist
      ((ContinuousMap.continuous_restrict (Icc 0 L)).comp continuous_snd)
  obtain ⟨p, ⟨hp₁, hp₂⟩, hp⟩ := (h₁.prod h₂).exists_isMinOn hne hF.continuousOn
  have hpos : 0 < F p := by
    refine dist_pos.mpr fun he => hd.ne_of_mem hp₁ hp₂ ?_
    ext1 t
    let n : ℤ := ⌊t / L⌋
    have e2 : (n : ℝ) ≤ t / L := Int.floor_le _
    have e3 : t / L < n + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hL] at e2
    rw [div_lt_iff₀ hL] at e3
    rw [show t = t - n * L + n * L by ring, (PeriodicRay.periodic (hs₁ hp₁)).int_mul,
      (PeriodicRay.periodic (hs₂ hp₂)).int_mul]
    exact congrArg (fun f : C(Icc 0 L, Point) => f ⟨t - n * L, by linarith, by linarith⟩) he
  refine ⟨F p / 2, by positivity, fun y hy y' hy' => ?_⟩
  by_contra hcon
  push Not at hcon
  have h3 : F (y, y') ≤ F p / 2 :=
    (ContinuousMap.dist_le (by positivity)).mpr fun t => hcon t t.2
  have h4 : F p ≤ F (y, y') := hp ⟨hy, hy'⟩
  linarith

/-- On fine lists of marks disjoint compact sets of rays have disjoint tuples. -/
private theorem exists_disjoint_mesh (hL : 0 < L) (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hs₁ : K₁ ⊆ rays v L) (hs₂ : K₂ ⊆ rays v L) (hd : Disjoint K₁ K₂) : ∃ η : ℝ, 0 < η ∧
      ∀ (m : ℕ) (S : Set (Fin (m + 1) → ℝ)), (∀ s ∈ S, ∀ j, s j < η) →
        Disjoint (closedTuples K₁ L S) (closedTuples K₂ L S) := by
  obtain ⟨r, hr, h⟩ := exists_ray_distance hL h₁ h₂ hs₁ hs₂ hd
  let η := min L (r / 4)
  have hη : 0 < η := by positivity
  have hηL : η ≤ L := min_le_left _ _
  have hηr : η ≤ r / 4 := min_le_right _ _
  refine ⟨η, hη, fun m S hS => disjoint_left.mpr ?_⟩
  rintro z ⟨hzS, hzL, y, hy, hv⟩ ⟨-, -, y', hy', hv'⟩
  obtain ⟨t, ht, hdist⟩ := h y hy y' hy'
  have h3 : 0 ≤ min t (L - η) := le_min ht.1 (by linarith)
  obtain ⟨j, hj⟩ := exists_mark_in (hS _ hzS) h3
    (by rw [hzL]; linarith [min_le_right t (L - η)]) hη
  have h4 : |t - markTime z.2 j| ≤ η := by
    rw [abs_le]
    refine ⟨by linarith [hj.2, min_le_left t (L - η)], ?_⟩
    rcases min_choice t (L - η) with h5 | h5
    · linarith [hj.1.trans_eq' h5]
    · linarith [hj.1.trans_eq' h5, ht.2]
  have h5 := (lipschitz_of_periodicRay (hs₁ hy)).dist_le_mul t (markTime z.2 j)
  have h6 := (lipschitz_of_periodicRay (hs₂ hy')).dist_le_mul (markTime z.2 j) t
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at h5 h6
  rw [abs_sub_comm] at h6
  rw [← hv j] at h5
  rw [← hv' j] at h6
  linarith [dist_triangle (y t) (z.1 j) (y' t)]

/-- **The evaluations of two disjoint sets of rays add.** -/
theorem carrierEvaluation_union (hL : 0 < L) (B : DirichletEigenbasis (tetrahedronInterior v))
    (h₁ : IsCompact K₁) (h₂ : IsCompact K₂) (hs₁ : K₁ ⊆ rays v L) (hs₂ : K₂ ⊆ rays v L)
    (hd : Disjoint K₁ K₂) {n : ℕ} {rows : Fin n → Row} (e₁ : CarrierEvaluation B L K₁ rows ∅)
    (e₂ : CarrierEvaluation B L K₂ rows ∅) : CarrierEvaluation B L (K₁ ∪ K₂) rows ∅ := by
  obtain ⟨a₁, δ₁, ε₁, η₁, hδ₁, hε₁, hη₁, e₁⟩ := e₁
  obtain ⟨a₂, δ₂, ε₂, η₂, hδ₂, hε₂, hη₂, e₂⟩ := e₂
  obtain ⟨η₃, hη₃, hmesh⟩ := exists_disjoint_mesh hL h₁ h₂ hs₁ hs₂ hd
  refine ⟨a₁ + a₂, min δ₁ δ₂, min ε₁ ε₂, min η₁ (min η₂ η₃), by positivity, by positivity,
    by positivity, fun χ hχ ρ hρ m θ hθ A hA => ?_⟩
  have hw (ε) (h : min ε₁ ε₂ ≤ ε) : WindowCutoff ρ L ε :=
    { hρ with support := hρ.support.trans (Ioo_subset_Ioo (by linarith) (by linarith)) }
  have hθ' (η) (h : min η₁ (min η₂ η₃) ≤ η) : Sampling θ ρ η :=
    { hθ with gap := fun s hs j => ⟨(hθ.gap s hs j).1, (hθ.gap s hs j).2.trans_le h⟩ }
  have l1 : min η₁ (min η₂ η₃) ≤ η₂ := (min_le_right _ _).trans (min_le_left _ _)
  have l2 : min η₁ (min η₂ η₃) ≤ η₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hdis := hmesh m (tsupport θ) fun s hs j => ((hθ' _ l2).gap s hs j).2
  obtain ⟨A₁, hA₁, hc₁, hone, hzero⟩ := exists_smooth_selector
    (isCompact_closedTuples h₁ L hθ.compact) (isCompact_closedTuples h₂ L hθ.compact).isClosed hdis
  -- the part of the selector near the first set
  let A' (z : MarkedPoint m) : ℝ := A z * A₁ z
  have hsplit (z) (hz : z ∈ closedTuples (rays v L \ (K₁ ∪ K₂)) L (tsupport θ)) :
      A =ᶠ[𝓝 z] 0 := hA.zero z hz
  have hs₁' : Selects v L K₁ θ A' := by
    refine ⟨hA.smooth.mul hA₁, hA.compact.mul_right, fun z hz => ?_, ?_⟩
    · obtain ⟨h3, h4, y, hy, hv⟩ := hz
      filter_upwards [hA.one z ⟨h3, h4, y, Or.inl hy, hv⟩, hone z ⟨h3, h4, y, hy, hv⟩] with u g g'
      simp only [A', g, g', Pi.one_apply, mul_one]
    · rintro z ⟨h3, h4, y, ⟨hy, hn⟩, hv⟩
      by_cases h5 : y ∈ K₂
      · filter_upwards [hzero z ⟨h3, h4, y, h5, hv⟩] with u g
        simp only [A', g, Pi.zero_apply, mul_zero]
      · filter_upwards [hsplit z ⟨h3, h4, y, ⟨hy, fun h => h.elim hn h5⟩, hv⟩] with u g
        simp only [A', g, Pi.zero_apply, zero_mul]
  have hs₂' : Selects v L K₂ θ fun z => A z - A' z := by
    refine ⟨hA.smooth.sub hs₁'.smooth, hA.compact.sub hs₁'.compact, fun z hz => ?_, ?_⟩
    · obtain ⟨h3, h4, y, hy, hv⟩ := hz
      filter_upwards [hA.one z ⟨h3, h4, y, Or.inr hy, hv⟩, hzero z ⟨h3, h4, y, hy, hv⟩] with u g g'
      simp only [A', g, g', Pi.one_apply, Pi.zero_apply, mul_zero, sub_zero]
    · rintro z ⟨h3, h4, y, ⟨hy, hn⟩, hv⟩
      by_cases h5 : y ∈ K₁
      · filter_upwards [hone z ⟨h3, h4, y, h5, hv⟩] with u g
        simp only [A', g, Pi.one_apply, Pi.zero_apply, mul_one, sub_self]
      · filter_upwards [hsplit z ⟨h3, h4, y, ⟨hy, fun h => h.elim h5 hn⟩, hv⟩] with u g
        simp only [A', g, Pi.zero_apply, zero_mul, sub_self]
  obtain ⟨p₁, hp₁⟩ := e₁ χ (hχ.mono (min_le_left _ _)) ρ (hw _ (min_le_left _ _)) m θ
    (hθ' _ (min_le_left _ _)) A' hs₁'
  obtain ⟨p₂, hp₂⟩ := e₂ χ (hχ.mono (min_le_right _ _)) ρ (hw _ (min_le_right _ _)) m θ
    (hθ' _ l1) _ hs₂'
  refine ⟨p₁ + p₂, (congrArg RapidDecay (funext fun k => ?_)).mp (hp₁.add hp₂)⟩
  have hθs : ContDiff ℝ ∞ fun z : MarkedPoint m => θ z.2 := hθ.smooth.comp contDiff_snd
  have h3 := dirichletTrace_sub B (hA.smooth.mul hθs) hA.compact.mul_right
    (hs₁'.smooth.mul hθs) hs₁'.compact.mul_right k
  have h4 : (fun z : MarkedPoint m => (A z - A' z) * θ z.2) =
      fun z => A z * θ z.2 - A' z * θ z.2 := funext fun z => sub_mul _ _ _
  rw [h4, h3, Polynomial.eval_add]
  simp only [Finset.sum_empty]
  ring

end HearingTetrahedra.Wave.ImageEvaluation
