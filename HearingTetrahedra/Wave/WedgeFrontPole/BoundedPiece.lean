import HearingTetrahedra.Wave.WedgeFrontKernel.SheetDirections
import HearingTetrahedra.Wave.WedgeFrontPole.PoleBound

/-!
# Integration of bounded functions over pairs of directions

At an optical azimuth the averaged integrand of the front is bounded and measurable with compact
support, but it is not continuous. Fubini's theorem and the substitution of the sines of the
latitude and of the longitudes hold for such functions.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation
open HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.WedgeFrontPole

/-- A bounded measurable function that vanishes off a compact set. -/
structure BoundedPiece {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (f : X → ℂ) :
    Prop where
  /-- The function is measurable. -/
  measurable : Measurable f
  /-- The function is bounded. -/
  bounded : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C
  /-- The function vanishes off a compact set. -/
  compact : ∃ S : Set X, IsCompact S ∧ ∀ x, x ∉ S → f x = 0

section General

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Such a function is integrable. -/
theorem BoundedPiece.integrable [T2Space X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f : X → ℂ} (h : BoundedPiece f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := h.bounded
  obtain ⟨S, hS, h0⟩ := h.compact
  exact integrable_of_bounded h.measurable hC hS h0

/-- A continuous function with compact support is such a function. -/
theorem BoundedPiece.of_continuous {f : X → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    BoundedPiece f :=
  ⟨hf.measurable, hc.exists_bound_of_continuous hf, tsupport f, hc.isCompact, fun _ hx =>
    image_eq_zero_of_notMem_tsupport hx⟩

/-- Composition with a map that has a continuous left inverse. -/
theorem BoundedPiece.comp {f : X → ℂ} (h : BoundedPiece f) {m : Y → X} {n : X → Y}
    (hm : Continuous m) (hn : Continuous n) (hnm : ∀ y, n (m y) = y) :
    BoundedPiece fun y => f (m y) := by
  obtain ⟨C, hC⟩ := h.bounded
  obtain ⟨S, hS, h0⟩ := h.compact
  exact ⟨h.measurable.comp hm.measurable, ⟨C, fun y => hC _⟩, n '' S, hS.image hn, fun y hy =>
    h0 _ fun hy' => hy ⟨_, hy', hnm y⟩⟩

end General

/-- The iterated integral over three variables. -/
theorem BoundedPiece.integral_iterated {f : Direction → ℂ} (h : BoundedPiece f) :
    ∫ q, f q = ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, f (a, b, c) := by
  have h1 : ∫ q, f q = ∫ a : ℝ, ∫ w : ℝ × ℝ, f (a, w) := integral_prod f h.integrable
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have h2 : BoundedPiece fun w : ℝ × ℝ => f (a, w) :=
    h.comp (m := fun w : ℝ × ℝ => (a, w)) (by fun_prop) continuous_snd fun _ => rfl
  exact integral_prod (fun w : ℝ × ℝ => f (a, w)) h2.integrable

/-- The iterated integral with the first variable innermost. -/
theorem BoundedPiece.integral_first {f : Direction → ℂ} (h : BoundedPiece f) :
    ∫ q, f q = ∫ b : ℝ, ∫ c : ℝ, ∫ a : ℝ, f (a, b, c) := by
  have h1 : ∫ q, f q = ∫ w : ℝ × ℝ, ∫ a : ℝ, f (a, w) := integral_prod_symm f h.integrable
  have h2 : Integrable fun w : ℝ × ℝ => ∫ a : ℝ, f (a, w) := h.integrable.integral_prod_right
  rw [h1]
  exact integral_prod (fun w : ℝ × ℝ => ∫ a : ℝ, f (a, w)) h2

/-- The coordinates of a pair of directions as a triple. -/
theorem integral_coordinates (F : (Fin 3 → ℝ) → ℂ) :
    ∫ d, F d = ∫ q : Direction, F ![q.1, q.2.1, q.2.2] := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h2 := (volume_preserving_finTwoArrow ℝ).symm
  have h3 : MeasurePreserving (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ)).symm)
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    (MeasurePreserving.id volume).prod h2
  have h4 : ∫ d, F d = ∫ w : ℝ × (Fin 2 → ℝ),
      F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm w) :=
    (h1.integral_comp (MeasurableEquiv.measurableEmbedding _) F).symm
  have h5 : ∫ w : ℝ × (Fin 2 → ℝ),
      F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm w) =
        ∫ q : ℝ × (ℝ × ℝ), F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
          (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ)).symm q)) :=
    (h3.integral_comp ((MeasurableEmbedding.id).prodMap
      (MeasurableEquiv.measurableEmbedding _)) fun w =>
        F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm w)).symm
  have h6 (q : ℝ × (ℝ × ℝ)) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
      (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ)).symm q) = ![q.1, q.2.1, q.2.2] := by
    funext i
    fin_cases i <;> rfl
  rw [h4, h5]
  simp only [h6]

/-- The triple of coordinates depends continuously on them. -/
theorem continuous_triple : Continuous fun q : Direction => (![q.1, q.2.1, q.2.2] : Fin 3 → ℝ) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

/-- An integral over pairs of directions in spherical coordinates. -/
theorem BoundedPiece.integral_sines {F : (Fin 3 → ℝ) → ℂ} (h : BoundedPiece F)
    (h0 : ∀ d, ¬(0 < 1 - d 0 ^ 2 - d 1 ^ 2 ∧ 0 < 1 - d 0 ^ 2 - d 2 ^ 2) → F d = 0) :
    ∫ d, F d = ∫ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ∫ α in Ioo (-(Real.pi / 2)) (Real.pi / 2), ∫ α' in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        ((Real.cos θ * (Real.cos θ * Real.cos α) * (Real.cos θ * Real.cos α') : ℝ) : ℂ) *
          F (sinePoint θ α α') := by
  have h9 : Continuous fun d : Fin 3 → ℝ => ((d 0, d 1, d 2) : Direction) := by fun_prop
  rw [integral_coordinates, (h.comp continuous_triple h9 fun _ => rfl).integral_iterated]
  have hz (s t u : ℝ) (h : ¬(0 < 1 - s ^ 2 - t ^ 2 ∧ 0 < 1 - s ^ 2 - u ^ 2)) :
      F ![s, t, u] = 0 := h0 _ (by simpa using h)
  rw [integral_sine one_pos fun s hs1 => ?_]
  · refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    have hsq := Real.sin_sq_add_cos_sq θ
    have hout (t : ℝ) (ht : Real.cos θ ≤ |t|) : ¬0 < 1 - Real.sin θ ^ 2 - t ^ 2 := by
      have h1 : Real.cos θ ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ hcos.le ht 2
      linarith
    simp only [one_mul]
    rw [integral_sine hcos fun t ht => ?_, ← integral_const_mul]
    · refine setIntegral_congr_fun measurableSet_Ioo fun α _ => ?_
      rw [integral_sine hcos fun u hu => hz _ _ _ fun h => hout u hu h.2,
        ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun α' _ => ?_
      simp only [sinePoint]
      push_cast
      ring
    · have h2 (u : ℝ) : F ![Real.sin θ, t, u] = 0 := hz _ _ _ fun h => hout t ht h.1
      simp only [h2, integral_zero]
  · have h2 (t u : ℝ) : F ![s, t, u] = 0 := by
      refine hz _ _ _ fun h => ?_
      have h3 : 1 ≤ s ^ 2 := by
        rw [← sq_abs s]
        nlinarith
      nlinarith [h.1, sq_nonneg t]
    simp only [h2, integral_zero]

/-- An integral over directions in spherical coordinates. -/
theorem BoundedPiece.integral_sine_pair {F : ℝ × ℝ → ℂ} (h : BoundedPiece F)
    (h0 : ∀ p : ℝ × ℝ, ¬0 < 1 - p.1 ^ 2 - p.2 ^ 2 → F p = 0) :
    ∫ p, F p = ∫ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ∫ α in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        ((Real.cos θ * (Real.cos θ * Real.cos α) : ℝ) : ℂ) *
          F (Real.sin θ, Real.cos θ * Real.sin α) := by
  have h1 : ∫ p, F p = ∫ s : ℝ, ∫ t : ℝ, F (s, t) := integral_prod F h.integrable
  rw [h1, integral_sine one_pos fun s hs1 => ?_]
  · refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    simp only [one_mul]
    rw [integral_sine hcos fun t ht => ?_, ← integral_const_mul]
    · refine setIntegral_congr_fun measurableSet_Ioo fun α _ => ?_
      push_cast
      ring
    · refine h0 _ fun h2 => ?_
      have h3 : Real.cos θ ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ hcos.le ht 2
      have hsq := Real.sin_sq_add_cos_sq θ
      simp only at h2
      linarith
  · have h2 (t : ℝ) : F (s, t) = 0 := by
      refine h0 _ fun h => ?_
      have h3 : 1 ≤ s ^ 2 := by
        rw [← sq_abs s]
        nlinarith
      simp only at h
      nlinarith [sq_nonneg t]
    simp only [h2, integral_zero]

end HearingTetrahedra.Wave.WedgeFrontPole
