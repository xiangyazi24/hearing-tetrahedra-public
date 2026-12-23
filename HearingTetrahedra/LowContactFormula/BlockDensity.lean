import HearingTetrahedra.LowContactFormula.StepSeries

/-!
# The density of a block between its walls

At strict drifts the series over all places and all steps of the window is the record moment of
the block.  Its extension to complex drifts is analytic.
-/

noncomputable section

open Finset MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm GermFormula.BlockAmplitude

/-- A series over steps and places, summed first over the places. -/
theorem tendsto_sum_steps {α : Type*} {f : ℕ × α → ℝ} (hf : Summable f) :
    (∀ K : ℕ, Summable fun a => ∑ k ∈ range (K + 1), f (k, a)) ∧
      Tendsto (fun K : ℕ => ∑' a, ∑ k ∈ range (K + 1), f (k, a)) atTop (𝓝 (∑' t, f t)) := by
  have h0 (k : ℕ) : Summable fun a => f (k, a) := hf.prod_factor k
  refine ⟨fun K => summable_sum fun k _ => h0 k, ?_⟩
  have h1 := (hf.hasSum.prod_fiberwise fun k => (h0 k).hasSum).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  refine h1.congr fun K => ?_
  exact (Summable.tsum_finsetSum fun k _ => h0 k).symm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- The record moment of a block. -/
def blockDensity (p : I) (b : I → V) (w : V) : ℝ :=
  (blockMoment univ p b 1 ((2 : ℝ) • (w + ∑ i, b i)) ((2 : ℝ) • w)).toReal

/-- A drift is strict if the exponents of all proper sets of labels are negative. -/
def IsStrict (b : I → V) (w : V) : Prop :=
  ∀ J : Finset I, J.Nonempty → J ≠ univ → subsetExponent b w J < 0

omit [FiniteDimensional ℝ V] in
/-- A strict drift has a positive margin: all exponents of proper sets are at most `-μ`. -/
theorem IsStrict.exists_margin {b : I → V} {w : V} (h : IsStrict b w) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧
      ∀ J : Finset I, J.Nonempty → J ≠ univ → subsetExponent b w J ≤ -μ := by
  have h1 : ∀ J : Finset I, ∀ᶠ μ in 𝓝[>] (0 : ℝ), J.Nonempty → J ≠ univ →
      subsetExponent b w J ≤ -μ := fun J => by
    by_cases h2 : J.Nonempty ∧ J ≠ univ
    · filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr (h J h2.1 h2.2))] with μ hμ _ _
      linarith [hμ.2]
    · exact Eventually.of_forall fun μ a₁ a₂ => absurd ⟨a₁, a₂⟩ h2
  obtain ⟨μ, h2, h3⟩ :=
    ((eventually_all.mpr h1).and (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  exact ⟨μ, h3.1, h3.2, h2⟩

/-- **The windowed sums converge to the density.** -/
theorem tendsto_blockSum (p : I) {b : I → V} (hb : ∀ i, b i ≠ 0) {w : V}
    (hcrit : subsetExponent b w univ = 0) (hs : IsStrict b w) :
    (∀ K : ℕ, Summable fun g : Pinned p => blockTerm K b w g.1) ∧
      Tendsto (fun K : ℕ => ∑' g : Pinned p, blockTerm K b w g.1) atTop
        (𝓝 (blockDensity p b w)) := by
  obtain ⟨μ, hμ, hμ1, hJ⟩ := hs.exists_margin
  obtain ⟨C, c, hC, hc, h⟩ := exists_blockSum_error p hb ‖w‖
  obtain ⟨-, h1⟩ := h w le_rfl hcrit μ hμ hμ1 hJ
  refine ⟨fun K => (h1 K).1, ?_⟩
  have hP : 0 < μ ^ Fintype.card I := by positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun K : ℕ => (μ ^ Fintype.card I)⁻¹ * (C * Real.exp (-(c * K)))) atTop
      (𝓝 0) := by
    have h3 : Tendsto (fun K : ℕ => Real.exp (-(c * K))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
    simpa using (h3.const_mul C).const_mul (μ ^ Fintype.card I)⁻¹
  refine squeeze_zero (fun _ => norm_nonneg _) (fun K => ?_) h2
  rw [← div_eq_inv_mul, le_div_iff₀' hP, Real.norm_eq_abs]
  exact (h1 K).2

/-- The signed step. -/
def signedStep (b : I → V) (w : V) (k : ℕ) (g : I → ℤ) : ℝ := stepSign k * stepMoment b w g k

omit [DecidableEq I] in
/-- Without a restriction, the selected step is the signed step. -/
theorem selectedStep_univ (p : I) (b : I → V) (w : V) (t : ℕ × Pinned p) :
    selectedStep p Set.univ b w t = signedStep b w t.1 t.2.1 := by
  rw [selectedStep, Set.indicator_univ, signedStep]

variable {e : Fin 2 → V}

/-- The full series converges at strict drifts, and its sum is the density. -/
theorem summable_step (p : I) {b : I → V} (hb : ∀ i, b i ≠ 0) (w : V) (he : Orthonormal ℝ e)
    (hcrit : ∀ x, subsetExponent b (w + frameShift e x) univ = 0) {x : ℝ × ℝ}
    (hs : IsStrict b (w + frameShift e x)) :
    Summable (fun t : ℕ × Pinned p => signedStep b (w + frameShift e x) t.1 t.2.1) ∧
      ∑' t : ℕ × Pinned p, signedStep b (w + frameShift e x) t.1 t.2.1 =
        blockDensity p b (w + frameShift e x) := by
  obtain ⟨δ, hδ, h⟩ := exists_selected_series p hb w he hcrit ∅ (x₀ := x)
    (fun J h1 h2 _ => hs J h1 h2) fun h1 => absurd h1 not_nonempty_empty
  have h1 := ((h Set.univ fun t _ h1 => absurd h1 not_nonempty_empty).2 x.1 x.2
    (by rw [sub_self, abs_zero]; exact hδ.le) (by rw [sub_self, abs_zero]; exact hδ.le)).1
  have h2 : Summable (fun t : ℕ × Pinned p => signedStep b (w + frameShift e x) t.1 t.2.1) :=
    h1.congr fun t => selectedStep_univ p b _ t
  refine ⟨h2, ?_⟩
  refine tendsto_nhds_unique (tendsto_sum_steps h2).2 ?_
  refine (tendsto_blockSum p hb (hcrit x) hs).2.congr fun K => tsum_congr fun g => ?_
  exact (sum_step (hcrit x) g.1 K).symm

/-- The density of a block at complex drifts. -/
def densityExtension (p : I) (b : I → V) (w : V) (e : Fin 2 → V) : ℂ × ℂ → ℂ :=
  selectedSeries p Set.univ b w e

/-- **The density of a block is analytic between its walls.** -/
theorem analyticAt_densityExtension (p : I) {b : I → V} (hb : ∀ i, b i ≠ 0) (w : V)
    (he : Orthonormal ℝ e) (hcrit : ∀ x, subsetExponent b (w + frameShift e x) univ = 0)
    {x₀ : ℝ × ℝ} (hs : IsStrict b (w + frameShift e x₀)) :
    AnalyticAt ℂ (densityExtension p b w e) (x₀.1, x₀.2) ∧
      densityExtension p b w e (x₀.1, x₀.2) = (blockDensity p b (w + frameShift e x₀) : ℂ) := by
  obtain ⟨δ, hδ, h⟩ := exists_selected_series p hb w he hcrit ∅ (x₀ := x₀)
    (fun J h1 h2 _ => hs J h1 h2) fun h1 => absurd h1 not_nonempty_empty
  obtain ⟨h1, h2⟩ := h Set.univ fun t _ h1 => absurd h1 not_nonempty_empty
  refine ⟨h1, ((h2 x₀.1 x₀.2 (by rw [sub_self, abs_zero]; exact hδ.le)
    (by rw [sub_self, abs_zero]; exact hδ.le)).2).trans ?_⟩
  rw [tsum_congr fun t => selectedStep_univ p b _ t, (summable_step p hb w he hcrit hs).2]

end HearingTetrahedra.LowContactFormula
