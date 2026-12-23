import HearingTetrahedra.Wave.PeriodicTrace.ChainTrace

/-!
# The Dirichlet trace as a chain trace

The eigenmodes of a Dirichlet eigenbasis with the counting measure form a regular family of
modes. The chain with this family in every gap has the marked trace of the Dirichlet half-wave
group.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff ComplexConjugate ENNReal
open HearingTetrahedra.TetraGram HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.PeriodicTrace

variable {m : ℕ}

/-- The eigenmodes of a Dirichlet eigenbasis with the counting measure. -/
def eigenGap {U : Opens Point} (B : DirichletEigenbasis U) : GapModes where
  measure := (Measure.dirac 0).prod Measure.count
  sigmaFinite := inferInstance
  mode a := eigenModes B a.2
  frequency a := eigenFrequency B a.2
  measurable_mode := by
    have h : Measurable fun q : ℕ × Point => eigenModes B q.1 q.2 :=
      measurable_from_prod_countable_right fun n =>
        (Lp.stronglyMeasurable (B.basis n : Ambient ℂ)).measurable
    exact h.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  measurable_frequency := (measurable_of_countable (eigenFrequency B)).comp measurable_snd
  frequency_nonneg _ := Real.sqrt_nonneg _

private theorem embed_measurable : Measurable (Prod.mk (0 : Point) : ℕ → ModeIndex) :=
  measurable_prodMk_left

private theorem embed_embedding : MeasurableEmbedding (Prod.mk (0 : Point) : ℕ → ModeIndex) :=
  .of_measurable_inverse embed_measurable (by
    have : range (Prod.mk (0 : Point) : ℕ → ModeIndex) = ({0} : Set Point) ×ˢ univ := by
      ext ⟨x, n⟩
      simp [eq_comm]
    rw [this]
    exact (measurableSet_singleton 0).prod .univ) measurable_snd fun _ => rfl

private theorem eigen_measure {U : Opens Point} (B : DirichletEigenbasis U) :
    (eigenGap B).measure = Measure.map (Prod.mk (0 : Point)) Measure.count :=
  Measure.dirac_prod _

/-- Integrability over the eigenmodes is absolute summability. -/
theorem integrable_eigenGap {U : Opens Point} (B : DirichletEigenbasis U) (g : ModeIndex → ℝ) :
    Integrable g (eigenGap B).measure ↔ Summable fun n => ‖g (0, n)‖ := by
  rw [eigen_measure, embed_embedding.integrable_map_iff, integrable_count_iff]
  rfl

private theorem norm_sq_integrable {U : Opens Point} (B : DirichletEigenbasis U) (n : ℕ) :
    Integrable fun x => ‖eigenModes B n x‖ ^ 2 := by
  have h := ((orthonormal_eigenModes B).memLp n).integrable_norm_pow (by norm_num)
  simpa using h

private theorem norm_sq_integral {U : Opens Point} (B : DirichletEigenbasis U) (n : ℕ) :
    ∫ x, ‖eigenModes B n x‖ ^ 2 = 1 := by
  have h := (orthonormal_eigenModes B).orth n n
  have he : (fun x => eigenModes B n x * conj (eigenModes B n x)) =
      fun x => ((‖eigenModes B n x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [he, integral_complex_ofReal, if_pos rfl] at h
  exact_mod_cast h

private theorem summable_resolvent {freq : ℕ → ℝ} (hg : CubicGrowth freq) :
    Summable fun n => ((1 + freq n ^ 2) ^ 3)⁻¹ := by
  obtain ⟨A, hA, hg⟩ := hg
  have hs : Summable fun n : ℕ => A ^ 2 * (1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left _
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_nat_add_iff 1).mp ((summable_nat_add_iff 1).mpr
      (hs.add (summable_of_hasFiniteSupport (f := fun n : ℕ => if n = 0 then (1 : ℝ) else 0)
        ((finite_singleton 0).subset fun n hn => by
          by_contra h
          exact hn (if_neg h))))))
  by_cases hn : n = 0
  · subst hn
    have : ((1 + freq 0 ^ 2) ^ 3)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg (freq 0)]))
    simpa using this
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    obtain ⟨h0, h1⟩ := hg n
    have h2 : (n : ℝ) ^ 2 ≤ A ^ 2 * (1 + freq n ^ 2) ^ 3 := by
      calc
        _ ≤ (A * freq n ^ 3) ^ 2 := pow_le_pow_left₀ hn0.le h1 2
        _ = A ^ 2 * (freq n ^ 2) ^ 3 := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (by positivity) (by linarith) 3
    simp only [if_neg hn, add_zero]
    rw [mul_one_div, inv_le_comm₀ (by positivity) (by positivity), inv_div,
      div_le_iff₀ (by positivity)]
    linarith

/-- The eigenmodes of a nondegenerate tetrahedron form a regular family. -/
theorem regular_eigenGap {v : Fin 4 → Point}
    (B : DirichletEigenbasis (tetrahedronInterior v)) : (eigenGap B).Regular := by
  refine ⟨fun a R => (norm_sq_integrable B a.2).integrableOn, fun R => ?_, fun u hu _ => ?_⟩
  · rw [integrable_eigenGap]
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (summable_resolvent (cubicGrowth_eigenFrequency B))
    have h1 : (eigenGap B).mass R (0, n) ≤ 1 := by
      rw [← norm_sq_integral B n]
      exact setIntegral_le_integral (norm_sq_integrable B n) (.of_forall fun x => by positivity)
    rw [Real.norm_of_nonneg (mul_nonneg ((eigenGap B).mass_nonneg R _) (by positivity))]
    exact mul_le_of_le_one_left (by positivity) h1
  · rw [integrable_eigenGap]
    have ho : Orthonormal ℂ fun n => (B.basis n : Ambient ℂ) :=
      B.basis.orthonormal.comp_linearIsometry (Submodule.subtypeₗᵢ _)
    apply (ho.inner_products_summable (hu.toLp u)).congr fun n => ?_
    rw [Real.norm_of_nonneg (by positivity), L2.inner_def]
    congr 2
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, mul_comm]
    rfl

private theorem term_eq {f : ℕ → Point → ℂ} (freq : ℕ → ℝ) {w : MarkedPoint m → ℂ}
    (h : JointTest w) (k : ℝ) (n : Fin (m + 1) → ℕ) {R : ℝ}
    (hR : ∀ z : MarkedPoint m, w z ≠ 0 → z.1 ∈ positionBox m R)
    (hK : IntegrableOn (modeKernel f n) (positionBox m R)) :
    cyclicMode f freq w k n = (1 / (2 * Real.pi) : ℂ) *
      ∫ x, modeKernel f n x * delayTransform w (fun j => k - freq (n j)) x := by
  let l : Fin (m + 1) → ℝ := fun j => k - freq (n j)
  obtain ⟨M, hM⟩ := h.2.exists_bound_of_continuous h.1.continuous
  let S : Set (Fin (m + 1) → ℝ) := Prod.snd '' tsupport w
  have hS : IsCompact S := h.2.isCompact.image continuous_snd
  have hbox : MeasurableSet (positionBox m R) :=
    MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hi : Integrable (S.indicator fun _ => (1 : ℂ)) :=
    (integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_lt_top.ne)
  have hH := ((integrable_indicator_iff hbox).mpr hK).mul_prod hi
  have hint : Integrable (fun z : MarkedPoint m => w z * (modeKernel f n z.1 * delayPhase l z.2))
      ((volume : Measure (Fin (m + 1) → Point)).prod volume) := by
    have h1 := hH.bdd_mul (c := M) (f := fun z : MarkedPoint m => w z * delayPhase l z.2)
      ((h.1.continuous.mul (continuous_delayPhase.comp
        (f := fun z : MarkedPoint m => (l, z.2)) (by fun_prop))).aestronglyMeasurable)
      (.of_forall fun z => by
        change ‖w z * delayPhase l z.2‖ ≤ M
        rw [norm_mul, norm_delayPhase, mul_one]
        exact hM z)
    refine h1.congr (.of_forall fun z => ?_)
    by_cases hz : w z = 0
    · simp [hz]
    · have h2 : z.1 ∈ positionBox m R := hR z hz
      have h3 : z.2 ∈ S := ⟨z, subset_tsupport w hz, rfl⟩
      simp only [indicator_of_mem h2, indicator_of_mem h3]
      ring
  rw [cyclicMode, Measure.volume_eq_prod, integral_prod _ hint]
  congr 2
  funext x
  rw [delayTransform, ← integral_const_mul]
  congr 1
  funext s
  ring

/-- The marked trace of the Dirichlet half-wave group is the trace of the chain of its
eigenmodes. -/
theorem chainTrace_eigenGap {v : Fin 4 → Point} (B : DirichletEigenbasis (tetrahedronInterior v))
    {w : MarkedPoint m → ℂ} (h : JointTest w) (k : ℝ) :
    chainTrace (fun _ : Fin (m + 1) => eigenGap B) w k =
      cyclicTrace (eigenModes B) (eigenFrequency B) w k := by
  let F : Fin (m + 1) → GapModes := fun _ => eigenGap B
  have hF : ∀ j, (F j).Regular := fun _ => regular_eigenGap B
  let e : (Fin (m + 1) → ℕ) → Fin (m + 1) → ModeIndex := fun n j => (0, n j)
  have hem : Measurable e := measurable_pi_lambda _ fun j =>
    embed_measurable.comp (measurable_pi_apply j)
  have hpi : (Measure.pi fun _ : Fin (m + 1) => (Measure.count : Measure ℕ)) = Measure.count := by
    apply Measure.ext_of_singleton
    intro n
    rw [Measure.pi_singleton]
    simp
  have hmeas : chainMeasure F = Measure.map e Measure.count := by
    have hs : ∀ _ : Fin (m + 1),
        SigmaFinite (Measure.map (Prod.mk (0 : Point)) (Measure.count : Measure ℕ)) := fun _ => by
      rw [← eigen_measure B]
      infer_instance
    have hp := Measure.pi_map_pi (hμ := hs)
      (μ := fun _ : Fin (m + 1) => (Measure.count : Measure ℕ))
      (f := fun _ => (Prod.mk (0 : Point) : ℕ → ModeIndex))
      fun _ => embed_measurable.aemeasurable
    have hF1 : (fun j => (F j).measure) = fun _ =>
        Measure.map (Prod.mk (0 : Point)) (Measure.count : Measure ℕ) :=
      funext fun _ => eigen_measure B
    rw [chainMeasure, hF1, ← hpi]
    exact hp.symm
  have hint := integrable_chainMode hF h ∅ k
  have hsm := (measurable_chainMode F h ∅ k).aestronglyMeasurable (μ := chainMeasure F)
  rw [hmeas] at hint hsm
  have hcount := (integrable_map_measure hsm hem.aemeasurable).mp hint
  obtain ⟨R, _, hR⟩ := h.exists_box
  change signedTrace F ∅ w k = _
  rw [signedTrace, hmeas, integral_map hem.aemeasurable hsm]
  change ∫ n, ((fun n => chainMode F w (signedFrequency F ∅ k n) n) ∘ e) n ∂Measure.count = _
  rw [integral_countable hcount, cyclicTrace]
  refine tsum_congr fun n => ?_
  have hK : IntegrableOn (modeKernel (eigenModes B) n) (positionBox m R) :=
    integrableOn_chainKernel hF (e n) R
  rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    term_eq (eigenFrequency B) h k n hR hK]
  simp only [Function.comp, chainMode]
  rfl

end HearingTetrahedra.Wave.PeriodicTrace
