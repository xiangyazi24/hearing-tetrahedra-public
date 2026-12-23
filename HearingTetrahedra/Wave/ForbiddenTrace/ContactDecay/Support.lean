import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Wave
import HearingTetrahedra.Wave.ForbiddenTrace.FiniteSpeed
import HearingTetrahedra.Wave.ForbiddenTrace.MarkedWeakTrace

/-! # Supports in the form domain and finite speed

Elements of the form domain of a bounded open set come from the energy space. The wave
cosine of a function that vanishes off a ball vanishes off every ball whose radius is
larger by more than the time. -/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology InnerProductSpace ComplexConjugate Distributions ContDiff
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open PeriodicTrace LocalModel
open ForbiddenArc

/-- A square integrable field that vanishes almost everywhere off a set. -/
def Off {V : Type*} [NormedAddCommGroup V] (p : Ambient V) (S : Set Point) : Prop :=
  ∀ᵐ x : Point, x ∉ S → p x = 0

theorem Off.mono {V : Type*} [NormedAddCommGroup V] {p : Ambient V} {S S' : Set Point}
    (h : Off p S) (hS : S ⊆ S') : Off p S' := by
  filter_upwards [h] with x hx hx' using hx fun h' => hx' (hS h')

/-- Only the values on the support of the first factor matter. -/
theorem Off.inner_congr {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {p q q' : Ambient V} {S : Set Point} (h : Off p S)
    (hq : ∀ᵐ x : Point, x ∈ S → q x = q' x) : ⟪p, q⟫_ℂ = ⟪p, q'⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h, hq] with x h1 h2
  by_cases hx : x ∈ S
  · rw [h2 hx]
  · rw [h1 hx, inner_zero_left, inner_zero_left]

variable {U : Opens Point}

/-- The norm in the closed range is the norm of the value. -/
theorem norm_toClosedRange {X Y : Type*} [AddCommGroup X] [Module ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (A : X →ₗ[ℂ] Y) (x : X) : ‖toClosedRange A x‖ = ‖A x‖ := rfl

/-- A bound on a dense set of pairs. -/
theorem norm_le_of_mem_closure {D X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (a : D → X) (b : D → Y) {C : ℝ} (h : ∀ d, ‖a d‖ ≤ C * ‖b d‖) {x : X} {y : Y}
    (hx : (x, y) ∈ closure (range fun d => (a d, b d))) : ‖x‖ ≤ C * ‖y‖ := by
  have hc : IsClosed {z : X × Y | ‖z.1‖ ≤ C * ‖z.2‖} :=
    isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm)
  refine closure_minimal ?_ hc hx
  rintro _ ⟨d, rfl⟩
  exact h d

/-- The Poincaré inequality on the form domain. -/
theorem InForm.exists_norm_le (hU : Bornology.IsBounded (U : Set Point)) :
    ∃ C : ℝ, ∀ (q : Ambient ℂ) (Q : Ambient Jet), InForm U q Q → ‖q‖ ≤ C * ‖Q‖ := by
  obtain ⟨C, hC⟩ := core_poincare U hU
  refine ⟨C, fun q Q hq => norm_le_of_mem_closure (testLp U) (gradientLp U) (fun f => ?_) hq⟩
  have h := hC f
  rwa [norm_toClosedRange, norm_toClosedRange] at h

/-- Elements of the form domain come from the energy space. -/
theorem InForm.exists_energy (hU : Bornology.IsBounded (U : Set Point)) {q : Ambient ℂ}
    {Q : Ambient Jet} (hq : InForm U q Q) :
    ∃ v : Energy U, ((inclusion U v : Physical U) : Ambient ℂ) = q ∧ (v : Ambient Jet) = Q := by
  have hQ : Q ∈ (gradientLp U).range.topologicalClosure := by
    refine closure_mono ?_ (map_mem_closure continuous_snd hq (t := range (gradientLp U)) ?_)
    · exact (LinearMap.coe_range (gradientLp U)).ge
    · rintro _ ⟨f, rfl⟩
      exact ⟨f, rfl⟩
  refine ⟨⟨Q, hQ⟩, ?_, rfl⟩
  obtain ⟨C, hC⟩ := InForm.exists_norm_le hU
  have h1 := (inForm_energy hU ⟨Q, hQ⟩).add (hq.smul (-1))
  have h2 := hC _ _ h1
  have h3 : Q + (-1 : ℂ) • Q = 0 := by rw [neg_one_smul, add_neg_cancel]
  rw [show ((⟨Q, hQ⟩ : Energy U) : Ambient Jet) = Q from rfl, h3, norm_zero, mul_zero,
    norm_le_zero_iff, neg_one_smul, add_neg_eq_zero] at h2
  exact h2

/-- The gradient of an element of the form domain is unique. -/
theorem InForm.gradient_eq {q : Ambient ℂ} {Q Q' : Ambient Jet} (h : InForm U q Q)
    (h' : InForm U q Q') : Q = Q' := Lp.ext (gradient_ae_unique h h')

/-- The cosine pairing is the pairing with the wave cosine. -/
theorem cosinePairing_eq_inner (hU : Bornology.IsBounded (U : Set Point))
    (B : DirichletEigenbasis U) (u : Physical U) (z : Ambient ℂ) {f g : Point → ℂ}
    (hf : ((u : Ambient ℂ) : Point → ℂ) =ᵐ[volume] f) (hg : (z : Point → ℂ) =ᵐ[volume] g)
    (t : ℝ) : (eigenGap B).cosinePairing t f g =
      ⟪z, (((dirichletForm B hU).cosWave t u : Physical U) : Ambient ℂ)⟫_ℂ := by
  let M := dirichletForm B hU
  have hfm : MemLp f 2 volume := (Lp.memLp (u : Ambient ℂ)).ae_eq hf
  have hgm : MemLp g 2 volume := (Lp.memLp z).ae_eq hg
  have hcoef (w : Ambient ℂ) (g : Point → ℂ) (hg : (w : Point → ℂ) =ᵐ[volume] g) (n : ℕ) :
      (eigenGap B).coefficient g (0, n) = ⟪((B.basis n : Physical U) : Ambient ℂ), w⟫_ℂ := by
    rw [L2.inner_def, GapModes.coefficient]
    refine integral_congr_ae ?_
    filter_upwards [hg] with y hy
    rw [RCLike.inner_apply', hy]
    rfl
  let a : ℕ → ℂ := fun n => (Real.cos (eigenFrequency B n * t) : ℂ) *
    (⟪((B.basis n : Physical U) : Ambient ℂ), (u : Ambient ℂ)⟫_ℂ *
      ⟪z, ((B.basis n : Physical U) : Ambient ℂ)⟫_ℂ)
  have hterm (n : ℕ) : (Real.cos ((eigenGap B).frequency (0, n) * t) : ℂ) *
      ((eigenGap B).coefficient f (0, n) * conj ((eigenGap B).coefficient g (0, n))) = a n := by
    rw [hcoef _ f hf, hcoef z g hg, conj_inner]
    rfl
  have hsum : HasSum a ⟪z, ((M.cosWave t u : Physical U) : Ambient ℂ)⟫_ℂ :=
    M.hasSum_inner_cosWave ((testLp (V := ℂ) U).range.topologicalClosure).subtypeL z t u
  have hint : Integrable (fun b => (Real.cos ((eigenGap B).frequency b * t) : ℂ) *
      ((eigenGap B).coefficient f b * conj ((eigenGap B).coefficient g b)))
      (eigenGap B).measure := by
    refine (integrable_norm_iff ?_).mp ((integrable_eigenGap B _).mpr ?_)
    · exact (Complex.continuous_ofReal.measurable.comp (Real.continuous_cos.measurable.comp
        ((eigenGap B).measurable_frequency.mul_const t))).aestronglyMeasurable.mul
        ((measurable_coefficient (eigenGap B) hfm).mul
          (Complex.continuous_conj.comp_aestronglyMeasurable
            (measurable_coefficient (eigenGap B) hgm)))
    · refine hsum.summable.norm.congr fun n => ?_
      rw [norm_norm, hterm]
  rw [GapModes.cosinePairing, integral_eigenGap B hint, ← hsum.tsum_eq]
  exact tsum_congr hterm

/-- Finite speed for the wave cosine of a function that vanishes off a ball. -/
theorem Off.cosWave (hU : Bornology.IsBounded (U : Set Point)) (B : DirichletEigenbasis U)
    {u : Physical U} {x₀ : Point} {r T ρ : ℝ} (hu : Off (u : Ambient ℂ) (Metric.closedBall x₀ r))
    (hρ : r + T < ρ) {t : ℝ} (ht : |t| ≤ T) :
    Off (((dirichletForm B hU).cosWave t u : Physical U) : Ambient ℂ)
      (Metric.closedBall x₀ ρ) := by
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  let y : Physical U := (dirichletForm B hU).cosWave t u
  obtain ⟨R, hR⟩ := hU.subset_closedBall (0 : Point)
  let S : Set Point := (Metric.closedBall x₀ ρ)ᶜ ∩ Metric.closedBall 0 R
  have hS : MeasurableSet S := (Metric.isClosed_closedBall.measurableSet.compl).inter
    Metric.isClosed_closedBall.measurableSet
  let f : Point → ℂ := (Metric.closedBall x₀ r).indicator ((u : Ambient ℂ) : Point → ℂ)
  let g : Point → ℂ := S.indicator ((y : Ambient ℂ) : Point → ℂ)
  have hf : ((u : Ambient ℂ) : Point → ℂ) =ᵐ[volume] f := by
    filter_upwards [hu] with x hx
    by_cases h : x ∈ Metric.closedBall x₀ r
    · simp [f, h]
    · simp only [f, indicator_of_notMem h, hx h]
  have hgm : MemLp g 2 volume := (Lp.memLp (y : Ambient ℂ)).indicator hS
  have h0 : (eigenGap B).cosinePairing |t| f g = 0 := by
    refine cosinePairing_eq_zero_of_far hU B (isCompact_closedBall x₀ r) hT
      (show T < ρ - r by linarith) ((Lp.memLp (u : Ambient ℂ)).ae_eq hf) hgm
      Set.support_indicator_subset (fun z hz => ?_)
      ⟨R, Set.support_indicator_subset.trans inter_subset_right⟩ ⟨abs_nonneg t, ht⟩
    apply indicator_of_notMem
    intro h
    apply h.1
    obtain ⟨w, hw, hzw⟩ := Metric.mem_thickening_iff.mp hz
    have h1 := dist_triangle z w x₀
    have h2 := Metric.mem_closedBall.mp hw
    exact Metric.mem_closedBall.mpr (by linarith)
  rw [cosinePairing_eq_inner hU B u (hgm.toLp g) hf hgm.coeFn_toLp] at h0
  have hcos : (dirichletForm B hU).cosWave |t| u = y := by
    change (dirichletForm B hU).cosWave |t| u = (dirichletForm B hU).cosWave t u
    apply (dirichletForm B hU).basis.repr.injective
    ext n
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
      DiscreteForm.inner_cosWave, DiscreteForm.inner_cosWave]
    congr 2
    rw [← Real.cos_abs, abs_mul, abs_abs, ← abs_mul, Real.cos_abs]
  rw [hcos] at h0
  have h1 : ⟪hgm.toLp g, (y : Ambient ℂ)⟫_ℂ = ⟪hgm.toLp g, hgm.toLp g⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hgm.coeFn_toLp] with x hx
    rw [hx]
    by_cases h : x ∈ S
    · simp [g, h]
    · simp only [g, indicator_of_notMem h, inner_zero_left]
  rw [h1, inner_self_eq_zero] at h0
  have h2 : g =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hgm.coeFn_toLp, Lp.coeFn_zero (E := ℂ) (p := 2)
      (μ := (volume : Measure Point))] with x e1 e2
    rw [← e1, h0, e2]
    rfl
  filter_upwards [h2, physical_ae_zero y] with x e1 e2 hx
  by_cases h : x ∈ Metric.closedBall (0 : Point) R
  · have h3 : g x = (y : Ambient ℂ) x := indicator_of_mem (show x ∈ S from ⟨hx, h⟩) _
    rw [← e1, h3]
  · exact e2 fun h3 => h (hR h3)

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
