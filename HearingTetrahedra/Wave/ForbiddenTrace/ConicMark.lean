import HearingTetrahedra.Wave.ForbiddenArc.TripleRapid
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic
import HearingTetrahedra.Dirichlet.FriedrichsEnergy
import Mathlib.Analysis.Real.Sqrt

/-! # A conic output mark on the shifted Dirichlet graph

The map is constructed on interior tests and then extended into physical
space. Given pointwise coefficient bounds B and C, its norm is at most
B+C for every real scale h; neither a domain inclusion for its output nor
a Poincaré inequality on the unbounded cone is used.
-/

noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology BigOperators
namespace HearingTetrahedra.Wave.ForbiddenTrace
open TetraGram Dirichlet
open ForbiddenArc

open scoped Classical in
/-- Multiplication of interior tests by a smooth scalar; zero when the scalar is not smooth. -/
def smoothScalarTests (U : Opens Point) (c : Point → ℂ) : 𝓓(U,ℂ) →ₗ[ℂ] 𝓓(U,ℂ) :=
  if hc : ContDiff ℝ ∞ c then
    { toFun := fun f => ⟨fun x => c x * f x, hc.mul f.contDiff, f.hasCompactSupport.mul_left,
        tsupport_mul_subset_right.trans f.tsupport_subset⟩
      map_add' := fun f g => by ext x; exact mul_add (c x) (f x) (g x)
      map_smul' := fun z f => by ext x; exact mul_smul_comm z (c x) (f x) }
  else 0

/-- For a smooth scalar the product test is the pointwise product. -/
theorem smoothScalarTests_apply (U : Opens Point) {c : Point → ℂ} (hc : ContDiff ℝ ∞ c)
    (f : 𝓓(U,ℂ)) (x : Point) : smoothScalarTests U c f x = c x * f x := by
  rw [smoothScalarTests, dif_pos hc]
  rfl

private theorem testLp_le_of_pointwise {U : Opens Point}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    (f : 𝓓(U,ℂ)) (g : 𝓓(U,V)) {C : ℝ} (hC : 0 ≤ C)
    (H : ∀ x, ‖f x‖ ≤ C * ‖g x‖) :
    ‖testLp U f‖ ≤ C * ‖testLp U g‖ := by
  have hg := g.continuous.memLp_of_hasCompactSupport
    (μ := (volume : Measure Point)) (p := (2 : ℝ≥0∞)) g.hasCompactSupport
  have hp : eLpNorm (f : Point → ℂ) 2 volume ≤
      ENNReal.ofReal C * eLpNorm (g : Point → V) 2 volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Filter.Eventually.of_forall H) _
  have htop : ENNReal.ofReal C * eLpNorm (g : Point → V) 2 volume ≠ ⊤ := by
    finiteness [hg.eLpNorm_lt_top.ne]
  change ‖(f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f‖ ≤ C * ‖hg.toLp g‖
  simpa only [Lp.norm_toLp, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono htop hp

-- The completed graph spaces stay opaque, which keeps the instance comparisons cheap.
attribute [local irreducible] testLp

/-- A smooth bounded scalar factor multiplies the *physical output* of a
mark. This map takes X to X, so only one gap is used. -/
def physicalScalarFactor (U : Opens Point) (c : Point → ℂ) : Physical U →L[ℂ] Physical U :=
  ((testValue U).comp (smoothScalarTests U c)).extendOfNorm (testValue U)

private theorem coreScalarFactor_norm (U : Opens Point) (c : Point → ℂ) (hc : ContDiff ℝ ∞ c)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ‖c x‖ ≤ C) (f : 𝓓(U,ℂ)) :
    ‖(testValue U).comp (smoothScalarTests U c) f‖ ≤ C * ‖testValue U f‖ := by
  apply testLp_le_of_pointwise (smoothScalarTests U c f) f hC
  intro x
  rw [smoothScalarTests_apply U hc, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

/-- Identification on tests and the norm bound for a post-mark scalar. -/
theorem physicalScalarFactor_spec (U : Opens Point) (c : Point → ℂ) (hc : ContDiff ℝ ∞ c)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ‖c x‖ ≤ C) :
    (∀ f : 𝓓(U,ℂ), physicalScalarFactor U c (testValue U f) =
      testValue U (smoothScalarTests U c f)) ∧ ‖physicalScalarFactor U c‖ ≤ C := by
  have H := coreScalarFactor_norm U c hc C hC hb
  constructor
  · exact fun f => LinearMap.extendOfNorm_eq (dense_toClosedRange _) ⟨C,H⟩ f
  · exact (physicalScalarFactor U c).opNorm_le_bound hC
      (LinearMap.norm_extendOfNorm_apply_le (dense_toClosedRange _) C H)

end HearingTetrahedra.Wave.ForbiddenTrace

