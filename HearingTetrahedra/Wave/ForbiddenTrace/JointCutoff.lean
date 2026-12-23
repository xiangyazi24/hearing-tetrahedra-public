import HearingTetrahedra.Wave.ForbiddenTrace.ConicMark
import Mathlib.Tactic
import HearingTetrahedra.Dirichlet.FriedrichsEnergy
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Module.ZLattice.Summable

/-! # Absolute cutoff reassembly for physical conic modes

Use the **discrete dual lattice of a buffered product box**. No operator
norm continuity of a chosen lift as a function of its mode is needed.
The Fourier convention below is Mathlib's (frequency in cycles). For a
unit-volume coordinate cube and a test extended by zero from its interior,
the torus coefficients are the Euclidean Fourier transform sampled on
the dual lattice. Rescale the test to that cube first for a different box.
-/

noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped SchwartzMap FourierTransform Topology BigOperators
namespace HearingTetrahedra.Wave.ForbiddenTrace
open TetraGram Dirichlet
open ForbiddenArc

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]

omit [MeasurableSpace D] [BorelSpace D] in
/-- An integrable majorant on every discrete frequency lattice, including
the zero mode separately (real rpow is total there). -/
theorem summable_lattice_cutoff_weight (L : Submodule ℤ D) [DiscreteTopology L]
    (q : ℕ) (hq : Module.finrank ℤ L < q) :
    Summable (fun z : L => ((1 + ‖(z:D)‖)^q)⁻¹) := by
  have e : -(q:ℝ) < -(Module.finrank ℤ L : ℝ) := neg_lt_neg (by exact_mod_cast hq)
  apply Summable.of_norm_bounded_eventually (ZLattice.summable_norm_rpow L _ e)
  filter_upwards [eventually_cofinite_ne (0:L)] with z hz
  have hz' : (0:ℝ) < ‖(z:D)‖ := norm_pos_iff.mpr (fun h => hz (Subtype.ext h))
  change ‖((1+‖(z:D)‖)^q)⁻¹‖ ≤ ‖(z:D)‖ ^ (-(q:ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg hz'.le, Real.rpow_natCast]
  exact inv_anti₀ (pow_pos hz' q) (pow_le_pow_left₀ hz'.le (by linarith) q)

/-- Joint Schwartz weights times any polynomially bounded operator family are
absolutely summable over the discrete frequencies. The constants and seminorms
are selected before the particular test and mode family. -/
theorem jointLatticeModeEstimate {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (L : Submodule ℤ D) [DiscreteTopology L] (p : ℕ) :
    ∃ J : Finset (ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : 𝓢(D,ℂ)) (K : L → Y) (A : ℝ), 0 ≤ A →
        (∀ z, ‖K z‖ ≤ A * (1+‖(z:D)‖)^p) →
        Summable (fun z : L => ‖(𝓕 a) (z:D) • K z‖) ∧
        ‖∑' z : L, (𝓕 a) (z:D) • K z‖ ≤
          A*C*(J.sup (schwartzSeminormFamily ℂ D ℂ)) a := by
  classical
  let q := Module.finrank ℤ L + 1
  let w := fun z : L => ((1+‖(z:D)‖)^q)⁻¹
  have hw : Summable w := summable_lattice_cutoff_weight L q (by dsimp [q]; omega)
  have w0 (z : L) : 0 ≤ w z := by dsimp [w]; positivity
  let I : Finset (ℕ × ℕ) := Finset.Iic (p+q,0)
  let s := I.sup (schwartzSeminormFamily ℂ D ℂ)
  let T : 𝓢(D,ℂ) →L[ℂ] 𝓢(D,ℂ) := SchwartzMap.fourierTransformCLM ℂ
  have hs : Continuous s := Seminorm.continuous_finsetSup
    (fun i _ => (schwartz_withSeminorms ℂ D ℂ).continuous_seminorm i)
  obtain ⟨J,U,_,hU⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ D ℂ)
    (s.comp T.toLinearMap) (hs.comp T.continuous)
  let C : ℝ := (∑' z : L, w z) * 2^(p+q) * (U:ℝ)
  have sum0 : 0 ≤ ∑' z : L, w z := tsum_nonneg w0
  refine ⟨J,C, by dsimp [C]; positivity, ?_⟩
  intro a K A hA hb
  let B := 2^(p+q) * s (𝓕 a)
  have hB : 0 ≤ B := mul_nonneg (by positivity) (apply_nonneg _ _)
  have H (z : L) : ‖(𝓕 a) (z:D) • K z‖ ≤ (A*B) * w z := by
    let r := 1+‖(z:D)‖
    have hr : 0 < r := by dsimp [r]; positivity
    have hF : r^(p+q) * ‖(𝓕 a) (z:D)‖ ≤ B := by
      have h' := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (p+q,0))
        (k := p+q) (n := 0) le_rfl le_rfl (𝓕 a) (z:D)
      have hsf : schwartzSeminormFamily ℂ D ℂ =
          fun j => SchwartzMap.seminorm ℂ j.1 j.2 := rfl
      simpa [r,B,s,I,hsf] using h'
    rw [norm_smul]
    change _ ≤ (A*B) * (r^q)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hr q)]
    calc
      _ ≤ (‖(𝓕 a) (z:D)‖ * (A*r^p)) * r^q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _))
          (pow_nonneg hr.le q)
      _ = A*(r^(p+q) * ‖(𝓕 a) (z:D)‖) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hF hA
  have hW : Summable (fun z : L => (A*B) * w z) := hw.mul_left (A*B)
  have hn : Summable (fun z : L => ‖(𝓕 a) (z:D) • K z‖) := by
    refine Summable.of_norm_bounded hW (fun z => ?_)
    rw [norm_norm]
    exact H z
  refine ⟨hn, ?_⟩
  have hsa : s (𝓕 a) ≤ (U:ℝ) * (J.sup (schwartzSeminormFamily ℂ D ℂ)) a :=
    Seminorm.le_def.mp hU a
  have h1 : ‖∑' z : L, (𝓕 a) (z:D) • K z‖ ≤ ∑' z : L, ‖(𝓕 a) (z:D) • K z‖ :=
    norm_tsum_le_tsum_norm hn
  have h2 : (∑' z : L, ‖(𝓕 a) (z:D) • K z‖) ≤ ∑' z : L, (A*B) * w z := hn.tsum_le_tsum H hW
  have h3 : (∑' z : L, (A*B) * w z) = (A*B) * ∑' z : L, w z := tsum_mul_left
  have h4 : (A*B) * (∑' z : L, w z) ≤ A*C*(J.sup (schwartzSeminormFamily ℂ D ℂ)) a := by
    have e1 : (A*B) * (∑' z : L, w z) = (A*(∑' z : L, w z)*2^(p+q)) * s (𝓕 a) := by
      dsimp only [B]; ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_left hsa
      (mul_nonneg (mul_nonneg hA sum0) (pow_nonneg zero_le_two _))).trans_eq ?_
    dsimp only [C]; ring
  exact h1.trans (h2.trans (h3.le.trans h4))

end HearingTetrahedra.Wave.ForbiddenTrace

