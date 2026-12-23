import HearingTetrahedra.Wave.PeriodicTrace.CutTrace
import HearingTetrahedra.Wave.ForbiddenArc.CompactTrace
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Normalization and order of the original periodic cut trace -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff BigOperators ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.ForbiddenArc
open HearingTetrahedra.Wave.PeriodicTrace
namespace HearingTetrahedra.Wave.ForbiddenTrace

variable {m : ℕ}

/-- Site i pairs the arriving mode with the outgoing test mode. -/
def cyclicSiteFactor (f : ℕ → Point → ℂ) (χ : Fin (m+1) → Point → ℂ)
    (n : Fin (m+1) → ℕ) (i : Fin (m+1)) : ℂ :=
  ∫ x : Point, χ i x * (f (n (i-1)) x * conj (f (n i) x))

/-- The delay factor from the original forward sheet. -/
def cyclicDelayFactor (freq : ℕ → ℝ) (η : Fin (m+1) → ℝ → ℂ)
    (k : ℝ) (n : Fin (m+1) → ℕ) (i : Fin (m+1)) : ℂ :=
  ∫ s : ℝ, η i s * Complex.exp (Complex.I * (((k-freq (n i))*s : ℝ) : ℂ))

private theorem cyclic_kernel_sites (f : ℕ → Point → ℂ) (n : Fin (m+1) → ℕ)
    (x : Fin (m+1) → Point) :
    modeKernel f n x = ∏ i, f (n (i-1)) (x i) * conj (f (n i) (x i)) := by
  simp only [modeKernel, Finset.prod_mul_distrib]
  congr 1
  rw [← Equiv.prod_comp (Equiv.addRight (1 : Fin (m+1))) (fun i => f (n (i-1)) (x i))]
  simp

/-- Exact separated functional, including the single trace normalization
and the orientation of both the mode test and the delay phases. -/
theorem cyclicMode_separated_positions_delays (f : ℕ → Point → ℂ) (freq : ℕ → ℝ)
    (χ : Fin (m+1) → Point → ℂ) (η : Fin (m+1) → ℝ → ℂ)
    (k : ℝ) (n : Fin (m+1) → ℕ) :
    cyclicMode f freq (fun z : MarkedPoint m => (∏ i, χ i (z.1 i)) * (∏ j, η j (z.2 j))) k n =
      (1/(2*Real.pi) : ℂ) * ((∏ i, cyclicSiteFactor f χ n i) *
        (∏ i, cyclicDelayFactor freq η k n i)) := by
  rw [cyclicMode]
  congr 1
  let S (x : Fin (m+1) → Point) :=
    ∏ i, χ i (x i) * (f (n (i-1)) (x i) * conj (f (n i) (x i)))
  let D (s : Fin (m+1) → ℝ) :=
    ∏ i, η i (s i) * Complex.exp (Complex.I * (((k-freq (n i))*s i : ℝ) : ℂ))
  calc
    _ = ∫ z : MarkedPoint m, S z.1 * D z.2 := by
      apply integral_congr_ae
      filter_upwards with z
      rw [cyclic_kernel_sites]
      unfold S D delayPhase
      simp only [Finset.prod_mul_distrib, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
      ring
    _ = (∫ x, S x) * (∫ s, D s) := by rw [Measure.volume_eq_prod, integral_prod_mul]
    _ = _ := by
      have hS : (∫ x, S x) = ∏ i, cyclicSiteFactor f χ n i :=
        integral_fintype_prod_volume_eq_prod (𝕜 := ℂ) (E := fun _ : Fin (m+1) => Point)
          (fun i (x : Point) => χ i x * (f (n (i-1)) x * conj (f (n i) x)))
      have hD : (∫ s, D s) = ∏ i, cyclicDelayFactor freq η k n i :=
        integral_fintype_prod_volume_eq_prod (𝕜 := ℂ) (E := fun _ : Fin (m+1) => ℝ)
          (fun i (s : ℝ) => η i s * Complex.exp (Complex.I * (((k-freq (n i))*s : ℝ) : ℂ)))
      rw [hS,hD]

end HearingTetrahedra.Wave.ForbiddenTrace
