import HearingTetrahedra.Wave.ForbiddenTrace.SpectralFibers
import HearingTetrahedra.Wave.ForbiddenTrace.SpareSheet
import HearingTetrahedra.Wave.ForbiddenArc.CompactTrace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Matrix elements for the periodic trace estimate

The two indices of a matrix element are the initial cut and the spare. Exterior
Fourier coefficients and the single Fourier normalization are included in the
matrix element and its complementary block. The spare symbol is not a parameter:
it comes from testing the signed Dirichlet sheet. A crude majorant suffices
until the initial projection is removed. Geometric decay is used only for the
reassembled uncut complementary operator.
-/

noncomputable section
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology InnerProductSpace BigOperators SchwartzMap ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Dirichlet OpenProblems.QEDM009

namespace HearingTetrahedra.Wave.ForbiddenTrace
open PeriodicTrace ForbiddenArc

variable {m : ℕ} {U : Opens Point}

/-- Data on one enumeration of cells, sheets and exterior Fourier modes.
`entry u i j` inserts the rank-one projector `i` at the original cut, and
pairs against basis vector `j` on both sides of the spare. -/
structure CutPieces (U : Opens Point) where
  window : ℕ → 𝓢(ℝ, ℂ)
  shift : ℕ → ℝ
  sign : ℕ → ℝ
  sheetSign : ∀ u, |sign u| = 1
  entry : ℕ → ℕ → ℕ → ℂ
  block : ℕ → Physical U →L[ℂ] Physical U
  crude : ℕ → ℝ
  crude_nonneg : ∀ u, 0 ≤ crude u

namespace CutPieces
variable (d : CutPieces U) (B : DirichletEigenbasis U) (k : ℝ)

/-- Only the bounded physical domain is used in the spare window. -/
def symbol (u : ℕ) := spareSymbol B (d.window u) (k + d.shift u) (d.sign u)

/-- Cubic nuclear price, before pairing with the complementary operator. -/
def cubic (r k : ℝ) (u : ℕ) : ℝ :=
  countingFactor ((12*r)^3) * (1+k+|d.shift u|)^3 * angularBound (d.window u) 0 6

/-- Identification of each fiber of the original basis before summation over it, at the original
position of the cut and with the signed, normalized cyclic kernel. This is not an equality of
finite or limiting traces. -/
def FibreIdentity (w : MarkedPoint m → ℂ) (c : Fin (m+1)) : Prop :=
  ∀ i, spectralFibre (eigenModes B) (eigenFrequency B) w k c i =
    ∑' p : ℕ × ℕ, d.symbol B k p.1 p.2 * d.entry p.1 i p.2

/-- Rank-one resolution of the identity in the original position, weakly at each spare basis
vector. This is only a matrix-element limit; no uniform convergence of projections is needed. -/
def CutResolution : Prop :=
  (∀ u j J, (∑ i ∈ Finset.range J, ‖d.entry u i j‖) ≤ d.crude u) ∧
  ∀ u j, Tendsto (fun J : ℕ => ∑ i ∈ Finset.range J, d.entry u i j) atTop
    (𝓝 (inner ℂ (B.basis j) (d.block u (B.basis j))))

/-- A geometric bound for the operators without a trace, with a crude Fourier bound at the
original cut. The cubic factor includes the three spare powers. -/
def OperatorBound (r k : ℝ) (N : ℕ) (b : ℝ) : Prop :=
  Summable (fun u => d.cubic r k u * d.crude u) ∧
  Summable (fun u => d.cubic r k u * ‖d.block u‖) ∧
  (∑' u, d.cubic r k u * ‖d.block u‖) * k^N ≤ b

private theorem pair_bound {F : ℕ → BoundedSymbol ℕ} {g b : ℕ → ℝ}
    (hg : ∀ u, 0 ≤ g u) (hs : ∀ u, Summable (fun j => ‖F u j‖))
    (hb : ∀ u, absoluteDiagonal (F u) ≤ b u) (hbg : Summable (fun u => b u * g u)) :
    Summable (fun p : ℕ × ℕ => ‖F p.1 p.2‖ * g p.1) ∧
    (∑' p : ℕ × ℕ, ‖F p.1 p.2‖ * g p.1) ≤ ∑' u, b u * g u := by
  have heq (u : ℕ) : (∑' j, ‖F u j‖ * g u) = absoluteDiagonal (F u) * g u := by
    simp only [tsum_mul_right, absoluteDiagonal]
  have ht (u : ℕ) := mul_le_mul_of_nonneg_right (hb u) (hg u)
  have hsmall : Summable (fun u => absoluteDiagonal (F u) * g u) :=
    .of_nonneg_of_le (fun u => mul_nonneg (tsum_nonneg (fun j => norm_nonneg (F u j))) (hg u)) ht hbg
  have hp : Summable (fun p : ℕ × ℕ => ‖F p.1 p.2‖ * g p.1) := by
    have h1 (u : ℕ) : Summable (fun j => ‖F u j‖ * g u) := (hs u).mul_right (g u)
    have h2 : Summable (fun u => ∑' j, ‖F u j‖ * g u) := by simpa only [heq] using hsmall
    exact (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖F p.1 p.2‖ * g p.1)
      (fun p => mul_nonneg (norm_nonneg (F p.1 p.2)) (hg p.1))).mpr ⟨h1, h2⟩
  refine ⟨hp, ?_⟩
  rw [hp.tsum_prod]; simpa only [heq] using hsmall.tsum_le_tsum ht hbg

/-- Contract the double matrix elements only after fixing the two basis
indices. Absolute domination justifies finite/series exchange at the old cut
and dominated convergence. Only then use a norm bound on the uncut block. -/
theorem limit_bound {r : ℝ} (hr : 0 < r) (hU : Bornology.IsBounded (U : Set Point))
    (hsub : (U : Set Point) ⊆ Metric.closedBall 0 r) (hk : 1 ≤ k)
    (w : MarkedPoint m → ℂ) (c : Fin (m+1)) (N : ℕ) (b : ℝ)
    (hs : Summable (cyclicMode (eigenModes B) (eigenFrequency B) w k))
    (hrow : d.FibreIdentity B k w c) (hres : d.CutResolution B)
    (hbudget : d.OperatorBound r k N b) (T : ℂ)
    (hT : Tendsto (cutTrace (eigenModes B) (eigenFrequency B) w k c) atTop (𝓝 T)) :
    ‖T‖ * k^N ≤ b := by
  classical
  let F : ℕ → BoundedSymbol ℕ := d.symbol B k
  have hf (u : ℕ) : Summable (fun j => ‖F u j‖) ∧
      absoluteDiagonal (F u) ≤ d.cubic r k u := by
    have hh := spare_mass_and_expansion hU hr hsub B (d.window u) k (d.shift u)
      (le_trans zero_le_one hk) (d.sheetSign u)
    exact ⟨hh.1, hh.2.1⟩
  have hpre := pair_bound (F := F) d.crude_nonneg (fun u => (hf u).1)
    (fun u => (hf u).2) hbudget.1
  have hpost := pair_bound (F := F) (fun u => norm_nonneg (d.block u))
    (fun u => (hf u).1) (fun u => (hf u).2) hbudget.2.1
  let e (i : ℕ) (p : ℕ × ℕ) := d.entry p.1 i p.2
  let q (J : ℕ) (p : ℕ × ℕ) := ∑ i ∈ Finset.range J, e i p
  let z (p : ℕ × ℕ) := inner ℂ (B.basis p.2) (d.block p.1 (B.basis p.2))
  have hq (J : ℕ) (p : ℕ × ℕ) : ‖q J p‖ ≤ d.crude p.1 :=
    (norm_sum_le _ _).trans (hres.1 p.1 p.2 J)
  have he (i : ℕ) (p : ℕ × ℕ) : ‖e i p‖ ≤ d.crude p.1 := by
    exact (Finset.single_le_sum (f := fun l => ‖e l p‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans (hres.1 p.1 p.2 (i+1))
  have hterm (i : ℕ) : Summable (fun p : ℕ × ℕ => F p.1 p.2 * e i p) := by
    apply hpre.1.of_norm_bounded
    intro p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (he i p) (norm_nonneg _)
  have hJ (J : ℕ) : cutTrace (eigenModes B) (eigenFrequency B) w k c J =
      ∑' p : ℕ × ℕ, F p.1 p.2 * q J p := by
    rw [cutTrace_eq_fibre_sum _ _ _ _ _ _ hs]
    change (∀ i, spectralFibre (eigenModes B) (eigenFrequency B) w k c i =
      ∑' p : ℕ × ℕ, F p.1 p.2 * e i p) at hrow
    simp_rw [hrow]
    rw [← Summable.tsum_finsetSum (s := Finset.range J) (fun i _ => hterm i)]
    apply tsum_congr
    intro p
    simp only [q, Finset.mul_sum]
  have hlim : Tendsto (fun J : ℕ => ∑' p : ℕ × ℕ, F p.1 p.2 * q J p) atTop
      (𝓝 (∑' p : ℕ × ℕ, F p.1 p.2 * z p)) := by
    apply tendsto_tsum_of_dominated_convergence hpre.1
    · intro p
      exact tendsto_const_nhds.mul (hres.2 p.1 p.2)
    · apply Eventually.of_forall
      intro J p
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hq J p) (norm_nonneg _)
  have ht : T = ∑' p : ℕ × ℕ, F p.1 p.2 * z p :=
    tendsto_nhds_unique hT (hlim.congr (fun J => (hJ J).symm))
  have hz (p : ℕ × ℕ) : ‖z p‖ ≤ ‖d.block p.1‖ := by
    calc
      ‖z p‖ ≤ ‖B.basis p.2‖ * ‖d.block p.1 (B.basis p.2)‖ :=
        norm_inner_le_norm (𝕜 := ℂ) (B.basis p.2) (d.block p.1 (B.basis p.2))
      _ ≤ ‖d.block p.1‖ := by
        simpa only [B.basis.orthonormal.norm_eq_one, one_mul, mul_one] using
          (mul_le_mul_of_nonneg_left ((d.block p.1).le_opNorm (B.basis p.2))
            (norm_nonneg (B.basis p.2)))
  have hfinal : ‖T‖ ≤ ∑' u, d.cubic r k u * ‖d.block u‖ := by
    rw [ht]
    apply le_trans _ hpost.2
    apply tsum_of_norm_bounded hpost.1.hasSum
    intro p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hz p) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right hfinal (pow_nonneg (le_trans zero_le_one hk) N)).trans
    hbudget.2.2

end CutPieces

end HearingTetrahedra.Wave.ForbiddenTrace
