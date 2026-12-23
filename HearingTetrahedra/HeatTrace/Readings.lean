import HearingTetrahedra.ProblemStatement
import HearingTetrahedra.HeatEdge
import Mathlib.Topology.ContinuousMap.Basic

/-! Basic heat observations and the four-point leading coefficient. The variational spectral
definitions are supplied by `ProblemStatement`. The theorems transport spectral
equalities and weighted products. -/

noncomputable section
open Filter MeasureTheory
open OpenProblems.QEDM009
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.HeatReadings

/-- The heat trace with multiplicity, starting at the first min-max eigenvalue. -/
def heat (v : Fin 4 → E3) (t : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-t * dirichletEigenvalue (interior (tetra v)) (n+1))

/-- Equality in the spectral hypothesis gives equality of heat functions.
Identifying this sum with the Friedrichs trace for positive time is analytic. -/
theorem heat_eq_of_eigenvalues {v w : Fin 4 → E3}
    (hs : ∀ k : ℕ, 1 ≤ k → dirichletEigenvalue (interior (tetra v)) k =
      dirichletEigenvalue (interior (tetra w)) k) : heat v = heat w := by
  funext t
  apply tsum_congr
  intro n
  rw [hs (n+1) (Nat.succ_pos n)]

/-- Positive inverse square-root time. -/
def indexScale (n : ℕ) : ℝ := (n : ℝ) + 1

/-- The usual Weyl scaling of the observed heat trace at inverse-square time. -/
def scaledHeat (h : ℝ → ℝ) (n : ℕ) : ℝ :=
  let t := (indexScale n ^ 2)⁻¹
  (4 * Real.pi * t) ^ (3 / 2 : ℝ) * h t

/-- The volume reading; all limits in these observations are along the integers. -/
def readVolume (h : ℝ → ℝ) : ℝ := Filter.limUnder atTop (scaledHeat h)

/-- The area reading from the coefficient with one power of inverse scale. -/
def readArea (h : ℝ → ℝ) : ℝ :=
  2 / Real.sqrt Real.pi * Filter.limUnder atTop
    (fun n : ℕ => indexScale n * (readVolume h - scaledHeat h n))

/-- The unnormalized edge sum after the volume and area have been removed. -/
def readEdges (h : ℝ → ℝ) : ℝ :=
  6 * Filter.limUnder atTop (fun n : ℕ =>
    indexScale n^2 * (scaledHeat h n - readVolume h +
      Real.sqrt Real.pi * readArea h / (2 * indexScale n)))

/-- Stop-loss transform from the heat function, extended by zero. -/
def truncatedCubic (h : ℝ → ℝ) (u : ℝ) : ℝ :=
  if 0 < u then (4*Real.pi)^(3/2 : ℝ) * h ((u^2)⁻¹) / readVolume h else 0

/-- Forward difference realizing the right-hand third derivative, including atoms. -/
def differenceThree (f : ℝ → ℝ) (u h : ℝ) : ℝ :=
  (f (u + 3*h) - 3*f (u+2*h) + 3*f (u+h) - f u) / h^3

/-- Cumulative probability recovered by forward third differences. -/
def readCdf (h : ℝ → ℝ) (u : ℝ) : ℝ :=
  Filter.limUnder atTop
    (fun n : ℕ => differenceThree (truncatedCubic h) u (indexScale n)⁻¹) / 6

/-- The exponential bridge moment via the integrated survival probability. -/
def readMoment (h : ℝ → ℝ) (T : ℕ) : ℝ :=
  1 + ∫ s in Set.Ici (0:ℝ), Real.sqrt T * Real.exp (Real.sqrt T * s) * (1 - readCdf h s)

/-- The correctly oriented normalized face step, using the cofactor convention
of TetraGram.faceCross (the cofactor for label one points inward in positive orientation). -/
def step (v : Fin 4 → E3) (i : Fin 4) : E3 :=
  ((if 0 < TetraGram.signedContent v then (-1 : ℝ) else 1) / (6 * TetraGram.volume v)) • TetraGram.normal v i

/-- The leading exponential rate, expressed as a squared normalized radius. -/
def readRadiusSq (M : ℕ → ℝ) : ℝ := Filter.limUnder atTop
  (fun n : ℕ => Real.log (M (n+1)) / indexScale n)

/-- Coefficient reading used only when the largest attained contact count is four. -/
def readFourCoeff (M : ℕ → ℝ) : ℝ := Filter.limUnder atTop
  (fun n : ℕ => Real.exp (-readRadiusSq M * indexScale n) * M (n+1) /
    indexScale n ^ (5/2 : ℝ))

/-- The four-contact geometric coefficient in unoriented cone-mass units. -/
def fourCoeff (V q P : ℝ) : ℝ :=
  Real.pi^(3/2 : ℝ) * (6*V) * (2*q) * P^2 / (3*V)^8

/-- The four-contact reading is a weighted product, not the area product alone. -/
theorem fourCoeff_injective_weighted {V qa qb Pa Pb : ℝ} (hV : 0 < V)
    (h : fourCoeff V qa Pa = fourCoeff V qb Pb) : qa*Pa^2 = qb*Pb^2 := by
  have hscale : (0:ℝ) < Real.pi^(3/2 : ℝ) * (12*V) / (3*V)^8 := by positivity
  have hre (q P : ℝ) : fourCoeff V q P =
      (Real.pi^(3/2 : ℝ) * (12*V) / (3*V)^8) * (q * P^2) := by
    unfold fourCoeff
    ring
  rw [hre, hre] at h
  exact mul_left_cancel₀ hscale.ne' h

end HearingTetrahedra.HeatReadings
