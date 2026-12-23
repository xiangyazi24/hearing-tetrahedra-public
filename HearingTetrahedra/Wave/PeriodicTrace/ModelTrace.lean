import HearingTetrahedra.Wave.PeriodicTrace.EigenChain
import HearingTetrahedra.Wave.PeriodicTrace.PolynomialSymbol
import HearingTetrahedra.Wave.PeriodicTrace.WaveModels

/-!
# Replacement of the Dirichlet wave group by local models

A marked trace depends, up to rapid decay, only on its weight near the tuples visited by
periodic rays. If the weight is split near these tuples into pieces with small position sets and
short delays, the Dirichlet wave kernel of each gap may be replaced by the kernel of a local
model. The two hypotheses are the forbidden trace and the finite propagation speed of the wave
cosine.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Dirichlet HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.PeriodicTrace

variable {m : ℕ}

/-- Finite propagation speed. If the tetrahedron and a placed model agree in an open set
that contains the closed `r`-neighborhood of a compact set `C`, then up to time `r` their
wave cosines agree on functions supported in `C`. -/
def LocalComparison : Prop :=
  ∀ v : Fin 4 → Point, AffineIndependent ℝ v →
    ∀ (B : DirichletEigenbasis (tetrahedronInterior v)) (M : WaveModel), M.Valid →
      ∀ (e : Point ≃ᵃⁱ[ℝ] Point) (O : Set Point), IsOpen O →
        (tetrahedronInterior v : Set Point) ∩ O = M.placedDomain e ∩ O →
        ∀ C : Set Point, IsCompact C → ∀ r : ℝ, 0 ≤ r → Metric.cthickening r C ⊆ O →
          SameWaves (eigenGap B) (M.modes e) C r

/-- A smooth weight with small position sets, one for each mark, and with one local model
for each gap. The model of a gap agrees with the tetrahedron in the region that waves
from the first mark of the gap can reach during the gap. -/
structure ModelPiece (v : Fin 4 → Point) (m : ℕ) where
  /-- The weight. -/
  weight : MarkedPoint m → ℝ
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ weight
  /-- Compact support. -/
  compact : HasCompactSupport weight
  /-- The delays are positive. -/
  positive : ∀ z ∈ tsupport weight, ∀ j, 0 < z.2 j
  /-- The model of each gap. -/
  model : Fin (m + 1) → WaveModel
  /-- The openings are admissible. -/
  valid : ∀ j, (model j).Valid
  /-- The placement of each model. -/
  place : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point
  /-- The region of agreement for each gap. -/
  region : Fin (m + 1) → Set Point
  /-- The regions are open. -/
  isOpen : ∀ j, IsOpen (region j)
  /-- The model agrees with the tetrahedron in the region. -/
  agree : ∀ j, (tetrahedronInterior v : Set Point) ∩ region j =
    (model j).placedDomain (place j) ∩ region j
  /-- The positions allowed at each mark. -/
  positions : Fin (m + 1) → Set Point
  /-- The position sets are compact. -/
  isCompact : ∀ j, IsCompact (positions j)
  /-- The longest delay of each gap. -/
  reach : Fin (m + 1) → ℝ
  /-- The weight lives on the position sets and on delays up to the longest one. -/
  support : ∀ z, weight z ≠ 0 → ∀ j, z.1 j ∈ positions j ∧ z.2 j ≤ reach j
  /-- Waves stay in the region of agreement. -/
  causal : ∀ j, Metric.cthickening (reach j) (positions j) ⊆ region j

/-- The marked trace of the chain of local models. -/
def ModelPiece.trace {v : Fin 4 → Point} (P : ModelPiece v m) (k : ℝ) : ℂ :=
  chainTrace (fun j => (P.model j).modes (P.place j)) (fun z => ((P.weight z : ℝ) : ℂ)) k

private theorem jointTest_ofReal {w : MarkedPoint m → ℝ} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) : JointTest fun z => ((w z : ℝ) : ℂ) :=
  ⟨Complex.ofRealCLM.contDiff.comp hw, hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero⟩

/-- One piece: the Dirichlet trace and the model trace differ by a rapidly decaying
function. -/
theorem ModelPiece.rapidDecay {v : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (comparison : LocalComparison) (regular : ModelsRegular) (hm : 1 ≤ m)
    (B : DirichletEigenbasis (tetrahedronInterior v)) (P : ModelPiece v m) :
    RapidDecay fun k => dirichletTrace B P.weight k - P.trace k := by
  have h := jointTest_ofReal P.smooth P.compact
  have h1 := rapidDecay_chain_sub_chain (m := m) hm (F := fun _ => eigenGap B)
    (G := fun j => (P.model j).modes (P.place j)) (fun _ => regular_eigenGap B)
    (fun j => regular _ (P.valid j) _) h P.isCompact (r := P.reach)
    (fun z hz i => by
      have hz' : P.weight z ≠ 0 := fun h0 => hz (by rw [h0, Complex.ofReal_zero])
      exact ⟨(P.support z hz' i).1,
        (P.positive z (subset_tsupport _ hz') i).le, (P.support z hz' i).2⟩)
    (fun j => by
      by_cases hr : 0 ≤ P.reach j
      · exact comparison v hv B _ (P.valid j) _ _ (P.isOpen j) (P.agree j) _ (P.isCompact j) _ hr
          (P.causal j)
      · intro s hs
        exact absurd (hs.1.trans hs.2) hr)
  simp only [chainTrace_eigenGap B h] at h1
  exact h1

end HearingTetrahedra.Wave.PeriodicTrace
