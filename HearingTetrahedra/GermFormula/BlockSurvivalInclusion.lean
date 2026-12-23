import HearingTetrahedra.GermFormula.BlockWindowHit

/-!
# Inclusion-exclusion on the original shared motion

The two one-wall laws and the wedge law in the endpoint calculation
are tests of the same Gaussian sample. This exact positive
identity avoids subtracting infinite measures or multiplying
independent marginal survival probabilities.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open MeasureTheory Set BridgeLaw
open scoped ENNReal RealInnerProductSpace

def zeroFreeTest (_D : PlanarBlock) (N : ℕ) (x : BlockPlane)
    (g : EndpointPair → ℝ≥0∞) (w : BridgeSpace BlockPlane) : ℝ≥0∞ :=
  g (x,x-motion (N:ℝ) w)

open scoped Classical in
def zeroWallSurvival (D : PlanarBlock) (N : ℕ) (a x : BlockPlane)
    (g : EndpointPair → ℝ≥0∞) (w : BridgeSpace BlockPlane) : ℝ≥0∞ :=
  if ¬zeroHit N a x w then zeroFreeTest D N x g w else 0

open scoped Classical in
def zeroWedgeSurvival (D : PlanarBlock) (N : ℕ) (x : BlockPlane)
    (g : EndpointPair → ℝ≥0∞) (w : BridgeSpace BlockPlane) : ℝ≥0∞ :=
  if ¬zeroHit N D.a x w ∧ ¬zeroHit N D.b x w then zeroFreeTest D N x g w else 0

theorem zeroHit_set_measurable (N : ℕ) (a : BlockPlane) :
    MeasurableSet {z : BlockThreshold | zeroHit N a z.2 z.1} := by
  unfold zeroHit
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun s => (MeasurableSet.const (s ∈ Icc 0 (N:ℚ))).inter ?_
  have m : Measurable (fun v : BlockPlane => inner ℝ a v) :=
    (continuous_const.inner continuous_id).measurable
  exact measurableSet_le (m.comp measurable_snd)
    (m.comp ((measurable_motion _).comp measurable_fst))

theorem zeroFreeTest_measurable (D : PlanarBlock) (N : ℕ)
    (g : EndpointPair → ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun z : BlockThreshold => zeroFreeTest D N z.2 g z.1) := by
  unfold zeroFreeTest
  exact hg.comp (measurable_snd.prodMk (measurable_snd.sub
    ((measurable_motion _).comp measurable_fst)))

theorem zeroWallSurvival_measurable (D : PlanarBlock) (N : ℕ) (a : BlockPlane)
    (g : EndpointPair → ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun z : BlockThreshold => zeroWallSurvival D N a z.2 g z.1) := by
  classical
  unfold zeroWallSurvival
  exact Measurable.ite (zeroHit_set_measurable N a).compl
    (zeroFreeTest_measurable D N g hg) measurable_const

/-- Pointwise on the same path, including infinite test weights. -/
theorem zero_joint_hit_balance (D : PlanarBlock) (N : ℕ) (x : BlockPlane)
    (g : EndpointPair → ℝ≥0∞) (w : BridgeSpace BlockPlane) :
    zeroEndpointTest D N x g w + zeroWallSurvival D N D.a x g w +
      zeroWallSurvival D N D.b x g w =
      zeroFreeTest D N x g w + zeroWedgeSurvival D N x g w := by
  classical
  by_cases ha : zeroHit N D.a x w <;> by_cases hb : zeroHit N D.b x w <;>
    simp [zeroEndpointTest,zeroWallSurvival,zeroWedgeSurvival,zeroFreeTest,ha,hb]

end HearingTetrahedra.GermFormula.BlockAmplitude
