import HearingTetrahedra.BridgeGerm.OrderReversal
import HearingTetrahedra.BridgeReading.TetraMoments
import HearingTetrahedra.Rigidity.Statements

/-!
# The six orders of the face steps

The cyclic orders of the four face steps of a tetrahedron are three orders and their reversals.
Their cumulative points are the scaled vertices of the three rows of cumulative area vectors, so the
support certificates of the rows give enclosing balls for all six orders.
-/

noncomputable section

open Filter MeasureTheory WithLp
open HearingTetrahedra.TetraGram HearingTetrahedra.BridgeLaw HearingTetrahedra.ContactTypes
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

/-- The representative of each of the three unoriented orders. -/
def rowOrder : Fin 3 → Equiv.Perm (Fin 3) := ![Equiv.swap 1 2, 1, Equiv.swap 0 1]

/-- The three representatives and their reversals. -/
def orientedOrder (p : Fin 3 × Bool) : Equiv.Perm (Fin 3) :=
  if p.2 then reversed (rowOrder p.1) else rowOrder p.1

/-- Every order of three labels is one of the representatives or a reversal. -/
theorem orientedOrder_bijective : Function.Bijective orientedOrder := by decide

/-- The enumeration of the orders by rows and orientations. -/
def orderEquiv : Fin 3 × Bool ≃ Equiv.Perm (Fin 3) := Equiv.ofBijective _ orientedOrder_bijective

/-- The normalized face step is the outward area vector over three times the volume. -/
theorem faceStep_eq (v : Fin 4 → Point) (i : Fin 4) :
    HeatReadings.step v i = (3 * TetraGram.volume v)⁻¹ • steps v i := by
  ext r
  change HeatReadings.step v i r = (3 * TetraGram.volume v)⁻¹ * AreaNormals.outwardAreaVector v i r
  simp only [HeatReadings.step, AreaNormals.outwardAreaVector, AreaNormals.areaVector, normal,
    PiLp.smul_apply, smul_eq_mul]
  split_ifs
  · simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The outward area vectors have sum zero. -/
theorem sum_steps (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) : ∑ i, steps v i = 0 := by
  have h := sum_faceStep v hv
  simp_rw [faceStep_eq] at h
  rw [← Finset.smul_sum] at h
  exact (smul_eq_zero.mp h).resolve_left
    (inv_ne_zero (mul_ne_zero three_ne_zero (volume_pos v hv).ne'))

/-- The cumulative points of a representative are the scaled vertices of its row. -/
theorem orderPoint_rowOrder (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (k : Fin 3)
    (l : Fin 4) : orderPoint (HeatReadings.step v) (rowOrder k) l =
      (3 * TetraGram.volume v)⁻¹ • points v k (finRotate 4 l) + 0 := by
  have h := sum_steps v hv
  rw [Fin.sum_univ_four] at h
  have h2 : steps v 2 = -(steps v 0 + steps v 1 + steps v 3) := by
    refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ h)
    abel
  have h3 : steps v 3 = -(steps v 0 + steps v 1 + steps v 2) := by
    refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ h)
    abel
  have hsum (f : Fin 3 → Point) (m : ℕ) :
      ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => (j : ℕ) < m), f j =
      (if 0 < m then f 0 else 0) + (if 1 < m then f 1 else 0) + if 2 < m then f 2 else 0 := by
    rw [Finset.sum_filter, Fin.sum_univ_three]
    rfl
  have hrow : orderPoint (steps v) (rowOrder k) l = points v k (finRotate 4 l) := by
    rw [orderPoint, hsum]
    fin_cases k <;> fin_cases l <;>
      simp [rowOrder, points, CumulativeOrders.cumulativeOrdersOfSteps, CumulativeOrders.cumulativeOrders,
        Equiv.swap_apply_def] <;>
      first
        | (rw [h3]; abel)
        | (rw [h2]; abel)
  rw [add_zero, ← hrow, orderPoint, orderPoint, smul_add, Finset.smul_sum]
  simp only [faceStep_eq]

/-- The enclosing ball of a row given by its support certificate. -/
def certificateBall (v : Fin 4 → Point) (k : Fin 3) : EnclosingBall (points v k) where
  weight := (certificate v k).weight
  weight_nonneg := (certificate v k).simplex.1
  weight_sum := (certificate v k).simplex.2
  radius := (certificate v k).radius
  radius_nonneg := (norm_nonneg _).trans ((certificate v k).encloses 0)
  encloses := (certificate v k).encloses
  touches := (certificate v k).touches

/-- The enclosing ball of a representative order of the normalized face steps. -/
def rowBall (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (k : Fin 3) :
    EnclosingBall fun l : Fin (3 + 1) => orderPoint (HeatReadings.step v) (rowOrder k) l :=
  (certificateBall v k).transport (finRotate 4) (3 * TetraGram.volume v)⁻¹ 0
    (orderPoint_rowOrder v hv k)

/-- The radius of the ball of a representative order. -/
theorem radius_rowBall (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (k : Fin 3) :
    (rowBall v hv k).radius = (certificate v k).radius / (3 * TetraGram.volume v) := by
  have h := volume_pos v hv
  change |(3 * TetraGram.volume v)⁻¹| * (certificate v k).radius = _
  rw [abs_of_pos (by positivity), inv_mul_eq_div]

/-- The radius of every representative is at most the cumulative radius. -/
theorem radius_rowBall_le (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (k : Fin 3) :
    (rowBall v hv k).radius ≤ Rigidity.cumulativeRadius v := by
  have h := volume_pos v hv
  rw [radius_rowBall, Rigidity.cumulativeRadius]
  gcongr
  fin_cases k <;> simp

/-- The row contributes when it is a maximizer with all four vertices on its sphere. -/
def ContributingRow (v : Fin 4 → Point) (k : Fin 3) : Prop :=
  k ∈ winners v ∧ ∀ i, ‖points v k i - mean (points v k) (certificate v k).weight‖ =
    (certificate v k).radius

/-- Full contact of the scaled ball is the contact condition of the row. -/
theorem hasFullContact_rowBall (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (k : Fin 3) :
    HasFullContact (rowBall v hv k) (Rigidity.cumulativeRadius v) ↔ ContributingRow v k := by
  have h := volume_pos v hv
  have h1 : (rowBall v hv k).radius = Rigidity.cumulativeRadius v ↔ k ∈ winners v := by
    rw [radius_rowBall, Rigidity.cumulativeRadius, div_left_inj' (by positivity), winners,
      Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro he j
      rw [he]
      fin_cases j <;> simp
    · intro hj
      refine le_antisymm ?_ (max_le (hj 0) (max_le (hj 1) (hj 2)))
      fin_cases k <;> simp
  rw [HasFullContact, ContributingRow, h1]
  refine and_congr_right fun _ => ?_
  have h2 (l : Fin 4) : (rowBall v hv k).slack l =
      ((3 * TetraGram.volume v)⁻¹) ^ 2 * (certificateBall v k).slack (finRotate 4 l) :=
    (certificateBall v k).slack_transport (finRotate 4) _ 0 (orderPoint_rowOrder v hv k) l
  have h3 (i : Fin 4) : (certificateBall v k).slack i = 0 ↔
      ‖points v k i - mean (points v k) (certificate v k).weight‖ = (certificate v k).radius := by
    rw [EnclosingBall.slack, sub_eq_zero, eq_comm]
    exact pow_left_inj₀ (norm_nonneg _) (certificateBall v k).radius_nonneg two_ne_zero
  constructor
  · intro hs i
    rw [← h3]
    rcases ((certificateBall v k).weight_nonneg i).eq_or_lt with hw | hw
    · have h4 := hs ((finRotate 4).symm i) (by
        change (certificateBall v k).weight (finRotate 4 ((finRotate 4).symm i)) = 0
        rw [Equiv.apply_symm_apply, ← hw])
      rw [h2, Equiv.apply_symm_apply] at h4
      exact (mul_eq_zero.mp h4).resolve_left (by positivity)
    · exact (certificateBall v k).slack_eq_zero hw
  · intro hs l _
    rw [h2, (h3 _).mpr (hs _), mul_zero]

/-- The Gaussian multiplicity: the sum over the contributing rows of the Gaussian masses of their
cones of admissible displacements. -/
def coneMultiplicity (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) : ℝ≥0∞ := by
  classical
  exact ∑ k, if ContributingRow v k then coneMass (rowBall v hv k) else 0

end HearingTetrahedra.BridgeGerm
