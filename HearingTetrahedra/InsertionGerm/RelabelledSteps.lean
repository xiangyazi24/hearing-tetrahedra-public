import HearingTetrahedra.BridgeGerm.TetraOrders
import HearingTetrahedra.BridgeGerm.MomentExpansion
import HearingTetrahedra.BridgeGerm.FourContactLeading

/-!
# Relabelling of the steps

The normalized moment does not depend on the labelling of the steps, and the hypotheses on the
steps are invariant.  The cumulative points of the relabelled steps of a tetrahedron are the three
rows of cumulative area vectors.
-/

noncomputable section

open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw TetraGram CumulativeOrders ContactTypes

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

/-- The normalized moment is invariant under relabelling. -/
theorem normalizedMoment_relabel [FiniteDimensional ℝ V] (a : Fin (n + 1) → V)
    (π : Equiv.Perm (Fin (n + 1))) (R : ℝ) (N : ℕ) :
    normalizedMoment (a ∘ π) R N = normalizedMoment a R N := by
  have h (ω : BridgeSpace V) :
      ∏ i, ENNReal.ofReal (Real.exp (√N * lineMax ((a ∘ π) i) ω)) =
        ∏ i, ENNReal.ofReal (Real.exp (√N * lineMax (a i) ω)) :=
    Equiv.prod_comp π fun i => ENNReal.ofReal (Real.exp (√N * lineMax (a i) ω))
  simp only [normalizedMoment, h]

/-- A linear relation of steps with sum zero whose last steps are independent is constant. -/
theorem eq_of_sum_smul_eq_zero {a : Fin (n + 1) → V} (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) {w : Fin (n + 1) → ℝ}
    (hw : ∑ i, w i • a i = 0) (i j : Fin (n + 1)) : w i = w j := by
  have h0 : ∑ i, (w i - w 0) • a i = 0 := by
    simp only [sub_smul, sum_sub_distrib, ← smul_sum, ha, smul_zero, sub_zero, hw]
  rw [Fin.sum_univ_succ, sub_self, zero_smul, zero_add] at h0
  have h1 := Fintype.linearIndependent_iff.mp hb _ h0
  have h2 (i : Fin (n + 1)) : w i = w 0 := by
    refine Fin.cases rfl (fun i => ?_) i
    exact sub_eq_zero.mp (h1 i)
  rw [h2 i, h2 j]

/-- Independence of the last steps is invariant under relabelling. -/
theorem linearIndependent_relabel {a : Fin (n + 1) → V} (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) (π : Equiv.Perm (Fin (n + 1))) :
    LinearIndependent ℝ fun j : Fin n => (a ∘ π) j.succ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let w : Fin (n + 1) → ℝ := Fin.cons 0 g
  have h1 : ∑ i, w (π.symm i) • a i = 0 := by
    rw [← Equiv.sum_comp π]
    simp only [Equiv.symm_apply_apply]
    rw [Fin.sum_univ_succ]
    simpa [w] using hg
  have h2 := eq_of_sum_smul_eq_zero ha hb h1 (π j.succ) (π 0)
  simpa [w] using h2

end General

/-- The relabelled normalized steps of a tetrahedron. -/
def labelledStep (v : Fin 4 → Point) (π : Equiv.Perm (Fin 4)) : Fin 4 → Point :=
  HeatReadings.step v ∘ π

/-- The relabelled steps are the scaled area vectors. -/
theorem labelledStep_eq (v : Fin 4 → Point) (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    labelledStep v π i = (3 * TetraGram.volume v)⁻¹ • steps v (π i) := faceStep_eq v (π i)

/-- The relabelled steps have sum zero. -/
theorem sum_labelledStep {v : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (π : Equiv.Perm (Fin 4)) : ∑ i, labelledStep v π i = 0 :=
  (Equiv.sum_comp π (HeatReadings.step v)).trans (sum_faceStep v hv)

/-- The relabelled steps are nonzero. -/
theorem labelledStep_ne_zero {v : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (π : Equiv.Perm (Fin 4)) (i : Fin 4) : labelledStep v π i ≠ 0 := faceStep_ne_zero v hv _

/-- The last relabelled steps are independent. -/
theorem linearIndependent_labelledStep {v : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (π : Equiv.Perm (Fin 4)) : LinearIndependent ℝ fun j : Fin 3 => labelledStep v π j.succ :=
  linearIndependent_relabel (sum_faceStep v hv) (linearIndependent_faceStep v hv) π

/-- **The cumulative points of the representatives.** -/
theorem orderPoint_labelledStep {v : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (π : Equiv.Perm (Fin 4)) (k : Fin 3) (l : Fin 4) :
    orderPoint (labelledStep v π) (rowOrder k) l = (3 * TetraGram.volume v)⁻¹ •
      cumulativeOrdersOfSteps (steps v ∘ π) k (finRotate 4 l) + 0 := by
  set u := steps v ∘ π with hu
  have h : ∑ i, u i = 0 := (Equiv.sum_comp π (steps v)).trans (sum_steps v hv)
  rw [Fin.sum_univ_four] at h
  have h2 : u 2 = -(u 0 + u 1 + u 3) := by
    refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ h)
    abel
  have h3 : u 3 = -(u 0 + u 1 + u 2) := by
    refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ h)
    abel
  have hsum (f : Fin 3 → Point) (m : ℕ) :
      ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => (j : ℕ) < m), f j =
      (if 0 < m then f 0 else 0) + (if 1 < m then f 1 else 0) + if 2 < m then f 2 else 0 := by
    rw [Finset.sum_filter, Fin.sum_univ_three]
    rfl
  have hrow : orderPoint u (rowOrder k) l = cumulativeOrdersOfSteps u k (finRotate 4 l) := by
    rw [orderPoint, hsum]
    fin_cases k <;> fin_cases l <;>
      simp [rowOrder, cumulativeOrdersOfSteps, cumulativeOrders, Equiv.swap_apply_def] <;>
      first
        | (rw [h3]; abel)
        | (rw [h2]; abel)
  rw [add_zero, ← hrow, orderPoint, orderPoint, smul_add, Finset.smul_sum]
  simp only [labelledStep_eq, hu, Function.comp_apply]

/-- The enclosing ball given by a support certificate. -/
def ballOfRow {p : Fin 4 → Point} (g : Row p) : EnclosingBall p where
  weight := g.weight
  weight_nonneg := g.simplex.1
  weight_sum := g.simplex.2
  radius := g.radius
  radius_nonneg := (norm_nonneg _).trans (g.encloses 0)
  encloses := g.encloses
  touches := g.touches

/-- The enclosing ball of a representative order. -/
def representativeBall {v : Fin 4 → Point} (hv : AffineIndependent ℝ v) (π : Equiv.Perm (Fin 4))
    (g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ π) k)) (k : Fin 3) :
    EnclosingBall fun l : Fin (3 + 1) => orderPoint (labelledStep v π) (rowOrder k) l :=
  (ballOfRow (g k)).transport (finRotate 4) (3 * TetraGram.volume v)⁻¹ 0
    (orderPoint_labelledStep hv π k)

/-- The radius of the ball of a representative order. -/
theorem radius_representativeBall {v : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (π : Equiv.Perm (Fin 4)) (g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ π) k)) (k : Fin 3) :
    (representativeBall hv π g k).radius = (g k).radius / (3 * TetraGram.volume v) := by
  have h := volume_pos v hv
  change |(3 * TetraGram.volume v)⁻¹| * (g k).radius = _
  rw [abs_of_pos (by positivity), inv_mul_eq_div]

/-- The balls of the oriented orders. -/
def orientedStepBall {v : Fin 4 → Point} (hv : AffineIndependent ℝ v) (π : Equiv.Perm (Fin 4))
    (g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ π) k)) : ∀ p : Fin 3 × Bool,
      EnclosingBall fun l : Fin (3 + 1) => orderPoint (labelledStep v π) (orientedOrder p) l
  | (k, false) => representativeBall hv π g k
  | (k, true) => reversedBall (sum_labelledStep hv π) (representativeBall hv π g k)

/-- The radii of the oriented orders. -/
theorem radius_orientedStepBall {v : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (π : Equiv.Perm (Fin 4)) (g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ π) k))
    (p : Fin 3 × Bool) : (orientedStepBall hv π g p).radius =
      (g p.1).radius / (3 * TetraGram.volume v) := by
  obtain ⟨k, _ | _⟩ := p
  · exact radius_representativeBall hv π g k
  · exact (radius_reversedBall (sum_labelledStep hv π) _).trans (radius_representativeBall hv π g k)

end HearingTetrahedra.InsertionGerm
