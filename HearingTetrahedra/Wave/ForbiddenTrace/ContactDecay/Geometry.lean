import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Class
import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover

/-! # Quadratic weights adapted to a cone chart

Dilations from the origin of a cone and translations along its edge directions preserve
the cone. Inside a ball where the solid is the cone, the corresponding quadratic weights
have a flow which preserves the solid. -/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped Topology InnerProductSpace ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open PeriodicTrace LocalModel
open ForbiddenArc

/-- Convex open sets with the same closure in a closed ball agree in the open ball. -/
theorem mem_iff_of_closure_eq {S S' : Set Point} (hS : Convex ℝ S) (hS' : Convex ℝ S')
    (oS : IsOpen S) (oS' : IsOpen S') {x₀ : Point} {r : ℝ}
    (h : closure S ∩ closedBall x₀ r = closure S' ∩ closedBall x₀ r) {x : Point}
    (hx : x ∈ ball x₀ r) : x ∈ S ↔ x ∈ S' := by
  have int {R : Set Point} (hR : Convex ℝ R) (oR : IsOpen R) : interior (closure R) = R := by
    rcases R.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [hR.interior_closure_eq_interior_of_nonempty_interior (by rwa [oR.interior_eq]),
        oR.interior_eq]
  have one {R R' : Set Point} (oR : IsOpen R) (hR' : Convex ℝ R') (oR' : IsOpen R')
      (e : closure R ∩ closedBall x₀ r = closure R' ∩ closedBall x₀ r) (hxR : x ∈ R) :
      x ∈ R' := by
    rw [← int hR' oR', mem_interior]
    refine ⟨R ∩ ball x₀ r, fun y hy => ?_, oR.inter isOpen_ball, hxR, hx⟩
    have h1 : y ∈ closure R ∩ closedBall x₀ r := ⟨subset_closure hy.1, ball_subset_closedBall hy.2⟩
    rw [e] at h1
    exact h1.1
  exact ⟨one oS hS' oS' h, one oS' hS oS h.symm⟩

variable {v : Face → Point}

theorem convex_opens (c : TetraCone v) : Convex ℝ (c.opens : Set Point) := by
  intro x hx y hy a b ha hb hab i hi
  have h1 := hx i hi
  have h2 := hy i hi
  have h3 : bary v i (a • x + b • y) = a * bary v i x + b * bary v i y := by
    have e1 := bary_sub v i (a • x + b • y) y
    have e2 := bary_sub v i x y
    have e3 : a • x + b • y - y = a • (x - y) := by
      have : b = 1 - a := by linarith
      rw [this]
      module
    rw [e3, real_inner_smul_right, ← e2] at e1
    linear_combination e1 - bary v i y * hab
  rw [h3]
  rcases ha.eq_or_lt with h0 | h0
  · have hb1 : b = 1 := by linarith
    rw [← h0, hb1]
    linarith
  · nlinarith [mul_pos h0 h1, mul_nonneg hb h2.le]

theorem convex_tetrahedronInterior (v : Face → Point) :
    Convex ℝ (tetrahedronInterior v : Set Point) := (convex_convexHull ℝ _).interior

/-- The weight of the dilations from a point. -/
def radialWeight (o : Point) : Quadratic := ⟨1, -((2 : ℝ) • o)⟩

/-- The weight of the translations along a direction. -/
def axialWeight (e : Point) : Quadratic := ⟨0, e⟩

theorem radial_act (o : Point) (s : ℝ) (x : Point) :
    ((radialWeight o).flow s).act x = o + Real.exp (2 * s) • (x - o) := by
  have h1 := (radialWeight o).mul_offset s
  have h2 : (radialWeight o).square = 1 := rfl
  have h3 : (radialWeight o).linear = -((2 : ℝ) • o) := rfl
  rw [h2, mul_one] at h1
  change Real.exp (2 * (radialWeight o).square * s) • x +
    (radialWeight o).offset s • (radialWeight o).linear = _
  rw [h2, h3, mul_one, ← h1]
  module

theorem axial_act (e : Point) (s : ℝ) (x : Point) :
    ((axialWeight e).flow s).act x = x + s • e := by
  change Real.exp (2 * (0 : ℝ) * s) • x + (axialWeight e).offset s • e = _
  have h : (axialWeight e).offset s = s := if_pos rfl
  rw [h, mul_zero, zero_mul, Real.exp_zero, one_smul]

variable {c : TetraCone v} {x₁ : Point} {r : ℝ}

/-- A weight whose flow preserves the cone has a flow which preserves the solid. -/
theorem preserves_of_cone (W : Quadratic)
    (h : closure (tetrahedronInterior v : Set Point) ∩ closedBall x₁ r =
      closure (c.opens : Set Point) ∩ closedBall x₁ r)
    (hW : ∀ s x, (W.flow s).act x ∈ c.opens ↔ x ∈ c.opens) :
    W.Preserves (tetrahedronInterior v) x₁ r := by
  intro s x hx hx'
  have e {y : Point} (hy : y ∈ ball x₁ r) : y ∈ (tetrahedronInterior v : Set Point) ↔
      y ∈ (c.opens : Set Point) :=
    mem_iff_of_closure_eq (convex_tetrahedronInterior v) (convex_opens c)
      (tetrahedronInterior v).isOpen c.opens.isOpen h hy
  exact (e hx').trans ((hW s x).trans (e hx).symm)

theorem radial_preserves
    (h : closure (tetrahedronInterior v : Set Point) ∩ closedBall x₁ r =
      closure (c.opens : Set Point) ∩ closedBall x₁ r) :
    (radialWeight c.origin).Preserves (tetrahedronInterior v) x₁ r := by
  refine preserves_of_cone _ h fun s x => ?_
  rw [radial_act, c.mem_opens, c.mem_opens]
  refine forall₂_congr fun i hi => ?_
  have h0 : bary v i c.origin = 0 := mem_faces.mp hi
  have e1 := bary_sub v i (c.origin + Real.exp (2 * s) • (x - c.origin)) c.origin
  have e2 := bary_sub v i x c.origin
  rw [add_sub_cancel_left, real_inner_smul_right, ← e2, h0, sub_zero, sub_zero] at e1
  rw [e1]
  exact mul_pos_iff_of_pos_left (Real.exp_pos _)

theorem axial_preserves {e : Point} (he : ∀ i ∈ faces v c.origin, ⟪grad v i, e⟫ = 0)
    (h : closure (tetrahedronInterior v : Set Point) ∩ closedBall x₁ r =
      closure (c.opens : Set Point) ∩ closedBall x₁ r) :
    (axialWeight e).Preserves (tetrahedronInterior v) x₁ r := by
  refine preserves_of_cone _ h fun s x => ?_
  rw [axial_act, c.mem_opens, c.mem_opens]
  refine forall₂_congr fun i hi => ?_
  have e1 := bary_sub v i (x + s • e) x
  rw [add_sub_cancel_left, real_inner_smul_right, he i hi, mul_zero, sub_eq_zero] at e1
  rw [e1]

/-- A bounded weight with the values of a quadratic weight on a bounded set. -/
theorem exists_agrees (W : Quadratic) {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) : ∃ a : Weight, W.Agrees a U := by
  obtain ⟨R, hR⟩ := hU.subset_closedBall (0 : Point)
  let b : ContDiffBump (0 : Point) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let m : SpaceTest := ⟨b, b.contDiff, b.hasCompactSupport⟩
  refine ⟨(m.times W.value W.contDiff_value).weight, fun x hx => ?_⟩
  change W.value x * b x = W.value x
  rw [b.one_of_mem_closedBall, mul_one]
  exact closedBall_subset_closedBall (by linarith [le_abs_self R]) (hR hx)

/-- The center value of the turn for the radial weight. -/
theorem radial_turn_value (o x₀ x₁ x₂ : Point) {τ₁ τ₂ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) :
    τ₁ * ((radialWeight o).value x₂ - (radialWeight o).value x₁) -
        τ₂ * ((radialWeight o).value x₁ - (radialWeight o).value x₀) -
        (radialWeight o).square * (τ₁ * τ₂ * (τ₁ + τ₂)) =
      τ₁ * τ₂ * ((‖x₂ - o‖ ^ 2 - ‖x₁ - o‖ ^ 2) / τ₂ - (‖x₁ - o‖ ^ 2 - ‖x₀ - o‖ ^ 2) / τ₁ -
        (τ₁ + τ₂)) := by
  have e (x : Point) : (radialWeight o).value x = ‖x - o‖ ^ 2 - ‖o‖ ^ 2 := by
    change 1 * ‖x‖ ^ 2 + ⟪-((2 : ℝ) • o), x⟫ = _
    rw [norm_sub_sq_real, inner_neg_left, real_inner_smul_left, real_inner_comm]
    ring
  have e2 : (radialWeight o).square = 1 := rfl
  rw [e, e, e, e2]
  field_simp
  ring

/-- The center value of the turn for the axial weight. -/
theorem axial_turn_value (e x₀ x₁ x₂ : Point) {τ₁ τ₂ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) :
    τ₁ * ((axialWeight e).value x₂ - (axialWeight e).value x₁) -
        τ₂ * ((axialWeight e).value x₁ - (axialWeight e).value x₀) -
        (axialWeight e).square * (τ₁ * τ₂ * (τ₁ + τ₂)) =
      τ₁ * τ₂ * ⟪e, τ₂⁻¹ • (x₂ - x₁) - τ₁⁻¹ • (x₁ - x₀)⟫ := by
  have e1 (x : Point) : (axialWeight e).value x = ⟪e, x⟫ := by
    change 0 * ‖x‖ ^ 2 + ⟪e, x⟫ = _
    rw [zero_mul, zero_add]
  have e2 : (axialWeight e).square = 0 := rfl
  rw [e1, e1, e1, e2, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inner_sub_right, inner_sub_right]
  field_simp
  ring

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
