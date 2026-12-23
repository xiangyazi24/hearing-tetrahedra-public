import HearingTetrahedra.Wave.OrbitCover.OpticalEndNear
import HearingTetrahedra.Wave.OrbitCover.RowMirrorTriangle

/-!
# The local chart at a ray that carries an optical row

At the ray of a two-mirror row whose frozen angle is a pole the periodic rays of the same length
form, modulo time shifts, a one sided family, and no other row of the census is carried by this
ray.
-/

noncomputable section

open Set WithLp Matrix
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.ActiveRow HearingTetrahedra.Inverse HearingTetrahedra.AreaNormals
open Geometry HearingTetrahedra.Wave.FirstArrival
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}

/-- The least triangle of a two-mirror row with an optical frozen angle. -/
theorem opticalTriangle_of_row (P : PhysicalRow v hv L hL) (h : OpticalTwoMirror P.row) :
    ∃ (p q : Point) (κ : ℝ),
      MirrorTriangle v (P.ρ 0) (P.ρ 1) (P.ρ 2) (P.ρ 3) (mirrorFoot v P.ρ P.s)
        (activeFoot v P.ρ P.t) p q κ L ∧
      OpticalAngle v (P.ρ 0) (P.ρ 1) (mirrorFoot v P.ρ P.s) (activeFoot v P.ρ P.t) := by
  obtain ⟨hC, hpole⟩ := h
  obtain ⟨p, q, κ, T⟩ := leastTriangle_of_row P hC
  have hQ0 := P.row.key.Qpos
  set Q := P.row.key.Q with hQ
  set w := periodVertices v L hL with hw
  have hwi : AffineIndependent ℝ w := affineIndependent_periodVertices hv L hL
  set ρ := P.ρ
  have hc : 0 < 2 / L := by positivity
  have hgrad (m : Face) : grad w m = (L / 2) • grad v m := by
    have h1 : grad w m = (2 / L)⁻¹ • grad v m := grad_smul v hv hc m
    rw [h1, inv_div]
  have hN (m : Face) : toLp 2 (baryNormal w m) = -((L / 2) • grad v m) := by
    rw [baryNormal_eq_outwardGradient w hwi, CumulativeOrders.outwardGradient, toLp_ofLp, hgrad]
  have hnormal : L / 2 * ‖grad v (ρ 2) + grad v (ρ 3)‖ = Q := by
    have h1 : ‖toLp 2 (baryNormal w (ρ 2) + baryNormal w (ρ 3))‖ = Q := by
      rw [← len_toLp_norm, hQ, row_key_Q]
    rwa [toLp_add, hN, hN, ← neg_add, ← smul_add, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity)] at h1
  have balance := T.balance
  have hray := T.ray
  have hκ := T.scale
  have hangle : P.row.key.angle = dihedral v (ρ 0) (ρ 1) := row_key_angle_eq_dihedral P
  set A := mirrorFoot v ρ P.s with hA
  set B := activeFoot v ρ P.t with hB
  refine ⟨p, q, κ, T, areaFrozenAngle v L hL P.ρ P.row.key, P.frozen_chart, ?_, ?_⟩
  · have h1 := row_frozen_sin P
    have h2 (n : Face) : rowArea P n = L / 2 * ‖grad v (ρ n)‖ := by
      rw [rowArea, len_baryNormal_norm _ hwi, hgrad, norm_smul,
        Real.norm_of_nonneg (by positivity)]
    have h3 := cos_dihedral hv (ρ 0) (ρ 1)
    have h5 : ‖B - A‖ = κ * (2 / L * Q) := by
      rw [hray, eq_neg_of_add_eq_zero_left balance, norm_smul, norm_neg,
        Real.norm_of_nonneg hκ.le, ← hnormal]
      field_simp
    rw [h1, h5, ← hQ, h2, h2, hangle, hray, real_inner_smul_left, inner_add_left,
      real_inner_self_eq_norm_sq, real_inner_comm (grad v (ρ 0)), h3]
    field_simp
    ring
  · have h1 : P.row.key.den (Real.tan (areaFrozenAngle v L hL ρ P.row.key)) = 0 := by
      by_contra h0
      rw [P.frozen_computed, areaFrozen, frozenOfAngle, dif_neg h0] at hpole
      exact hpole
    have h2 := abs_lt.mp P.frozen_chart
    rw [Key.den, Real.arctan_tan h2.1 h2.2] at h1
    rw [← hangle]
    exact sub_eq_zero.mp h1

/-- Every contact set carried by a ray along the least triangle is that of the triangle. -/
theorem MirrorTriangle.contactSet_of_carried {i j k l : Face} {A B P Q : Point} {κ : ℝ}
    (T : MirrorTriangle v i j k l A B P Q κ L) {y : Path} (hy : y ∈ rays v L)
    (hvis : OrderedVisits y L (A, P, Q)) {C : Set Point}
    (h : Carries v L (range (timeShift y)) C) : C = contactSet (A, P, Q) := by
  obtain ⟨q, rfl, hf, hp, _, ⟨a, rfl⟩, t₀, -, -, -, -, -, e₀, -, -⟩ := h
  obtain ⟨n₁, n₂, hn, m₁, m₂⟩ := hf.2.2.2.1
  rw [← e₀, mem_faces, timeShift_apply] at m₁ m₂
  have h0 : q.1 = A := by
    rw [← e₀, timeShift_apply]
    exact T.eq_foot hy hvis hn.1 m₁ m₂
  rcases T.corners_of_feasible h0 hf hp with h | h
  · rw [h]
  · rw [h, contactSet, contactSet]
    change convexHull ℝ {A, Q, P} = convexHull ℝ {A, P, Q}
    rw [pair_comm]

/-- **The chart at a ray that carries an optical row.** All periodic rays near the ray are, up to
time shifts, the members of a one sided family, and exactly one row is carried. -/
theorem localOpticalChart_of_carried {n : ℕ} {rows : Fin n → PhysicalRow v hv L hL}
    (census : CompleteFirstActiveCensus v hv L hL rows) {i : Fin n}
    (h : OpticalTwoMirror (rows i).row) {y : Path} (hy : y ∈ rays v L)
    (hcar : Carries v L (range (timeShift y)) (rows i).contact) : LocalOpticalChart rows y := by
  obtain ⟨p, r, κ, T, hopt⟩ := opticalTriangle_of_row (rows i) h
  set A := mirrorFoot v (rows i).ρ (rows i).s
  have hcontact : (rows i).contact = contactSet (A, p, r) := by
    rcases T.corners_of_feasible (rows i).cycle_contact (rows i).cycle_feasible
      (rows i).cycle_clock with h | h
    · rw [PhysicalRow.contact, h]
    · rw [PhysicalRow.contact, h, contactSet, contactSet]
      change convexHull ℝ {A, r, p} = convexHull ℝ {A, p, r}
      rw [pair_comm]
  obtain ⟨⟨a₁, e₁⟩, ⟨a₂, e₂⟩, a₃, e₃⟩ :
      (∃ t, y t = A) ∧ (∃ t, y t = p) ∧ ∃ t, y t = r := by
    obtain ⟨q, hq, hqf, hqp, _, ⟨a, rfl⟩, t₀, t₁, t₂, -, -, -, e₀, e₁, e₂⟩ := hcar
    refine T.corners_mem hqf hqp (hq.trans hcontact) (C := {u | ∃ t, y t = u}) ?_
    intro u hu
    simp only [mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨t₀ + a, e₀⟩
    · exact ⟨t₁ + a, e₁⟩
    · exact ⟨t₂ + a, e₂⟩
  have unique {C : Set Point} (h1 : ∀ D, Carries v L (range (timeShift y)) D → D = C)
      (j : Fin n) (hj : Carries v L (range (timeShift y)) (rows j).contact) : j = i :=
    census.injOn (mem_univ j) (mem_univ i) ((h1 _ hj).trans (h1 _ hcar).symm)
  refine Or.inr ?_
  rcases ordered_or_flipped (PeriodicRay.periodic hy) hL ⟨a₁, e₁⟩ ⟨a₂, e₂⟩ ⟨a₃, e₃⟩ with hvis | hvis
  · exact ⟨T.exists_bandChart hopt hy hvis, i, hcar, h,
      unique fun _ hD => T.contactSet_of_carried hy hvis hD⟩
  · exact ⟨T.swapMirror.exists_bandChart hopt hy hvis, i, hcar, h,
      unique fun _ hD => T.swapMirror.contactSet_of_carried hy hvis hD⟩

end HearingTetrahedra.Wave.OrbitCover
