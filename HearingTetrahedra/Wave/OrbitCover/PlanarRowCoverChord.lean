import HearingTetrahedra.FirstActive.PlanarHinges
import HearingTetrahedra.FirstActive.TwoMirrorGeometry
import HearingTetrahedra.FirstActive.ContactSet
import HearingTetrahedra.Wave.OrbitCover.Perpendicular
import HearingTetrahedra.Wave.ImageEvaluation.VertexClock
import HearingTetrahedra.Wave.FirstArrival.ShortTriangleAltitude
import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements

/-!
# The unfolded chord of a planar contact

A point `X` of an edge, on a face `a` which is orthogonal to the faces `c` and `d`, is reflected
in `c` and in `d`. The two points where the segment between the images meets `c` and `d` form
with `X` the planar contact triangle. A collapsed configuration has two disjoint pairs of
orthogonal faces and a corner at a vertex, which the wave types exclude.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.ContactTypes
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Face → Point}

/-- Two disjoint pairs of orthogonal faces put a tetrahedron in the partition type. -/
theorem partition_of_two_right_pairs (hv : AffineIndependent ℝ v) (σ : Equiv.Perm Face)
    (h01 : ⟪grad v (σ 0), grad v (σ 1)⟫ = 0) (h23 : ⟪grad v (σ 2), grad v (σ 3)⟫ = 0) :
    ∃ b : Bool, (SupportLabel.pair b).Holds v := by
  classical
  have sc : ∀ i : Face, steps v i = (-(3 * TetraGram.volume v)) • grad v i := by
    intro i
    have he := congrArg (WithLp.toLp 2) (outwardGradient_eq_outwardArea v hv i)
    have hh : -(grad v i) = (3 * TetraGram.volume v)⁻¹ • steps v i := by
      simpa [outwardGradient, steps, WithLp.toLp_smul] using he
    have h3 : (3 * TetraGram.volume v) ≠ 0 := (mul_pos (by norm_num) (volume_pos v hv)).ne'
    rw [neg_smul, ← smul_neg, hh, smul_smul, mul_inv_cancel₀ h3, one_smul]
  have dot : ∀ i j : Face, ⟪grad v i, grad v j⟫ = 0 → ⟪steps v i, steps v j⟫ = 0 := by
    intro i j h
    rw [sc, sc, real_inner_smul_left, real_inner_smul_right, h, mul_zero, mul_zero]
  have half : ∀ x z : Point, ⟪x, z - x⟫ = 0 → ‖x - (1 / 2 : ℝ) • z‖ = ‖z‖ / 2 := by
    intro x z h
    have hsq : ‖x - (1 / 2 : ℝ) • z‖ ^ 2 = (‖z‖ / 2) ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq] at h
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linear_combination -h
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have total : steps v (σ 0) + steps v (σ 1) + steps v (σ 2) + steps v (σ 3) = 0 := by
    have hb := (Equiv.sum_comp σ (grad v)).trans (grad_sum v)
    simp only [Fin.sum_univ_four] at hb
    rw [sc, sc, sc, sc, ← smul_add, ← smul_add, ← smul_add, hb, smul_zero]
  have h₀ : ‖steps v (σ 0) - (1 / 2 : ℝ) • (steps v (σ 0) + steps v (σ 1))‖ =
      ‖steps v (σ 0) + steps v (σ 1)‖ / 2 :=
    half _ _ (by rw [add_sub_cancel_left]; exact dot _ _ h01)
  have h₂ : ‖-steps v (σ 2) - (1 / 2 : ℝ) • (steps v (σ 0) + steps v (σ 1))‖ =
      ‖steps v (σ 0) + steps v (σ 1)‖ / 2 := by
    refine half _ _ ?_
    have e : steps v (σ 0) + steps v (σ 1) - -steps v (σ 2) = -steps v (σ 3) := by
      rw [sub_neg_eq_add]
      exact eq_neg_of_add_eq_zero_left total
    rw [e, inner_neg_left, inner_neg_right, neg_neg]
    exact dot _ _ h23
  by_cases hn : numerator (![0, steps v (σ 0), steps v (σ 0) + steps v (σ 1),
      -steps v (σ 2)] : Fin 4 → Point) = 0
  · exact ⟨true, σ, h₀, h₂, iff_of_true hn rfl⟩
  · exact ⟨false, σ, h₀, h₂, iff_of_false hn Bool.false_ne_true⟩

/-- A wave-type tetrahedron with two disjoint pairs of orthogonal faces has its
first active time below twice every altitude. -/
theorem below_altitude_of_two_right_pairs (hv : AffineIndependent ℝ v) (hs : WaveShape v)
    (σ : Equiv.Perm Face) (h01 : ⟪grad v (σ 0), grad v (σ 1)⟫ = 0)
    (h23 : ⟪grad v (σ 2), grad v (σ 3)⟫ = 0) {L : ℝ} (clock : firstActive v = (L : WithTop ℝ)) :
    L < 2 * minAltitude v := by
  obtain ⟨b, hb⟩ := partition_of_two_right_pairs hv σ h01 h23
  obtain ⟨l, hl, hold, hd⟩ := hs
  have he : SupportLabel.pair b = l := geometric_label_unique v hv hb hold
  subst he
  cases b
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (altitude v)
    have hj' : minAltitude v = altitude v j := hj
    have h := ImageEvaluation.firstActive_lt_altitude_of_partition hv hold (hd rfl) j
    rw [clock] at h
    rw [hj']
    exact WithTop.coe_lt_coe.mp h
  · exact hl.elim

/-- Strict triangle inequality at a corner which lies on a face that both other
corners miss. -/
theorem dist_lt_of_face {m : Face} {P Q R : Point} (hQ : bary v m Q = 0)
    (hP : 0 < bary v m P) (hR : 0 < bary v m R) : dist P R < dist P Q + dist Q R := by
  refine lt_of_le_of_ne (dist_triangle P Q R) fun h => ?_
  have hw : Q ∈ segment ℝ P R := mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp h.symm)
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  rw [bary_combination m P R hab] at hQ
  rcases ha.lt_or_eq with h' | h'
  · linarith [mul_pos h' hP, mul_nonneg hb hR.le]
  · rw [← h', zero_add] at hab
    rw [← h', hab, zero_mul, one_mul, zero_add] at hQ
    exact hR.ne' hQ

/-- The squared length of the chord between the reflections of the marked point
in the two orthogonal faces. -/
theorem chord_norm_sq {g h X : Point} {A B k : ℝ} (hA : ‖g‖ ^ 2 = A) (hB : ‖h‖ ^ 2 = B)
    (hk : ⟪g, h⟫ = k) (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hS : A + B + 2 * k ≠ 0) :
    ‖(X - (2 * ((B + k) / (A + B + 2 * k)) / B) • h) -
        (X - (2 * ((A + k) / (A + B + 2 * k)) / A) • g)‖ ^ 2 =
      4 * (A * B - k ^ 2) / (A * B * (A + B + 2 * k)) := by
  rw [sub_sub_sub_cancel_left, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right, hA, hB, hk]
  field_simp
  ring

end HearingTetrahedra.Wave.OrbitCover
