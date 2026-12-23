import HearingTetrahedra.Wave.RowEvaluation.FeetRadius
import HearingTetrahedra.Wave.RowEvaluation.RetracedPiece

/-!
# The chain along a retraced perpendicular

The ray starts near the active edge, crosses it, runs through free gaps to the mirror edge, is
turned around there, and runs back through free gaps to the base point.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.ActiveRow HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ImageEvaluation
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation.RetracedFeet

variable {v : Fin 4 → Point} {i j k l : Face} {A B d : Point} {row : Row} {L : ℝ}
  {e e' : Point ≃ᵃⁱ[ℝ] Point} {φ c : ℝ} {ε : Point}
  (F : RetracedFeet v i j k l A B d row L e e' φ c ε)

include F

/-- The gaps after the active edge. The times `2 x`, `2 x + a`, `L / 2 - a` and `L / 2` are the
ends of the first and of the last free gap before the mirror edge. -/
theorem exists_tail {x : ℝ} (hx : 0 < x) (hxL : 8 * x ≤ L / 2)
    (hB : ∀ z ∈ Metric.ball B (8 * x), 0 < bary v i z ∧ 0 < bary v j z) {y : Path}
    (hper : Function.Periodic y L) (hy : Runs y A d L x) {ν : ℝ} (hν : 0 < ν)
    (hin : ∀ T ∈ Icc x (L / 2 - x), Metric.ball (A + T • d) ν ⊆
      (tetrahedronInterior v : Set Point)) :
    ∃ (μ a : ℝ) (τ : Set ℝ), 0 < μ ∧ μ ≤ x ∧ μ ≤ ν ∧ 0 < a ∧ x + x + a ≤ L / 2 ∧
      x + x ∈ τ ∧ x + x + a ∈ τ ∧ L / 2 - a ∈ τ ∧ L / 2 ∈ τ ∧
        HasTail v (fun T => A + T • d) y (halfTurn e') (A + x • d) L x μ τ
          (AffineIsometryEquiv.refl ℝ Point) x := by
  have hd := F.norm_dir
  let μ := min (ν / 2) x
  have hμ : 0 < μ := lt_min (half_pos hν) hx
  have hμx : μ ≤ x := min_le_right _ _
  have hμν : μ ≤ ν / 2 := min_le_left _ _
  obtain ⟨n, hn⟩ := exists_nat_gt ((L / 2 - 2 * x) / μ)
  let a := (L / 2 - 2 * x) / (n + 2 : ℕ)
  have hn0 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
  have ha : 0 < a := div_pos (by linarith) hn0
  have hna : (n + 2 : ℕ) * a = L / 2 - 2 * x := mul_div_cancel₀ _ hn0.ne'
  have haμ : a ≤ μ := by
    rw [div_le_iff₀ hn0]
    rw [div_lt_iff₀ hμ] at hn
    push_cast
    linarith
  have hsmall {T : ℝ} (hT : T ∈ Icc x (L / 2 - x)) : Metric.ball (A + T • d) (a + μ) ⊆
      (tetrahedronInterior v : Set Point) :=
    (Metric.ball_subset_ball (by linarith)).trans (hin T hT)
  have hle {m : ℕ} (hm : m < n + 2) : 0 ≤ m * a ∧ m * a + a ≤ L / 2 - 2 * x := by
    have h1 : ((m : ℝ) + 1) ≤ (n + 2 : ℕ) := by exact_mod_cast hm
    refine ⟨by positivity, ?_⟩
    rw [← hna]
    nlinarith
  have hend : HasTail v (fun T => A + T • d) y (halfTurn e') (A + x • d) L x μ ∅ (halfTurn e')
      (L / 2 + x + (n + 2 : ℕ) * a) := by
    rw [hna, show L / 2 + x + (L / 2 - 2 * x) = L - x by ring]
    exact hasTail_end (F.halfTurn_line x)
  obtain ⟨τ₁, h1, -, -⟩ := hend.free_many ha (x := fun T => A + (L - T) • d) (n + 2)
    (fun m hm => by
      obtain ⟨h2, h3⟩ := hle hm
      refine ⟨?_, hsmall ⟨by linarith, by linarith⟩, ?_⟩
      · rw [F.halfTurn_line, sub_sub_cancel]
      · have h4 := hper (L / 2 + x + m * a + x - L)
        rw [sub_add_cancel] at h4
        rw [h4, hy _ ⟨by linarith, by linarith⟩, abs_of_nonpos (by linarith)]
        congr 2
        ring)
  have h2 : HasTail v (fun T => A + T • d) y (halfTurn e') (A + x • d) L x μ
      (insert (L / 2 - x + x) τ₁) (AffineIsometryEquiv.refl ℝ Point) (L / 2 - x) := by
    rw [show L / 2 + x = L / 2 - x + 2 * x by ring] at h1
    have hball : ∀ z ∈ Metric.ball (A + (L / 2 - x) • d) (2 * x + μ),
        0 < bary v i z ∧ 0 < bary v j z := by
      intro z hz
      apply hB
      have h3 : dist (A + (L / 2 - x) • d) B = x := by
        rw [F.direction, dist_eq_norm, show A + (L / 2 - x) • d - (A + (L / 2) • d) = -(x • d) by
          module, norm_neg, norm_smul, hd, mul_one, Real.norm_of_nonneg hx.le]
      rw [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z (A + (L / 2 - x) • d) B]
    refine h1.mirror (by positivity) ?_ ?_ (F.agree_passive hball) ?_
    · rw [F.halfTurn_line]
      congr 2
      ring
    · exact (F.mem_passive (hball _ (Metric.mem_ball_self (by positivity)))).mp
        (F.mem_interior (by linarith) (by linarith))
    · rw [hy _ ⟨by linarith, by linarith⟩, abs_of_nonneg (by linarith), add_sub_cancel_right]
  rw [show L / 2 - x = x + (n + 2 : ℕ) * a by rw [hna]; ring] at h2
  obtain ⟨τ, h3, h4, h5⟩ := h2.free_many ha (x := fun T => A + T • d) (n + 2) (fun m hm => by
    obtain ⟨h2, h3⟩ := hle hm
    refine ⟨rfl, hsmall ⟨by linarith, by linarith⟩, ?_⟩
    rw [hy _ ⟨by linarith, by linarith⟩, abs_of_nonneg (by linarith), add_sub_cancel_right])
  have haL : x + x + a ≤ L / 2 := by
    have h6 := (hle (m := 0) (by omega)).2
    rw [Nat.cast_zero, zero_mul, zero_add] at h6
    linarith
  refine ⟨μ, a, τ, hμ, hμx, by linarith, ha, haL, ?_, ?_, ?_, ?_, h3⟩
  · have h6 := h5 0 (by omega)
    rwa [Nat.cast_zero, zero_mul, add_zero] at h6
  · have h6 := h5 1 (by omega)
    rwa [Nat.cast_one, one_mul, add_right_comm] at h6
  · have h6 := h5 (n + 1) (by omega)
    have h7 : x + ((n + 1 : ℕ) : ℝ) * a + x = L / 2 - a := by
      push_cast at hna ⊢
      linarith
    rwa [h7] at h6
  · refine h4 (Or.inl ?_)
    rw [hna]
    ring

/-- **The chain along a retraced perpendicular.** -/
theorem exists_ray (hQ : row.key.Q = 1) {x : ℝ} (hx : 0 < x) (hxL : 8 * x ≤ L / 2)
    (hA : ∀ z ∈ Metric.ball A (8 * x), 0 < bary v k z ∧ 0 < bary v l z)
    (hB : ∀ z ∈ Metric.ball B (8 * x), 0 < bary v i z ∧ 0 < bary v j z) {y : Path}
    (hper : Function.Periodic y L) (hy : Runs y A d L x) :
    ∃ (r : ℕ) (D : RetracedRay r) (a : ℝ), D.Fits row L ∧ RetracedRay.HasModels v D row ∧
      D.base = A + x • d ∧ D.frame 0 = -d ∧
        (∀ l, D.center l.castSucc = y (lateTime L D.delay l)) ∧ 0 < a ∧ x + x + a ≤ L / 2 ∧
          ∀ t ∈ ({x + x, x + x + a, L / 2 - a, L / 2} : Set ℝ), ∃ l, lateTime L D.delay l = t := by
  have hd := F.norm_dir
  obtain ⟨ν, hν, hin⟩ := F.exists_inner_radius hx
  obtain ⟨μ, a, τ, hμ, hμx, hμν, ha, haL, t1, t2, t3, t4, r, W, p, g, b, q, h⟩ :=
    F.exists_tail hx hxL hB hper hy hν hin
  obtain ⟨o, ho, ho0⟩ := exists_rayFrame e φ F.angle x
  rw [F.edgeRay_eq] at ho
  have hfirst : o 0 = -d := by
    apply e.linearIsometryEquiv.injective
    rw [ho0, map_neg, F.ray]
  have hP : (fun T => A + T • d) = edgeRay e φ := funext fun T => (F.edgeRay_eq T).symm
  have hr : r ≠ 0 := by
    rintro rfl
    have h1 := h.total
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
    linarith
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  let D : RetracedRay r :=
    { edge := e, azimuth := φ, cosine := c, start := x, reach := x, frame := o, base := A + x • d
      model := W, place := p, image := g, delay := b, center := q }
  refine ⟨r, D, a, ?_, ⟨μ, hμ, ?_⟩, rfl, hfirst, h.places, ha, haL, ?_⟩
  · exact
      { half := hQ
        azimuth_mem := F.azimuth_mem
        azimuth_lt := F.azimuth_lt
        regular := F.regular
        value := F.value
        angle := F.angle
        start_pos := hx
        reach_pos := hx
        frame := ho
        turn := fun z => by
          have h1 : D.turn z = halfTurn e' z := h.turn z
          rw [h1]
          exact F.isHalfTurn z
        unfolds := hP ▸ h.unfolds
        returns := h.last
        total := by
          have h1 := h.total
          change x + x + ∑ j, b j = L
          linarith
        sign := h.sign }
  · refine fun j => Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
    · refine F.agree_active (R := x + x + μ) (x := A + x • d) fun z hz => hA z ?_
      have h3 : dist (A + x • d) A = x := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hd, mul_one, Real.norm_of_nonneg hx.le]
      rw [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z (A + x • d) A]
    · have h1 : D.markCenter (Fin.last (r + 1)).succ = A + x • d := h.last
      have h2 : D.gapDelay (Fin.last (r + 1)).succ = 0 := by
        rw [Fin.succ_last]
        exact D.gapDelay_facts.2.2
      have h3 : D.models row (Fin.last (r + 1)).succ = .free := by
        simp only [RetracedRay.models, Fin.cons_succ, Fin.snoc_last]
      rw [h1, h2, h3, zero_add, inter_eq_right.mpr ((Metric.ball_subset_ball hμν).trans
        (hin x ⟨le_rfl, by linarith⟩))]
      exact (univ_inter _).symm
    · have h1 := h.agree j
      have h2 := D.gapDelay_facts.2.1 j
      have h3 : D.models row j.castSucc.succ = W j := by
        simp only [RetracedRay.models, Fin.cons_succ, Fin.snoc_castSucc, D]
      have h4 : D.places j.castSucc.succ = p j := by
        simp only [RetracedRay.places, Fin.cons_succ, Fin.snoc_castSucc, D]
      rw [h2, h3, h4]
      exact h1
  · rintro t (rfl | rfl | rfl | rfl)
    · exact h.times _ t1
    · exact h.times _ t2
    · exact h.times _ t3
    · exact h.times _ t4

end HearingTetrahedra.Wave.RowEvaluation.RetracedFeet
