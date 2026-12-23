import HearingTetrahedra.Wave.ImageEvaluation.DirectedOrbit
import HearingTetrahedra.Wave.OrbitCover.RetracedCover
import HearingTetrahedra.Wave.RowEvaluation.InteriorRay
import HearingTetrahedra.Wave.RowEvaluation.RetracedFeet

/-!
# The periodic ray along a retraced perpendicular

The ray runs from one foot to the other and back. Any periodic ray that passes a few points of
the perpendicular at the right times is this ray.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ImageEvaluation
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {i j k l : Face} {A B d : Point} {row : Row} {L : ℝ}
  {e e' : Point ≃ᵃⁱ[ℝ] Point} {φ c : ℝ} {ε : Point}

/-- The path runs along the perpendicular, with the active foot at the time `x`. -/
def Runs (y : Path) (A d : Point) (L x : ℝ) : Prop :=
  ∀ t ∈ Icc (x - L / 2) (x + L / 2), y t = A + |t - x| • d

namespace RetracedFeet

variable (F : RetracedFeet v i j k l A B d row L e e' φ c ε)

include F

/-- The direction is a unit vector. -/
theorem norm_dir : ‖d‖ = 1 := by
  rw [← e.linearIsometryEquiv.norm_map, F.ray, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    parts_norm_sq φ]
  have h1 := azimuthVector_parts φ 1
  rw [one_smul] at h1
  rw [h1.1, h1.2.1, h1.2.2]
  norm_num

/-- The points between the feet are interior points. -/
theorem inside {T : ℝ} (h0 : 0 < T) (h1 : T < L / 2) (m : Face) : 0 < bary v m (A + T • d) := by
  have hP := F.perpendicular
  have hH : 0 < L / 2 := half_pos hP.pos
  have h2 : A + T • d = (1 - T / (L / 2)) • A + (T / (L / 2)) • B := by
    rw [F.direction, smul_add, smul_smul, div_mul_cancel₀ _ hH.ne']
    module
  have h3 : 0 < T / (L / 2) := div_pos h0 hH
  have h4 : 0 < 1 - T / (L / 2) := sub_pos.mpr ((div_lt_one hH).mpr h1)
  rw [h2, OrbitCover.bary_combination m A B (by ring)]
  rcases hP.cover m with rfl | rfl | rfl | rfl
  · rw [hP.A_i, mul_zero, zero_add]
    exact mul_pos h3 hP.B_i
  · rw [hP.A_j, mul_zero, zero_add]
    exact mul_pos h3 hP.B_j
  · rw [hP.B_k, mul_zero, add_zero]
    exact mul_pos h4 hP.A_k
  · rw [hP.B_l, mul_zero, add_zero]
    exact mul_pos h4 hP.A_l

/-- A periodic ray that visits the two feet half a period apart runs along the perpendicular. -/
theorem runs {y : Path} (hy : y ∈ rays v L) {x : ℝ} (h1 : y x = A) (h2 : y (x + L / 2) = B) :
    Runs y A d L x := by
  have hd := F.norm_dir
  have hlip := lipschitz_of_periodicRay hy
  have h3 : y (x - L / 2) = B := by
    have h4 := PeriodicRay.periodic hy (x - L / 2)
    rw [← h4, ← h2]
    congr 1
    ring
  intro t ht
  rcases le_total x t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine line_of_lipschitz hlip hd h1 (b := x + L / 2) ?_ t ⟨h, ht.2⟩
    rw [h2, add_sub_cancel_left, F.direction]
  · have h4 := line_of_lipschitz hlip (a := x - L / 2) (b := x) (p := B) (d := -d)
      (by rwa [norm_neg]) h3 (by
        rw [h1, F.direction]
        module) t ⟨ht.1, h⟩
    rw [h4, abs_of_nonpos (sub_nonpos.mpr h), F.direction]
    module

omit F in
/-- Two periodic paths along the perpendicular with the same time at the foot are equal. -/
theorem runs_unique {y z : Path} (hL : 0 < L) (hy : Function.Periodic y L)
    (hz : Function.Periodic z L) {x : ℝ} (h1 : Runs y A d L x) (h2 : Runs z A d L x) : y = z := by
  ext1 t
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hL t (x - L / 2)
  have h3 := hy.zsmul n t
  have h4 := hz.zsmul n t
  have h5 : t + n • L ∈ Icc (x - L / 2) (x + L / 2) := ⟨hn.1, by linarith [hn.2]⟩
  rw [← h3, ← h4, h1 _ h5, h2 _ h5]

/-- A periodic ray that passes the ends of the first and of the last free gap before the mirror
edge at the right times runs along the perpendicular. -/
theorem runs_of_visits {y : Path} (hy : y ∈ rays v L) {x a : ℝ} (hx : 0 < x) (hx2 : 2 * x < L / 2)
    (ha : 0 < a) (h1 : y (x + x) = A + x • d) (h2 : y (x + x + a) = A + (x + a) • d)
    (h3 : y (L / 2 - a) = A + (L / 2 - x - a) • d) (h4 : y (L / 2) = A + (L / 2 - x) • d) :
    Runs y A d L x := by
  have hd := F.norm_dir
  have hlip := lipschitz_of_periodicRay hy
  have h5 := line_of_lipschitz hlip hd h1 (b := x + x + a) (by rw [h2]; module)
  have h6 := line_of_lipschitz hlip hd h3 (b := L / 2) (by rw [h4]; module)
  have h7 := continue_line hy (σ := -1) (Or.inr rfl) (t₀ := x + x) (p := A + x • d) (d := -d)
    ha hx (fun s hs => by
      rw [h5 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩]
      module) (fun s hs m => by
      have h8 : A + x • d + s • -d = A + (x - s) • d := by module
      rw [h8]
      exact F.inside (by linarith [hs.2]) (by linarith [hs.1]) m) x ⟨hx.le, le_rfl⟩
  have h8 := continue_line hy (σ := 1) (Or.inl rfl) (t₀ := L / 2) (p := A + (L / 2 - x) • d)
    (d := d) ha hx (fun s hs => by
      rw [h6 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      module) (fun s hs m => by
      have h9 : A + (L / 2 - x) • d + s • d = A + (L / 2 - x + s) • d := by module
      rw [h9]
      exact F.inside (by linarith [hs.1]) (by linarith [hs.2]) m) x ⟨hx.le, le_rfl⟩
  apply F.runs hy
  · rw [show x = x + x + -1 * x by ring, h7]
    module
  · rw [show x + L / 2 = L / 2 + 1 * x by ring, h8, F.direction]
    module

/-- The directed orbit along the perpendicular, with the base point at the distance `x` from the
active foot. -/
theorem exists_directedOrbit {y : Path} (hy : y ∈ rays v L) {x : ℝ} (hx : 0 < x)
    (hx2 : 2 * x < L / 2) (h : Runs y A d L x) :
    ∃ O : DirectedOrbit v L, O.path = y ∧ O.dir = -d := by
  have hd := F.norm_dir
  have hL := F.perpendicular.pos
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hd
  have h0 : y 0 = A + x • d := by
    rw [h 0 ⟨by linarith, by linarith⟩, zero_sub, abs_neg, abs_of_pos hx]
  refine ⟨⟨y, -d, x, hy, by rwa [norm_neg], hx, fun u hu => ?_, fun u hu heq => ?_⟩, rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := abs_lt.mp hu
    rw [h u ⟨by linarith, by linarith⟩, h0, abs_of_nonpos (by linarith)]
    module
  · have h1 : y (x + u) = A := by
      have h2 := congrArg (fun z : Path => z x) heq
      have h3 : y (x + u) = y x := h2
      rw [h3, h x ⟨by linarith, by linarith⟩, sub_self, abs_zero, zero_smul, add_zero]
    rcases le_total u (L / 2) with h2 | h2
    · rw [h _ ⟨by linarith [hu.1], by linarith⟩, add_sub_cancel_left, abs_of_pos hu.1,
        add_eq_left] at h1
      exact (smul_ne_zero hu.1.ne' hd0) h1
    · have h3 := PeriodicRay.periodic hy (x + u - L)
      rw [sub_add_cancel] at h3
      rw [h3, h _ ⟨by linarith, by linarith [hu.2]⟩, add_eq_left] at h1
      refine smul_ne_zero (abs_ne_zero.mpr ?_) hd0 h1
      linarith [hu.2]

end RetracedFeet

end HearingTetrahedra.Wave.RowEvaluation
