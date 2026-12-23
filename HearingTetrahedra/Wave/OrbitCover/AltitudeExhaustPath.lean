import HearingTetrahedra.FirstActive.ProductEndpoint.Contacts
import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustLaws
import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustReturn
import HearingTetrahedra.Wave.OrbitCover.Perpendicular

/-!
# The family of retraced paths at a product vertex

In a normalized product chart the altitude and, for each width tie, the interval of paths up to
the tied common perpendicular form one family with a signed parameter. A path of the family
starts on the base, reaches the cap at time one and returns the same way. A positive parameter
uses the tie at the second planar normal and a negative parameter the tie at the first one.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive
open ProductEndpoint
open HearingTetrahedra.Wave.PeriodicTrace
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

/-- The distance of a time to the even integers. -/
def foldTime (t : ℝ) : ℝ := Real.arccos (Real.cos (Real.pi * t)) / Real.pi

/-- The folded time is continuous. -/
theorem continuous_foldTime : Continuous foldTime := by
  unfold foldTime
  fun_prop

/-- The folded time lies in the unit interval. -/
theorem foldTime_mem (t : ℝ) : foldTime t ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩

/-- The folded time has period two. -/
theorem foldTime_periodic : Function.Periodic foldTime 2 := by
  intro t
  rw [foldTime, foldTime, mul_add, mul_comm Real.pi 2, Real.cos_add_two_pi]

/-- The folded time is even. -/
theorem foldTime_neg (t : ℝ) : foldTime (-t) = foldTime t := by
  rw [foldTime, foldTime, mul_neg, Real.cos_neg]

/-- The folded time on the unit interval. -/
theorem foldTime_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : foldTime t = t := by
  have h := Real.pi_pos
  rw [foldTime, Real.arccos_cos (mul_nonneg h.le ht.1) (by nlinarith [ht.2]),
    mul_div_cancel_left₀ _ h.ne']

/-- Every time is an even integer plus or minus its folded time. -/
theorem exists_foldTime (t : ℝ) : ∃ m : ℤ, t = m * 2 + foldTime t ∨ t = m * 2 - foldTime t := by
  set u := toIcoMod two_pos 0 t with hu
  have h1 : u ∈ Ico (0 : ℝ) 2 := by
    have h := toIcoMod_mem_Ico two_pos 0 t
    rwa [zero_add] at h
  have h2 : t = (toIcoDiv two_pos 0 t) * 2 + u := by
    have h := toIcoMod_add_toIcoDiv_zsmul (two_pos (α := ℝ)) 0 t
    rw [zsmul_eq_mul] at h
    linarith
  have h3 : foldTime t = foldTime u := by
    rw [h2, add_comm]
    have h := foldTime_periodic.int_mul (toIcoDiv two_pos 0 t) u
    exact h
  rcases le_total u 1 with h | h
  · refine ⟨toIcoDiv two_pos 0 t, Or.inl ?_⟩
    rw [h3, foldTime_eq ⟨h1.1, h⟩]
    exact h2
  · refine ⟨toIcoDiv two_pos 0 t + 1, Or.inr ?_⟩
    have h4 : foldTime u = 2 - u := by
      rw [← foldTime_eq (t := 2 - u) ⟨by linarith [h1.2], by linarith⟩, ← foldTime_neg (2 - u),
        neg_sub, ← foldTime_periodic (u - 2), sub_add_cancel]
    rw [h3, h4]
    push_cast
    linarith

/-- A function of period two that is symmetric about time one depends on the folded time only. -/
theorem eq_foldTime {E : Type*} {f : ℝ → E} (hf : Function.Periodic f 2)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, f (2 - t) = f t) (t : ℝ) : f t = f (foldTime t) := by
  obtain ⟨m, h | h⟩ := exists_foldTime t
  · conv_lhs => rw [h, add_comm]
    exact hf.int_mul m _
  · rw [← hs _ (foldTime_mem t)]
    conv_lhs => rw [h]
    have h1 := hf.int_mul (m - 1) (2 - foldTime t)
    rw [← h1]
    congr 1
    push_cast
    ring

variable {v : Face → Point} (G : ProductGeometry v)

namespace ProductChart

/-- The square of the first planar normal. -/
def sqJ : ℝ := ‖altitudeNormals v G.j‖ ^ 2

/-- The square of the second planar normal. -/
def sqK : ℝ := ‖altitudeNormals v G.k‖ ^ 2

/-- Minus the scalar product of the planar normals. -/
def pairing : ℝ := -⟪altitudeNormals v G.j, altitudeNormals v G.k⟫

/-- The Gram determinant of the planar normals. -/
def gram : ℝ := sqJ G * sqK G - pairing G ^ 2

/-- The planar vector dual to the first planar normal. -/
def dualJ : Point :=
  (gram G)⁻¹ • (sqK G • altitudeNormals v G.j + pairing G • altitudeNormals v G.k)

/-- The planar vector dual to the second planar normal. -/
def dualK : Point :=
  (gram G)⁻¹ • (pairing G • altitudeNormals v G.j + sqJ G • altitudeNormals v G.k)

/-- The displacement of the base point along the family. -/
def drift : Point := pairing G • dualJ G - pairing G • dualK G

/-- The two flights of a path from the base to the cap, relative to the vertex. -/
def flight (n w F : Point) (s t : ℝ) : Point :=
  n + s • w - min t (1 - s) • n - max 0 (t - (1 - s)) • F

/-- The position on the member with parameter `s` at folded time `t`, relative to the vertex. -/
def member (s t : ℝ) : Point :=
  if 0 ≤ s then flight (altitudeBaseNormal v) (drift G)
    (altitudeBaseNormal v - altitudeNormals v G.k) s t
  else flight (altitudeBaseNormal v) (-drift G)
    (altitudeBaseNormal v - altitudeNormals v G.j) (-s) t

/-- The path with parameter `s`. -/
def path (s : ℝ) : Path where
  toFun t := v 0 + member G s (foldTime t)
  continuous_toFun := by
    have h := continuous_foldTime
    unfold member flight
    split_ifs <;> fun_prop

/-- The value of a path of the family. -/
theorem path_apply (s t : ℝ) : path G s t = v 0 + member G s (foldTime t) := rfl

/-- The numbers of a product chart form a cone form. -/
theorem coneForm : ConeForm (sqJ G) (sqK G) (pairing G) (G.scale ^ 2) where
  X_pos := neg_pos.mpr G.planar_inner_neg
  A_pos := pow_pos G.scale_pos 2
  guard_x := product_two_mul_X_le_norm_sq_j G
  guard_y := by
    have h := product_two_mul_X_le_norm_sq_k G
    rwa [real_inner_comm] at h
  unit := by
    have h := product_scale_sq_add_planar_sq G
    rw [sqJ, sqK, pairing]
    linarith

/-- The Gram determinant is positive. -/
theorem gram_pos : 0 < gram G := by
  have h := coneForm G
  have h1 := h.X_pos
  have h2 := h.guard_x
  have h3 := h.guard_y
  rw [gram]
  nlinarith

/-- Scalar products of the planar normals. -/
theorem inner_jj : ⟪altitudeNormals v G.j, altitudeNormals v G.j⟫ = sqJ G :=
  real_inner_self_eq_norm_sq _

/-- Scalar products of the planar normals. -/
theorem inner_kk : ⟪altitudeNormals v G.k, altitudeNormals v G.k⟫ = sqK G :=
  real_inner_self_eq_norm_sq _

/-- Scalar products of the planar normals. -/
theorem inner_jk : ⟪altitudeNormals v G.j, altitudeNormals v G.k⟫ = -pairing G :=
  (neg_neg _).symm

/-- Scalar products of the planar normals. -/
theorem inner_kj : ⟪altitudeNormals v G.k, altitudeNormals v G.j⟫ = -pairing G := by
  rw [real_inner_comm, inner_jk]

/-- The base normal and the first planar normal. -/
theorem inner_nj : ⟪altitudeBaseNormal v, altitudeNormals v G.j⟫ = sqJ G - pairing G := by
  rw [G.base_decomposition, inner_add_left, inner_add_left, real_inner_smul_left, G.orthogonal_j,
    inner_jj, inner_kj]
  ring

/-- The base normal and the second planar normal. -/
theorem inner_nk : ⟪altitudeBaseNormal v, altitudeNormals v G.k⟫ = sqK G - pairing G := by
  rw [G.base_decomposition, inner_add_left, inner_add_left, real_inner_smul_left, G.orthogonal_k,
    inner_kk, inner_jk]
  ring

/-- The base normal and the axis. -/
theorem inner_na : ⟪altitudeBaseNormal v, G.axis⟫ = G.scale := by
  rw [G.base_decomposition, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, G.norm_axis, real_inner_comm, G.orthogonal_j, real_inner_comm,
    G.orthogonal_k]
  ring

/-- The vector dual to the first planar normal, paired with a vector. -/
theorem inner_dualJ (r : Point) : ⟪r, dualJ G⟫ =
    (sqK G * ⟪r, altitudeNormals v G.j⟫ + pairing G * ⟪r, altitudeNormals v G.k⟫) / gram G := by
  rw [dualJ, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-- The vector dual to the second planar normal, paired with a vector. -/
theorem inner_dualK (r : Point) : ⟪r, dualK G⟫ =
    (pairing G * ⟪r, altitudeNormals v G.j⟫ + sqJ G * ⟪r, altitudeNormals v G.k⟫) / gram G := by
  rw [dualK, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-- The first planar height in terms of the coordinates. -/
theorem height_j (r : Point) :
    sqJ G * ⟪r, dualJ G⟫ - pairing G * ⟪r, dualK G⟫ = ⟪r, altitudeNormals v G.j⟫ := by
  have h := (gram_pos G).ne'
  rw [inner_dualJ, inner_dualK]
  field_simp
  rw [gram]
  ring

/-- The second planar height in terms of the coordinates. -/
theorem height_k (r : Point) :
    sqK G * ⟪r, dualK G⟫ - pairing G * ⟪r, dualJ G⟫ = ⟪r, altitudeNormals v G.k⟫ := by
  have h := (gram_pos G).ne'
  rw [inner_dualJ, inner_dualK]
  field_simp
  rw [gram]
  ring

/-- Two vectors with the same planar heights and the same axial coordinate are equal. -/
theorem ext_heights {r s : Point} (hj : ⟪r, altitudeNormals v G.j⟫ = ⟪s, altitudeNormals v G.j⟫)
    (hk : ⟪r, altitudeNormals v G.k⟫ = ⟪s, altitudeNormals v G.k⟫)
    (ha : ⟪r, G.axis⟫ = ⟪s, G.axis⟫) : r = s := by
  have hc (r : Point) (l : Fin 3) : bary v l.succ (v 0 + r) = ⟪r, altitudeNormals v l⟫ := by
    rw [bary, if_neg (Fin.succ_ne_zero l), zero_add, add_sub_cancel_left, real_inner_comm]
    rfl
  have h0 (r : Point) : bary v 0 (v 0 + r) = 1 - ⟪r, altitudeBaseNormal v⟫ := by
    rw [bary, if_pos rfl, add_sub_cancel_left, altitudeBaseNormal, inner_neg_right,
      real_inner_comm, sub_neg_eq_add]
  refine add_left_cancel (a := v 0) (eq_of_bary G.independent fun m => ?_)
  refine Fin.cases ?_ (fun l => ?_) m
  · rw [h0, h0, G.base_decomposition]
    simp only [inner_add_right, real_inner_smul_right, hj, hk, ha]
  · have h3 : l = G.i ∨ l = G.j ∨ l = G.k := by
      have h4 := G.hij
      have h5 := G.hik
      have h6 := G.hjk
      omega
    rw [hc, hc]
    rcases h3 with rfl | rfl | rfl
    · rw [G.axial_normal, real_inner_smul_right, real_inner_smul_right, ha]
    · exact hj
    · exact hk

/-- A vector in terms of its coordinates. -/
theorem decompose (r : Point) :
    r = ⟪r, dualJ G⟫ • altitudeNormals v G.j + ⟪r, dualK G⟫ • altitudeNormals v G.k +
      ⟪r, G.axis⟫ • G.axis := by
  have ha : ⟪G.axis, G.axis⟫ = 1 := by rw [real_inner_self_eq_norm_sq, G.norm_axis, one_pow]
  apply ext_heights G
  · simp only [inner_add_left, real_inner_smul_left, inner_jj, inner_kj, G.orthogonal_j]
    rw [← height_j]
    ring
  · simp only [inner_add_left, real_inner_smul_left, inner_jk, inner_kk, G.orthogonal_k]
    rw [← height_k]
    ring
  · have hj : ⟪altitudeNormals v G.j, G.axis⟫ = 0 := by rw [real_inner_comm, G.orthogonal_j]
    have hk : ⟪altitudeNormals v G.k, G.axis⟫ = 0 := by rw [real_inner_comm, G.orthogonal_k]
    simp only [inner_add_left, real_inner_smul_left, ha, hj, hk]
    ring

/-- The square of the distance to the vertex in terms of the coordinates. -/
theorem norm_sq_eq (r : Point) : ‖r‖ ^ 2 =
    sqJ G * ⟪r, dualJ G⟫ ^ 2 + sqK G * ⟪r, dualK G⟫ ^ 2 -
      2 * pairing G * ⟪r, dualJ G⟫ * ⟪r, dualK G⟫ +
        G.scale ^ 2 * (⟪r, G.axis⟫ / G.scale) ^ 2 := by
  have h : ‖r‖ ^ 2 = ⟪r, ⟪r, dualJ G⟫ • altitudeNormals v G.j +
      ⟪r, dualK G⟫ • altitudeNormals v G.k + ⟪r, G.axis⟫ • G.axis⟫ := by
    rw [← decompose, real_inner_self_eq_norm_sq]
  have hs := G.scale_pos.ne'
  rw [h, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, ← height_j, ← height_k]
  field_simp
  ring

/-- The drift lowers the second planar height and raises the first by the same amount. -/
theorem inner_drift_j : ⟪drift G, altitudeNormals v G.j⟫ = pairing G := by
  have h := (gram_pos G).ne'
  rw [real_inner_comm, drift, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inner_dualJ, inner_dualK, inner_jj, inner_jk]
  field_simp
  rw [gram]
  ring

/-- The drift lowers the second planar height and raises the first by the same amount. -/
theorem inner_drift_k : ⟪drift G, altitudeNormals v G.k⟫ = -pairing G := by
  have h := (gram_pos G).ne'
  rw [real_inner_comm, drift, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inner_dualJ, inner_dualK, inner_kj, inner_kk]
  field_simp
  rw [gram]
  ring

/-- The drift is orthogonal to the axis. -/
theorem inner_drift_a : ⟪drift G, G.axis⟫ = 0 := by
  rw [real_inner_comm, drift, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inner_dualJ, inner_dualK, G.orthogonal_j, G.orthogonal_k]
  ring

/-- Exchanging the planar normals changes the sign of the drift. -/
theorem drift_swap : drift G.swapPlanar = -drift G := by
  apply ext_heights G
  · rw [inner_neg_left, inner_drift_j]
    have h := inner_drift_k G.swapPlanar
    refine h.trans ?_
    rw [pairing, pairing, real_inner_comm]
    rfl
  · rw [inner_neg_left, inner_drift_k, neg_neg]
    have h := inner_drift_j G.swapPlanar
    refine h.trans ?_
    rw [pairing, pairing, real_inner_comm]
    rfl
  · rw [inner_neg_left, inner_drift_a, neg_zero]
    exact inner_drift_a G.swapPlanar

/-- The member with parameter zero is the altitude. -/
theorem member_zero {t : ℝ} (ht : t ≤ 1) : member G 0 t = (1 - t) • altitudeBaseNormal v := by
  rw [member, if_pos le_rfl, flight, sub_zero, min_eq_left ht, max_eq_left (by linarith)]
  module

/-- Exchanging the planar normals changes the sign of the parameter. -/
theorem path_swap (s : ℝ) : path G.swapPlanar s = path G (-s) := by
  apply ContinuousMap.ext
  intro t
  rw [path_apply, path_apply]
  congr 1
  rcases lt_trichotomy s 0 with h | h | h
  · rw [member, if_neg (not_le.mpr h), member, if_pos (by linarith), drift_swap, neg_neg]
    rfl
  · rw [h, neg_zero, member_zero _ (foldTime_mem t).2, member_zero _ (foldTime_mem t).2]
  · rw [member, if_pos h.le, member, if_neg (by linarith), drift_swap, neg_neg]
    rfl

/-- The paths of the family have period two. -/
theorem path_periodic (s : ℝ) : Function.Periodic (path G s) 2 := fun t => by
  rw [path_apply, path_apply, foldTime_periodic]

/-- The paths of the family are traversed back and forth. -/
theorem path_neg (s t : ℝ) : path G s (-t) = path G s t := by
  rw [path_apply, path_apply, foldTime_neg]

/-- The family is jointly continuous. -/
theorem continuous_path : Continuous (path G) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun a : ℝ × ℝ => v 0 + member G a.1 (foldTime a.2)
  have h := continuous_foldTime
  refine continuous_const.add ?_
  unfold member
  refine Continuous.if_le ?_ ?_ continuous_const continuous_fst ?_
  · unfold flight
    fun_prop
  · unfold flight
    fun_prop
  · rintro ⟨s, t⟩ h0
    have h1 := (foldTime_mem t).2
    simp only at h0
    simp only [flight, ← h0, neg_zero, sub_zero, zero_smul, add_zero, min_eq_left h1,
      max_eq_left (show foldTime t - 1 ≤ 0 by linarith)]

end ProductChart

end HearingTetrahedra.Wave.OrbitCover
