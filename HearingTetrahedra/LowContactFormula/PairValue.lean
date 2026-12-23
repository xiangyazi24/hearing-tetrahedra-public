import HearingTetrahedra.GermFormula.BlockPlanarCrossing
import HearingTetrahedra.LowContactFormula.BlockLaw
import HearingTetrahedra.LowContact.Reduction

/-!
# The record moment of two labels

The two limits of the planar crossing give the record moment of a block with two labels
in the plane.  Two labels in space with a transverse displacement of the drift are moved
to a plane.  The moment is twice the area of the labels times the difference between the
constant of the bisector and the wedge kernel.
-/

noncomputable section

open MeasureTheory InnerProductGeometry Real Set
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open HearingTetrahedra.HeatPairs (wedgeDenominator wedgeKernel)
open GermFormula.BlockAmplitude LowContact

/-- A point of the plane with given coordinates. -/
private def pt (x y : ℝ) : BlockPlane := !₂[x, y]

private theorem inner_pt (x y x' y' : ℝ) : ⟪pt x y, pt x' y'⟫ = x * x' + y * y' := by
  simp [pt, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem norm_sq_pt (x y : ℝ) : ‖pt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_pt]
  ring

private theorem pt_add (x y x' y' : ℝ) : pt x y + pt x' y' = pt (x + x') (y + y') := by
  ext i
  fin_cases i <;> simp [pt]

private theorem smul_pt (r x y : ℝ) : r • pt x y = pt (r * x) (r * y) := by
  ext i
  fin_cases i <;> simp [pt]

/-- The angle from the axis of a point in the upper half plane, through its polar coordinates. -/
private theorem angle_eq_of_polar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {t : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ∈ Icc 0 π)
    (h : ⟪x, y⟫ = ‖x‖ * ‖y‖ * cos t) : angle x y = t := by
  refine injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ht ?_
  have h1 := norm_pos_iff.mpr hx
  have h2 := norm_pos_iff.mpr hy
  rw [cos_angle, h]
  field_simp

/-- The normalized density of a pair at the slope `y`. -/
def pairDensity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) (y : ℝ) : ℝ :=
  bisectorConstant a b - wedgeKernel (reciprocalOpening a b) y

/-- **The planar block in polar coordinates.**  The labels have the angles `α` and `β` with the
axis `A`, on its two sides. -/
private theorem planar_value (hr : PlanarRecordLimit) (hk : PlanarKernelLimit)
    {r s α β y : ℝ} (hr0 : 0 < r) (hs0 : 0 < s) (hα : 0 < α) (hβ : 0 < β)
    (hsin : r * sin α = s * sin β) (hy : |arctan y| < π / 2 - (α + β)) :
    (blockMoment (Finset.univ : Finset (Fin 2)) 0
      (fun i => if i = 0 then pt (r * cos α) (-(r * sin α)) else pt (s * cos β) (s * sin β)) 1
        (pt (r * cos α + s * cos β) (-((r * cos α + s * cos β) * y)))
        (-pt (r * cos α + s * cos β) ((r * cos α + s * cos β) * y))).toReal =
      2 * (r * s * sin (α + β)) * wedgeDensity (π / (π - (α + β)))
        (π / 2 - α + arctan y) (π / 2 - α - arctan y) := by
  obtain ⟨hy1, hy2⟩ := abs_lt.mp hy
  have hπ := pi_pos
  have h0 := abs_nonneg (arctan y)
  have hαβ : α + β < π / 2 := by linarith
  have hsα : 0 < sin α := sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hsβ : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have hcα : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcβ : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsαβ : 0 < sin (α + β) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcαβ : 0 < cos (α + β) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set L := r * cos α + s * cos β with hL
  have hL0 : 0 < L := by positivity
  set a := pt (r * cos α) (-(r * sin α))
  set b := pt (s * cos β) (s * sin β)
  set q := pt L (-(L * y))
  set h := pt L (L * y)
  set wall := pt (sin α) (cos α)
  have hα1 := sin_sq_add_cos_sq α
  have hβ1 := sin_sq_add_cos_sq β
  have hna2 : ‖a‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_pt]
    linear_combination r ^ 2 * hα1
  have hnb2 : ‖b‖ ^ 2 = s ^ 2 := by
    rw [norm_sq_pt]
    linear_combination s ^ 2 * hβ1
  have hna : ‖a‖ = r := (sq_eq_sq₀ (norm_nonneg _) hr0.le).mp hna2
  have hnb : ‖b‖ = s := (sq_eq_sq₀ (norm_nonneg _) hs0.le).mp hnb2
  have hab : ⟪a, b⟫ = r * s * cos (α + β) := by
    rw [inner_pt, cos_add]
    ring
  have hnw : ‖wall‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_sq_pt]
    linarith
  -- the length of the drifts
  have hcy := cos_arctan_pos y
  have hy' : y * cos (arctan y) = sin (arctan y) := by
    rw [← tan_mul_cos hcy.ne', tan_arctan]
  have hcy2 : cos (arctan y) ^ 2 * (1 + y ^ 2) = 1 := by
    linear_combination cos_sq_add_sin_sq (arctan y) + (y * cos (arctan y) + sin (arctan y)) * hy'
  set ℓ := L / cos (arctan y)
  have hℓ : 0 < ℓ := by positivity
  have hℓc : ℓ * cos (arctan y) = L := div_mul_cancel₀ _ hcy.ne'
  have hℓs : ℓ * sin (arctan y) = L * y := by
    linear_combination y * hℓc - ℓ * hy'
  have hq2 : L ^ 2 + (L * y) ^ 2 = ℓ ^ 2 := by
    linear_combination -(ℓ * cos (arctan y) + L) * hℓc - (ℓ * sin (arctan y) + L * y) * hℓs +
      ℓ ^ 2 * cos_sq_add_sin_sq (arctan y)
  have hnq : ‖q‖ = ℓ := by
    refine (sq_eq_sq₀ (norm_nonneg _) hℓ.le).mp ?_
    rw [norm_sq_pt, neg_sq, hq2]
  have hnh : ‖h‖ = ℓ := by
    refine (sq_eq_sq₀ (norm_nonneg _) hℓ.le).mp ?_
    rw [norm_sq_pt, hq2]
  -- the strict drifts
  have key {t : ℝ} (ht1 : -(π / 2 - (α + β)) < t) (ht2 : t < π / 2 - (α + β)) :
      0 < sin (π / 2 - (α + β) + t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hexp (t : ℝ) : sin (π / 2 - (α + β) + t) =
      cos (α + β) * cos t + sin (α + β) * sin t := by
    rw [show π / 2 - (α + β) + t = π / 2 - (α + β - t) by ring, sin_pi_div_two_sub, cos_sub]
  have h1 := key hy1 hy2
  have h2 := key (t := -arctan y) (by linarith) (by linarith)
  rw [hexp] at h1 h2
  rw [cos_neg, sin_neg] at h2
  have hadd := sin_add α β
  have hcadd := cos_add α β
  have e1 : r * sin (α + β) = L * sin β := by
    rw [hadd, hL]
    linear_combination cos β * hsin
  have e2 : s * sin (α + β) = L * sin α := by
    rw [hadd, hL]
    linear_combination -cos α * hsin
  have hqa : ⟪q, a⟫ - r ^ 2 = r * s * (cos (α + β) + sin (α + β) * y) := by
    rw [inner_pt]
    have e3 : r * s * sin (α + β) = L * (r * sin α) := by linear_combination r * e2
    linear_combination -y * e3 - r * s * hcadd + r * cos α * hL + r ^ 2 * hα1 - r * sin α * hsin
  have hha : ⟪h, a⟫ - r ^ 2 = r * s * (cos (α + β) - sin (α + β) * y) := by
    rw [inner_pt]
    have e3 : r * s * sin (α + β) = L * (r * sin α) := by linear_combination r * e2
    linear_combination y * e3 - r * s * hcadd + r * cos α * hL + r ^ 2 * hα1 - r * sin α * hsin
  have hqb : ⟪q, b⟫ - s ^ 2 = r * s * (cos (α + β) - sin (α + β) * y) := by
    rw [inner_pt]
    have e3 : r * s * sin (α + β) = L * (s * sin β) := by linear_combination s * e1
    linear_combination y * e3 - r * s * hcadd + s * cos β * hL + s ^ 2 * hβ1 + s * sin β * hsin
  have hhb : ⟪h, b⟫ - s ^ 2 = r * s * (cos (α + β) + sin (α + β) * y) := by
    rw [inner_pt]
    have e3 : r * s * sin (α + β) = L * (s * sin β) := by linear_combination s * e1
    linear_combination -y * e3 - r * s * hcadd + s * cos β * hL + s ^ 2 * hβ1 + s * sin β * hsin
  have hp1 : 0 < cos (α + β) + sin (α + β) * y := by
    have : (cos (α + β) + sin (α + β) * y) * cos (arctan y) =
        cos (α + β) * cos (arctan y) + sin (α + β) * sin (arctan y) := by rw [← hy']; ring
    exact pos_of_mul_pos_left (by rw [this]; exact h1) hcy.le
  have hp2 : 0 < cos (α + β) - sin (α + β) * y := by
    have : (cos (α + β) - sin (α + β) * y) * cos (arctan y) =
        cos (α + β) * cos (arctan y) + sin (α + β) * -sin (arctan y) := by rw [← hy']; ring
    exact pos_of_mul_pos_left (by rw [this]; exact h2) hcy.le
  have hrs : 0 < r * s := mul_pos hr0 hs0
  have hareasq : ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 = (r * s * sin (α + β)) ^ 2 := by
    rw [hna2, hnb2, hab]
    linear_combination (r * s) ^ 2 * -(sin_sq_add_cos_sq (α + β))
  let D : PlanarBlock :=
    { a := a, b := b, q := q, h := h, wall := wall, lam := 1
      lam_pos := one_pos
      area_pos := by rw [hareasq]; positivity
      balance := by
        simp only [q, h, a, b]
        rw [pt_add, pt_add, smul_pt]
        congr 1
        · rw [hL]; ring
        · linear_combination (2 : ℝ) * hsin
      equal_speed := by rw [hnq, hnh]
      speed_pos := by rw [hnq]; exact hℓ
      qa := by rw [one_mul, hna2]; linarith [mul_pos hrs hp1]
      qb := by rw [one_mul, hnb2]; linarith [mul_pos hrs hp2]
      ha := by rw [one_mul, hna2]; linarith [mul_pos hrs hp2]
      hb := by rw [one_mul, hnb2]; linarith [mul_pos hrs hp1]
      wall_unit := hnw
      wall_first := by rw [inner_pt]; ring
      wall_inward := by
        rw [inner_pt]
        have : s * cos β * sin α + s * sin β * cos α = s * sin (α + β) := by rw [hadd]; ring
        rw [this]
        positivity }
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by rw [hna]; exact hr0)
  have hb0 : b ≠ 0 := norm_pos_iff.mp (by rw [hnb]; exact hs0)
  have hq0 : q ≠ 0 := norm_pos_iff.mp (by rw [hnq]; exact hℓ)
  have hh0 : h ≠ 0 := norm_pos_iff.mp (by rw [hnh]; exact hℓ)
  have hw0 : wall ≠ 0 := norm_pos_iff.mp (by rw [hnw]; exact one_pos)
  have hang : angle a b = α + β :=
    angle_eq_of_polar ha0 hb0 ⟨by linarith, by linarith⟩ (by rw [hab, hna, hnb])
  have hphi : D.phi = π / 2 - α + arctan y := by
    refine angle_eq_of_polar hw0 hq0 ⟨by linarith, by linarith⟩ ?_
    rw [hnw, hnq, one_mul, inner_pt, show π / 2 - α + arctan y = π / 2 - (α - arctan y) by ring,
      cos_pi_div_two_sub, sin_sub]
    linear_combination -sin α * hℓc + cos α * hℓs
  have hpsi : D.psi = π / 2 - α - arctan y := by
    refine angle_eq_of_polar hw0 hh0 ⟨by linarith, by linarith⟩ ?_
    rw [hnw, hnh, one_mul, inner_pt, show π / 2 - α - arctan y = π / 2 - (α + arctan y) by ring,
      cos_pi_div_two_sub, sin_add]
    linear_combination -sin α * hℓc - cos α * hℓs
  have htheta : D.theta = π - (α + β) := by
    change π - angle a b = _
    rw [hang]
  set η := min (min α β) (π / 2 - (α + β) - |arctan y|) / 4 with hη
  have hη0 : 0 < η := by
    have := lt_min (lt_min hα hβ) (sub_pos.mpr hy)
    positivity
  have hη1 : 4 * η ≤ α := by
    rw [hη, mul_div_cancel₀ _ (by norm_num)]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : 4 * η ≤ β := by
    rw [hη, mul_div_cancel₀ _ (by norm_num)]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : 4 * η ≤ π / 2 - (α + β) - |arctan y| := by
    rw [hη, mul_div_cancel₀ _ (by norm_num)]
    exact min_le_right _ _
  have hy3 := le_abs_self (arctan y)
  have hy4 := neg_abs_le (arctan y)
  let U : OpticalWindows D :=
    { deltaPhi := η, deltaPsi := η, phi_pos := hη0, psi_pos := hη0
      strict := by
        intro p hp q' hq'
        rw [hphi] at hp
        rw [hpsi] at hq'
        obtain ⟨p1, p2⟩ := hp
        obtain ⟨q1, q2⟩ := hq'
        rw [htheta]
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          abs_lt.mpr ⟨by linarith, by linarith⟩⟩ }
  have hval := planar_block_of_limits hr hk D U
  have harea : D.area = r * s * sin (α + β) := by
    change √(‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) = _
    rw [hareasq, sqrt_sq (by positivity)]
  rw [harea, hphi, hpsi, PlanarBlock.nu, htheta] at hval
  refine Eq.trans ?_ (hval.trans (by change 2 * (1 : ℝ) ^ 2 * _ * _ = _; ring))
  rfl

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The record moment of a pair** at a drift displaced by `ξ` orthogonally to the resultant. -/
theorem pair_blockMoment_eq (hr : PlanarRecordLimit) (hk : PlanarKernelLimit) {b : Fin 2 → V}
    (hb : 0 < ‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - ⟪b 0, b 1⟫ ^ 2) {ξ : V} (hξ : ⟪ξ, b 0 + b 1⟫ = 0)
    (hs : 2 * |⟪ξ, b 0⟫| < ⟪b 0, b 1⟫) :
    (blockMoment Finset.univ 0 b 1 (b 0 + b 1 + (2 : ℝ) • ξ) (-(b 0 + b 1) + (2 : ℝ) • ξ)).toReal =
      2 * √(‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - ⟪b 0, b 1⟫ ^ 2) * pairDensity (b 0) (b 1)
        (2 * ⟪ξ, b 0⟫ / √(‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - ⟪b 0, b 1⟫ ^ 2)) := by
  have hπ := pi_pos
  set m := ‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - ⟪b 0, b 1⟫ ^ 2 with hm
  have hm0 := sqrt_pos.mpr hb
  have hmsq := sq_sqrt hb.le
  have h01 : 0 < ⟪b 0, b 1⟫ := (by positivity : (0 : ℝ) ≤ 2 * |⟪ξ, b 0⟫|).trans_lt hs
  have hb0 : b 0 ≠ 0 := fun h => by simp [h] at h01
  have hb1 : b 1 ≠ 0 := fun h => by simp [h] at h01
  have hr0 := norm_pos_iff.mpr hb0
  have hs0 := norm_pos_iff.mpr hb1
  have h01' : ⟪b 0, b 0 + b 1⟫ = ‖b 0‖ ^ 2 + ⟪b 0, b 1⟫ := by
    rw [inner_add_right, real_inner_self_eq_norm_sq]
  have h11' : ⟪b 1, b 0 + b 1⟫ = ‖b 1‖ ^ 2 + ⟪b 0, b 1⟫ := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm (b 0) (b 1)]
    ring
  have hA0 : b 0 + b 1 ≠ 0 := fun h => by
    rw [h, inner_zero_right] at h01'
    nlinarith [sq_nonneg ‖b 0‖]
  have hA := norm_pos_iff.mpr hA0
  set α := angle (b 0) (b 0 + b 1) with hαdef
  set β := angle (b 1) (b 0 + b 1) with hβdef
  have hαβ : angle (b 0) (b 1) = α + β := angle_eq_angle_add_add_angle_add (b 0) hb1
  have hcα : cos α * (‖b 0‖ * ‖b 0 + b 1‖) = ‖b 0‖ ^ 2 + ⟪b 0, b 1⟫ := by
    rw [hαdef, cos_angle_mul_norm_mul_norm, h01']
  have hcβ : cos β * (‖b 1‖ * ‖b 0 + b 1‖) = ‖b 1‖ ^ 2 + ⟪b 0, b 1⟫ := by
    rw [hβdef, cos_angle_mul_norm_mul_norm, h11']
  have hnA : ‖b 0 + b 1‖ ^ 2 = ‖b 0‖ ^ 2 + 2 * ⟪b 0, b 1⟫ + ‖b 1‖ ^ 2 := norm_add_sq_real _ _
  have hsα : sin α * (‖b 0‖ * ‖b 0 + b 1‖) = √m := by
    rw [hαdef, sin_angle_mul_norm_mul_norm]
    congr 1
    rw [h01', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnA, hm]
    ring
  have hsβ : sin β * (‖b 1‖ * ‖b 0 + b 1‖) = √m := by
    rw [hβdef, sin_angle_mul_norm_mul_norm]
    congr 1
    rw [h11', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnA, hm]
    ring
  have hsω : sin (α + β) * (‖b 0‖ * ‖b 1‖) = √m := by
    rw [← hαβ, sin_angle_mul_norm_mul_norm]
    congr 1
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hm]
    ring
  have hcω : cos (α + β) * (‖b 0‖ * ‖b 1‖) = ⟪b 0, b 1⟫ := by
    rw [← hαβ, cos_angle_mul_norm_mul_norm]
  have hα : 0 < α := lt_of_le_of_ne (angle_nonneg _ _) fun h => by
    rw [← h, sin_zero, zero_mul] at hsα
    exact hm0.ne hsα
  have hβ : 0 < β := lt_of_le_of_ne (angle_nonneg _ _) fun h => by
    rw [← h, sin_zero, zero_mul] at hsβ
    exact hm0.ne hsβ
  have hω : α + β < π / 2 := by
    rw [← hαβ]
    exact LowContact.angle_lt_of_inner_pos h01
  have hω0 : 0 < α + β := by linarith
  have hsωp : 0 < sin (α + β) := sin_pos_of_pos_of_lt_pi hω0 (by linarith)
  set y := 2 * ⟪ξ, b 0⟫ / √m with hy
  have hy1 : |arctan y| < π / 2 - (α + β) := by
    have h1 : |y| < tan (π / 2 - (α + β)) := by
      rw [tan_pi_div_two_sub, tan_eq_sin_div_cos, inv_div, lt_div_iff₀ hsωp, hy, abs_div,
        abs_of_pos hm0, abs_mul, abs_two]
      have h2 : 0 < ‖b 0‖ * ‖b 1‖ := mul_pos hr0 hs0
      refine lt_of_mul_lt_mul_right ?_ h2.le
      rw [hcω, mul_assoc, hsω, div_mul_cancel₀ _ hm0.ne']
      exact hs
    obtain ⟨h3, h4⟩ := abs_lt.mp h1
    have h5 := arctan_strictMono h4
    have h6 := arctan_strictMono h3
    rw [arctan_neg] at h6
    rw [arctan_tan (by linarith) (by linarith)] at h5 h6
    exact abs_lt.mpr ⟨h6, h5⟩
  have hsin : ‖b 0‖ * sin α = ‖b 1‖ * sin β := by
    refine mul_right_cancel₀ hA.ne' ?_
    linear_combination hsα - hsβ
  have hval := planar_value hr hk hr0 hs0 hα hβ hsin (y := y) hy1
  -- the length of the resultant
  have hL : ‖b 0‖ * cos α + ‖b 1‖ * cos β = ‖b 0 + b 1‖ := by
    refine mul_right_cancel₀ hA.ne' ?_
    linear_combination hcα + hcβ - hnA
  rw [hL] at hval
  have hyA : ‖b 0 + b 1‖ * y * (‖b 0‖ * sin α) = 2 * ⟪ξ, b 0⟫ := by
    have h1 : y * √m = 2 * ⟪ξ, b 0⟫ := div_mul_cancel₀ _ hm0.ne'
    linear_combination y * hsα + h1
  have hξ1 : ⟪ξ, b 1⟫ = -⟪ξ, b 0⟫ := by
    rw [inner_add_right] at hξ
    linarith
  -- transport to the plane
  have hmove : blockMoment Finset.univ 0 b 1 (b 0 + b 1 + (2 : ℝ) • ξ)
      (-(b 0 + b 1) + (2 : ℝ) • ξ) = blockMoment (Finset.univ : Finset (Fin 2)) 0
        (fun i => if i = 0 then pt (‖b 0‖ * cos α) (-(‖b 0‖ * sin α)) else
          pt (‖b 1‖ * cos β) (‖b 1‖ * sin β)) 1
          (pt ‖b 0 + b 1‖ (-(‖b 0 + b 1‖ * y))) (-pt ‖b 0 + b 1‖ (‖b 0 + b 1‖ * y)) := by
    have hξ0 : ⟪b 0, ξ⟫ = ⟪ξ, b 0⟫ := real_inner_comm _ _
    have hξ1' : ⟪b 1, ξ⟫ = -⟪ξ, b 0⟫ := (real_inner_comm _ _).trans hξ1
    have hα1 := sin_sq_add_cos_sq α
    have hβ1 := sin_sq_add_cos_sq β
    have hcω' : ‖b 0‖ * cos α * (‖b 1‖ * cos β) + -(‖b 0‖ * sin α) * (‖b 1‖ * sin β) =
        ⟪b 0, b 1⟫ := by
      rw [← hcω, cos_add]
      ring
    refine blockMoment_congr _ _ _ (fun i j => ?_) (fun i => ?_) fun i => ?_
    · fin_cases i <;> fin_cases j
      · change ⟪b 0, b 0⟫ = ⟪pt _ _, pt _ _⟫
        rw [inner_pt, real_inner_self_eq_norm_sq]
        linear_combination -‖b 0‖ ^ 2 * hα1
      · change ⟪b 0, b 1⟫ = ⟪pt _ _, pt _ _⟫
        rw [inner_pt, hcω']
      · change ⟪b 1, b 0⟫ = ⟪pt _ _, pt _ _⟫
        rw [inner_pt, real_inner_comm, ← hcω']
        ring
      · change ⟪b 1, b 1⟫ = ⟪pt _ _, pt _ _⟫
        rw [inner_pt, real_inner_self_eq_norm_sq]
        linear_combination -‖b 1‖ ^ 2 * hβ1
    · fin_cases i
      · change ⟪b 0, _⟫ = ⟪pt _ _, pt _ _⟫
        rw [inner_pt, inner_add_right, real_inner_smul_right, h01', hξ0]
        linear_combination -hcα - hyA
      · change ⟪b 1, _⟫ = ⟪pt _ _, pt _ _⟫
        rw [inner_pt, inner_add_right, real_inner_smul_right, h11', hξ1']
        linear_combination -hcβ + hyA - ‖b 0 + b 1‖ * y * hsin
    · fin_cases i
      · change ⟪b 0, _⟫ = ⟪pt _ _, -pt _ _⟫
        rw [inner_neg_right, inner_pt, inner_add_right, inner_neg_right, real_inner_smul_right,
          h01', hξ0]
        linear_combination hcα - hyA
      · change ⟪b 1, _⟫ = ⟪pt _ _, -pt _ _⟫
        rw [inner_neg_right, inner_pt, inner_add_right, inner_neg_right, real_inner_smul_right,
          h11', hξ1']
        linear_combination hcβ + hyA - ‖b 0 + b 1‖ * y * hsin
  rw [hmove, hval]
  have harea : ‖b 0‖ * ‖b 1‖ * sin (α + β) = √m := by linear_combination hsω
  rw [harea, pairDensity, bisectorConstant, wedgeKernel, wedgeDenominator, reciprocalOpening, hαβ,
    wedgeDensity]
  congr 1
  rw [show π / 2 - α + arctan y + (π / 2 - α - arctan y) = π - 2 * α by ring,
    show π / 2 - α + arctan y - (π / 2 - α - arctan y) = 2 * arctan y by ring,
    show π / (π - (α + β)) * (2 * arctan y) = 2 * (π / (π - (α + β))) * arctan y by ring]
  ring

end HearingTetrahedra.LowContactFormula
