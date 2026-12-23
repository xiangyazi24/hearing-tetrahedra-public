import HearingTetrahedra.Wave.FirstArrival.OrdinaryPhysicalRows
import HearingTetrahedra.FirstActive.NonzeroPairGeometry
import Mathlib.Tactic

/-! # The open opposite feet and the developed chord of a marked triangle -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive HearingTetrahedra.ActiveRow.Geometry
open HearingTetrahedra.AreaNormals (Vec len opening len_sq len_nonneg cos_opening)
open Matrix WithLp Real
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.FirstArrival

/-- The perpendicular foot parameters on the two opposite edges. -/
def canonicalFeet {w : Face → Point} (hw : AffineIndependent ℝ w) (ρ : Equiv.Perm Face)
    (hf : Four (ρ 0) (ρ 1) (ρ 2) (ρ 3))
    (hc : 0 < ⟪grad w (ρ 2),grad w (ρ 2)+grad w (ρ 3)⟫)
    (hd : 0 < ⟪grad w (ρ 3),grad w (ρ 2)+grad w (ρ 3)⟫)
    (ha : ⟪grad w (ρ 0),grad w (ρ 2)+grad w (ρ 3)⟫ < 0)
    (hb : ⟪grad w (ρ 1),grad w (ρ 2)+grad w (ρ 3)⟫ < 0) :
    Inverse.OpenOppositeFeet w ρ := by
  let X := markedFoot w (ρ 0) (ρ 1) (ρ 2) (ρ 3)
  let P := X - (‖grad w (ρ 2)+grad w (ρ 3)‖^2)⁻¹ • (grad w (ρ 2)+grad w (ρ 3))
  let s := bary w (ρ 3) X
  let t := bary w (ρ 1) P
  have hm : Rigidity.mirrorFoot w ρ s = X := by
    have h := markedFoot.bary_d hw hf
    change s = _ at h
    simp only [Rigidity.mirrorFoot, h, X, markedFoot]
  have ho : Rigidity.activeFoot w ρ t = P := (markedFoot.opposite_line_form hw hf).symm
  have hs := markedFoot.coordinates_pos hw hf hc hd
  have hsa : 0 < bary w (ρ 2) X := hs.1
  have hsd : 0 < s := hs.2
  have hsSum := bary_sum w X
  rw [sum_four_eq hf, markedFoot.bary_a hw hf, markedFoot.bary_b hw hf] at hsSum
  have hs1 : s < 1 := by dsimp [s]; linarith only [hsa,hsSum]
  have hqp : 0 < (‖grad w (ρ 2)+grad w (ρ 3)‖^2)⁻¹ :=
    inv_pos.mpr (sq_pos_of_pos (inv_pos.mp (pairWidth_pos w hw (ρ 2) (ρ 3) hf.cd)))
  have ht0 : 0 < t := by
    change 0 < bary w (ρ 1) P
    dsimp only [P]
    rw [sub_eq_add_neg, ← neg_smul, bary_add_smul, markedFoot.bary_b hw hf]
    exact by simpa only [zero_add,mul_neg,neg_mul] using mul_pos hqp (neg_pos.mpr hb)
  have hta : 0 < bary w (ρ 0) P := by
    dsimp only [P]
    rw [sub_eq_add_neg, ← neg_smul, bary_add_smul, markedFoot.bary_a hw hf]
    exact by simpa only [zero_add,mul_neg,neg_mul] using mul_pos hqp (neg_pos.mpr ha)
  have htSum := bary_sum w P
  rw [sum_four_eq hf, markedFoot.bary_c_opposite hw hf, markedFoot.bary_d_opposite hw hf] at htSum
  have ht1 : t < 1 := by dsimp [t]; linarith only [hta,htSum]
  have hV : AreaNormals.footDisplacement w ρ s t = ofLp (P-X) := by
    unfold AreaNormals.footDisplacement
    change ofLp (Rigidity.activeFoot w ρ t - Rigidity.mirrorFoot w ρ s) = _
    rw [hm,ho]
  refine ⟨s,t,⟨hsd,hs1⟩,⟨ht0,ht1⟩,?_ ,?_⟩
  · have h : ⟪X-P, w (ρ 3) - w (ρ 2)⟫ = 0 := markedFoot.displacement_perp_mirror hw hf
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    rw [hV, ← neg_sub X P, ofLp_neg, neg_dotProduct, neg_eq_zero, dotProduct_comm]
    exact h
  · have h : ⟪X-P, w (ρ 1) - w (ρ 0)⟫ = 0 := markedFoot.displacement_perp_active hw hf
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    rw [hV, ← neg_sub X P, ofLp_neg, neg_dotProduct, neg_eq_zero, dotProduct_comm]
    exact h

/-- If the explicit geometric chart clock is two in scaled coordinates, the
mirror chord has length two. This is the forward direction of the scalar
clock-at-the-foot calculation. -/
theorem measured_of_mirror_rate (C D V : Vec) (hc : 0 < len C) (hd : 0 < len D)
    (hg : V ⬝ᵥ (C+D) = 1) (hr : ∃ μ : ℝ, V = μ • (C+D))
    (hQ : len (C+D) = sin (opening C D)) :
    len (mirrorChord (unitVec C) (unitVec D) V) = 2 := by
  obtain ⟨μ,hμ⟩ := hr
  have hgap := hg
  rw [hμ, smul_dotProduct, smul_eq_mul, ← len_sq] at hgap
  have hp : 0 < μ := by
    by_contra hh
    have hh' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh) (sq_nonneg (len (C+D)))
    linarith only [hgap,hh']
  have hprod : len V * sin (opening C D) = 1 := by
    rw [← hQ, hμ, lenScale, abs_of_pos hp]
    nlinarith only [hgap]
  have hV : (μ*len C) • unitVec C + (μ*len D) • unitVec D = V := by
    rw [hμ, unitVec, unitVec, smul_smul, smul_smul, smul_add]
    rw [mul_assoc,mul_inv_cancel₀ hc.ne',mul_one,mul_assoc,mul_inv_cancel₀ hd.ne',mul_one]
  have hdot : unitVec C ⬝ᵥ unitVec D = -cos (opening C D) := by
    rw [unitVec,unitVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,cos_opening]
    field_simp [hc.ne',hd.ne']
  have hs := mirrorChord_sq (unitVec C) (unitVec D) (μ*len C) (μ*len D)
    (unit_len_sq C hc) (unit_len_sq D hd)
  rw [hV,hdot,neg_sq] at hs
  rw [show 1 - cos (opening C D)^2 = sin (opening C D)^2 by
    linarith only [sin_sq_add_cos_sq (opening C D)]] at hs
  have hh : 4 * sin (opening C D)^2 * len V^2 = 4 := by
    calc
      _ = 4 * (len V * sin (opening C D))^2 := by ring
      _ = 4 := by rw [hprod]; norm_num
  rw [hh] at hs
  have hn := len_nonneg (mirrorChord (unitVec C) (unitVec D) V)
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hs]; norm_num :
    len (mirrorChord (unitVec C) (unitVec D) V)^2 = (2 : ℝ)^2)).elim id
      (fun he => by linarith)

/-- Squared comparison of the frozen-angle input with the half angle.
The strict sign of the axial projection is needed for the small branch. -/
theorem frozen_ratio_sq_le_half {A B c Q : ℝ} (_hA : 0 < A) (_hB : 0 < B)
    (hAB : A ≤ B) (hc0 : 0 ≤ c) (_hc1 : c < 1) (hq : 0 < Q)
    (hdef : Q^2 = A^2+B^2-2*A*B*c) (hproj : 0 < A-B*c) :
    ((A-B*c)/Q)^2 ≤ (1-c)/2 := by
  have hh : 0 ≤ (1+c)*(B-A)*(A+(1-2*c)*B) := by
    apply mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hAB))
    nlinarith [mul_pos (sub_pos.mpr _hc1) _hB]
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hq)]
  nlinarith [hdef]

/-- Strict altitude clearance at a right-mirror return places the frozen
angle strictly beyond the only possible pole on the smaller half chart. -/
theorem retrace_frozen_ratio_gt_cos {A B c Q : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB : A ≤ B) (hc0 : 0 ≤ c) (hc1 : c < 1) (hQB : B < Q)
    (hdef : Q^2 = A^2+B^2-2*A*B*c) :
    c < 1/2 ∧ c < (A-B*c)/Q := by
  have hq : 0 < Q := hB.trans hQB
  have hs : B^2 < Q^2 := by nlinarith
  have htwo : 0 < A-2*B*c := by
    by_contra h
    have he := mul_nonpos_of_nonneg_of_nonpos hA.le (le_of_not_gt h)
    nlinarith only [hs,hdef,he]
  have hp : 0 < (1-c^2)*A*(A-2*B*c) := by
    apply mul_pos (mul_pos _ hA) htwo
    nlinarith
  have hsq : (c*Q)^2 < (A-B*c)^2 := by nlinarith only [hp,hdef]
  have hnum : 0 < A-B*c := by nlinarith
  refine ⟨?_, (lt_div_iff₀ hq).2 ?_⟩
  · by_contra h
    have h' := mul_nonneg hB.le (show 0 ≤ 2*c-1 by linarith)
    nlinarith
  · nlinarith [mul_nonneg hc0 hq.le]

end HearingTetrahedra.Wave.FirstArrival
