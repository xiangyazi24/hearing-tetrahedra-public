import HearingTetrahedra.Wave.FirstArrival.CollinearRightEnd
import HearingTetrahedra.Wave.FirstArrival.ChartLocalRows
import Mathlib.Tactic

/-! # Local geometric guards at the right end of an ordinary retrace -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive
open Matrix WithLp
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.FirstArrival

private theorem oppositeFeet_marked_faces_width {v : Face → Point}
    (hv : AffineIndependent ℝ v) {a b c d : Face} (f : Four a b c d)
    {X Y : Point} (feet : OppositeFeet v X Y)
    (xa : a ∈ faces v X) (xb : b ∈ faces v X) :
    faces v X = {a,b} ∧ faces v Y = {c,d} ∧ pairWidth v c d = width v := by
  have hx : faces v X = {a,b} := faces_eq_pair_of_card_le_two f.ab feet.pair.le xa xb
  have hc : ({a,b} : Finset Face)ᶜ = {c,d} := by
    ext i
    rcases four_label_cases f i with rfl|rfl|rfl|rfl <;>
      simp [f.ab,f.ac,f.ad,f.bc,f.bd,f.cd,Ne.symm f.ab,Ne.symm f.ac,Ne.symm f.ad,
        Ne.symm f.bc,Ne.symm f.bd,Ne.symm f.cd]
  have hy : faces v Y = {c,d} := by rw [feet.opposite,hx,hc]
  have hcomp : ({c,d} : Finset Face)ᶜ = faces v X := by
    rw [← hc,compl_compl,hx]
  have hxe : X ∈ edgeLine v ({c,d} : Finset Face)ᶜ := by
    intro i hi
    rw [hcomp] at hi
    exact mem_faces.mp hi
  have hye : Y ∈ edgeLine v ({c,d} : Finset Face) := by
    intro i hi
    rw [← hy] at hi
    exact mem_faces.mp hi
  have h : pairWidth v c d ≤ dist Y X :=
    (pairWidth_isLeast v hv c d f.cd).2 ⟨Y,hye,X,hxe,rfl⟩
  rw [dist_comm Y X,feet.distance] at h
  exact ⟨hx,hy,le_antisymm h (width_le_pair v c d f.cd)⟩

/-- The shortest opposite feet have their true signed displacement
along the mirror resultant. Here the displacement points from the
mirror foot to the active foot. -/
theorem oppositeFeet_marked_radial {v : Face → Point}
    (hv : AffineIndependent ℝ v) {a b c d : Face} (f : Four a b c d)
    {X Y : Point} (feet : OppositeFeet v X Y)
    (xa : a ∈ faces v X) (xb : b ∈ faces v X) :
    X - Y = (‖grad v c + grad v d‖⁻¹)^2 • (grad v c + grad v d) := by
  obtain ⟨hx,hy,hwidth⟩ := oppositeFeet_marked_faces_width hv f feet xa xb
  let M := grad v c + grad v d
  change X - Y = (‖M‖⁻¹)^2 • M
  have hMpos : 0 < ‖M‖ := inv_pos.mp (pairWidth_pos v hv c d f.cd)
  have hxsum := bary_sum v X
  rw [sum_four_eq f (fun i => bary v i X),mem_faces.mp xa,mem_faces.mp xb] at hxsum
  have hyc : bary v c Y = 0 := mem_faces.mp (by rw [hy];simp)
  have hyd : bary v d Y = 0 := mem_faces.mp (by rw [hy];simp)
  have hdot : ⟪M,X-Y⟫ = 1 := by
    dsimp only [M]
    rw [inner_add_left,← bary_sub v c X Y,← bary_sub v d X Y,hyc,hyd]
    linarith only [hxsum]
  have hdist : ‖X - Y‖ = ‖M‖⁻¹ := by
    rw [← dist_eq_norm,feet.distance,← hwidth]
    rfl
  have hunit : (‖M‖⁻¹)^2 * ‖M‖^2 = 1 := by
    rw [← mul_pow,inv_mul_cancel₀ hMpos.ne',one_pow]
  have hsquare : ‖(X - Y) - (‖M‖⁻¹)^2 • M‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real,real_inner_smul_right,← real_inner_comm (X-Y) M,hdot,hdist,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖M‖⁻¹),mul_pow,
      show ((‖M‖⁻¹)^2)^2 * ‖M‖^2 = (‖M‖⁻¹)^2 by
        rw [pow_two ((‖M‖⁻¹)^2),mul_assoc,hunit,mul_one]]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsquare))

/-- The local projection and strict-altitude guards of the ordinary
right-end model follow from the pair of minimizing feet. -/
theorem retrace_guards_of_opposite_feet {v : Face → Point}
    (hv : AffineIndependent ℝ v) (hn : NonDiametral v)
    {a b c d : Face} (f : Four a b c d) {X Y : Point}
    (feet : OppositeFeet v X Y) (xa : a ∈ faces v X) (xb : b ∈ faces v X)
    (hright : dihedral v c d = Real.pi / 2) (hsector : Sector v) :
    LocalProjections v (a,b,c,d) ∧ RetraceClearance v (a,b,c,d) := by
  obtain ⟨hx,hy,hwidth⟩ := oppositeFeet_marked_faces_width hv f feet xa xb
  let M := grad v c + grad v d
  have hMpos : 0 < ‖M‖ := inv_pos.mp (pairWidth_pos v hv c d f.cd)
  have hnorm (i : Face) : 0 < ‖grad v i‖ := norm_pos_iff.mpr (FirstActive.grad_ne_zero hv i)
  have hcd : ⟪grad v c, grad v d⟫ = 0 := by
    have h := cos_dihedral_grad hv c d
    rw [hright,Real.cos_pi_div_two] at h
    have he := (div_eq_iff (mul_pos (hnorm c) (hnorm d)).ne').mp h.symm
    linarith
  have hdc : ⟪grad v d, grad v c⟫ = 0 := by rw [real_inner_comm,hcd]
  have hab : ⟪grad v a,grad v b⟫ ≤ 0 := by
    by_contra! hpos
    let σ := Four.permutation f
    have e0 : σ 0 = a := rfl
    have e1 : σ 1 = b := rfl
    have e2 : σ 2 = c := rfl
    have e3 : σ 3 = d := rfl
    apply hn.not_opposite_nonneg hv σ
    · simpa only [e0, e1, e2, e3,
        outwardGradient,toLp_ofLp,inner_neg_left,inner_neg_right,neg_neg] using hpos.le
    · simpa only [e0, e1, e2, e3,
        outwardGradient,toLp_ofLp,inner_neg_left,inner_neg_right,neg_neg] using
        (show 0 ≤ ⟪grad v c,grad v d⟫ by rw [hcd])
  have hclear (i : Face) : ‖grad v i‖ < ‖M‖ := by
    have hs := hsector i
    rw [← hwidth,pairWidth,altitude] at hs
    exact (inv_lt_inv₀ hMpos (hnorm i)).mp hs
  have hrad : X-Y=(‖M‖⁻¹)^2 • M := oppositeFeet_marked_radial hv f feet xa xb
  have hactive (i : Face) (hxi : i ∈ faces v X) (hyi : i ∉ faces v Y) :
      ⟪grad v i,M⟫ < 0 := by
    have hypos : 0 < bary v i Y := by
      apply lt_of_le_of_ne (feet.inside_right i)
      exact fun e => hyi (mem_faces.mpr e.symm)
    have h := bary_sub v i X Y
    rw [mem_faces.mp hxi,hrad,real_inner_smul_right] at h
    have hh : (‖M‖⁻¹)^2 * ⟪grad v i,M⟫ < 0 := by linarith
    by_contra! hc
    exact (not_lt_of_ge (mul_nonneg (pow_pos (inv_pos.mpr hMpos) _).le hc)) hh
  refine ⟨?_,⟨hab,hclear a,hclear b⟩⟩
  change 0 < ⟪grad v c,M⟫ ∧ 0 < ⟪grad v d,M⟫ ∧
    ⟪grad v a,M⟫ < 0 ∧ ⟪grad v b,M⟫ < 0
  refine ⟨?_,?_,hactive a xa ?_,hactive b xb ?_⟩
  · dsimp only [M]
    rw [inner_add_right,hcd,add_zero,real_inner_self_eq_norm_sq]
    exact pow_pos (hnorm c) _
  · dsimp only [M]
    rw [inner_add_right,hdc,zero_add,real_inner_self_eq_norm_sq]
    exact pow_pos (hnorm d) _
  · rw [hy]
    simp [f.ac,f.ad]
  · rw [hy]
    simp [f.bc,f.bd]

end HearingTetrahedra.Wave.FirstArrival
