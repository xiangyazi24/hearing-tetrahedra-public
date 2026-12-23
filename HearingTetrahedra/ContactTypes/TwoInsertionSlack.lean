import HearingTetrahedra.ContactTypes.SupportCharts

/-!
# Both touched insertions force positive slack at every altitude

No global direction-sign assumption is used.

Both touched insertions and slack.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths WithLp
open scoped BigOperators RealInnerProductSpace

/-- Every relabeled area chart of a physical tetrahedron is affinely independent. -/
theorem areaChart_independent (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) : AffineIndependent ℝ (supportChart (steps v) σ) := by
  let c := (3 * volume v)⁻¹
  let F : Point →ₗ[ℝ] Point := c • LinearMap.id
  apply (AffineIndependent.of_comp F.toAffineMap)
  have hs (i : Face) : toLp 2 (CumulativeOrders.outwardGradient v i) = c • steps v i := by
    rw [CumulativeOrders.outwardGradient_eq_outwardArea v hv, toLp_smul]
    rfl
  have he : F.toAffineMap ∘ supportChart (steps v) σ =
      (![0,(CumulativeOrders.returnFrame v σ).2.1,(CumulativeOrders.returnFrame v σ).1,(CumulativeOrders.returnFrame v σ).2.2] : Face → Point) := by
    funext j
    fin_cases j <;>
      simp [F, supportChart, CumulativeOrders.returnFrame, Function.comp_apply, hs, smul_add, smul_neg, Matrix.cons_val]
  rw [he]
  exact CumulativeOrders.returnFrame_affineIndependent v hv σ

/-- Five strict pairwise signs and the one zero from the two touch equalities.
All six are in physical vector coordinates. -/
theorem two_touches_signs {X Z Y O : Point} {R : ℝ}
    (hi : Function.Injective (![0,X,Z,Y] : Face → Point))
    (B : CumulativeOrders.PositiveBall (![0,X,Z] : Fin 3 → Point) O R)
    (hY : ‖Y-O‖ = R) (hC : ‖Z-Y-O‖ = R) :
    ⟪X,Z-X⟫ < 0 ∧ ⟪X,-Y⟫ < 0 ∧ ⟪X,Y-Z⟫ < 0 ∧
    ⟪Z-X,-Y⟫ < 0 ∧ ⟪Z-X,Y-Z⟫ < 0 ∧ ⟪-Y,Y-Z⟫ = 0 := by
  obtain ⟨ht,w,hw,hm,ho⟩ := B
  let a := w 1
  let b := w 2
  have ha : 0 < a := hw 1
  have hb : 0 < b := hw 2
  have hmass : w 0 + a + b = 1 := by simpa only [Fin.sum_univ_three] using hm
  have hc : 0 < 1-a-b := by linarith [hw 0]
  have hO : O = a • X+b • Z := by
    simpa [Fin.sum_univ_three, a, b, Matrix.cons_val] using ho.symm
  have hR : ‖O‖ = R := by simpa using ht 0
  have shell (D : Point) (h : ‖D-O‖=R) : 2*⟪D,O⟫=‖D‖^2 := by
    have h2 := congrArg (fun x : ℝ => x^2) (h.trans hR.symm)
    rw [norm_sub_sq_real] at h2
    linarith
  have xx := shell X (ht 1)
  have zz := shell Z (ht 2)
  have yy := shell Y hY
  have zy := shell (Z-Y) hC
  have xz : ⟪Z,X⟫=⟪X,Z⟫ := real_inner_comm _ _
  have yx : ⟪Y,X⟫=⟪X,Y⟫ := real_inner_comm _ _
  have yz : ⟪Y,Z⟫=⟪Z,Y⟫ := real_inner_comm _ _
  simp only [hO, inner_add_right, real_inner_smul_right, inner_sub_left,
    real_inner_self_eq_norm_sq, norm_sub_sq_real, xz, yx, yz] at xx zz yy zy
  let x := ‖X‖^2; let z := ‖Z‖^2; let y := ‖Y‖^2
  let u := ⟪X,Z⟫; let v := ⟪X,Y⟫; let m := ⟪Z,Y⟫
  have hX0 : X ≠ 0 := hi.ne (by decide : (1:Face)≠0)
  have hZ0 : Z ≠ 0 := hi.ne (by decide : (2:Face)≠0)
  have hY0 : Y ≠ 0 := hi.ne (by decide : (3:Face)≠0)
  have hXY0 : X ≠ Z := hi.ne (by decide : (1:Face)≠2)
  have hZY0 : Z ≠ Y := hi.ne (by decide : (2:Face)≠3)
  have hx : 0 < x := sq_pos_of_pos (norm_pos_iff.mpr hX0)
  have hz : 0 < z := sq_pos_of_pos (norm_pos_iff.mpr hZ0)
  have hy : 0 < y := sq_pos_of_pos (norm_pos_iff.mpr hY0)
  have hxm : 0 < x+z-2*u := by
    have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hXY0))
    rw [norm_sub_sq_real] at hp
    dsimp only [x, z, u]
    nlinarith
  have hzm : 0 < z+y-2*m := by
    have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hZY0))
    rw [norm_sub_sq_real] at hp
    dsimp only [z, y, m]
    nlinarith
  have ex : 2*(a*x+b*u)=x := xx
  have ez : 2*(a*u+b*z)=z := zz
  have ey : 2*(a*v+b*m)=y := yy
  have ec : 2*(a*(u-v)+b*(z-m))=z+y-2*m := by
    dsimp only [u,v,z,m,y]
    linear_combination zy
  have ax : 2*a*(x*z-u^2)=z*(x-u) := by linear_combination z*ex-u*ez
  have bz : 2*b*(x*z-u^2)=x*(z-u) := by linear_combination x*ez-u*ex
  have det : 0 < x*z-u^2 := by
    by_contra! h
    have h₁ : x-u ≤ 0 := by
      by_contra! hpos
      have hp : 0 < z*(x-u) := mul_pos hz hpos
      have hn : 2*a*(x*z-u^2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      nlinarith [ax, hp, hn]
    have h₂ : z-u ≤ 0 := by
      by_contra! hpos
      have hp : 0 < x*(z-u) := mul_pos hx hpos
      have hn : 2*b*(x*z-u^2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      nlinarith [bz, hp, hn]
    linarith
  obtain ⟨hm0,hd,hd1,hd2,hd3,hd4⟩ :=
    triangle_two_touch_dots x z y u v m a b hx hz hy hzm hxm det ha hb hc ex ez ey ec
  dsimp [x,z,y,u,v,m] at hm0 hd hd1 hd2 hd3 hd4
  simp only [inner_sub_right, inner_sub_left, inner_neg_left, inner_neg_right,
    real_inner_self_eq_norm_sq, yz]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- Each label has at most one orthogonal neighbor; all other distinct
neighbors have negative dot product. This property is index-independent. -/
def SparseRightAngles (u : Face → Point) : Prop :=
  ∃ mate : Face → Face, ∀ i j, i ≠ j →
    ⟪u i,u j⟫ ≤ 0 ∧ (⟪u i,u j⟫=0 → j=mate i)

/-- Transfer the unique possible orthogonal neighbor along an arbitrary
permutation, conjugating the mate map. -/
theorem SparseRightAngles.of_perm {u : Face → Point} (σ : Equiv.Perm Face)
    (h : SparseRightAngles (u ∘ σ)) : SparseRightAngles u := by
  obtain ⟨m,hm⟩ := h
  refine ⟨fun i => σ (m (σ.symm i)), ?_⟩
  intro i j hij
  have H := hm (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
  simp only [Function.comp_apply, σ.apply_symm_apply] at H
  exact ⟨H.1, fun e => (σ.apply_symm_apply j).symm.trans (congrArg σ (H.2 e))⟩

/-- Both positive-triangle insertions touch, so the four area
normals have only one possible orthogonal pair. -/
theorem Triangle.sparse_dots {v : Face → Point} (h : Triangle v true)
    (hv : AffineIndependent ℝ v) : SparseRightAngles (steps v) := by
  obtain ⟨σ,O,R,B,hY,hC,_,he⟩ := h
  obtain ⟨ey,ec⟩ := he.mpr rfl
  let X := steps v (σ 0)
  let Z := X + steps v (σ 1)
  let Y := -steps v (σ 2)
  have hi : Function.Injective (![0,X,Z,Y] : Face → Point) :=
    (areaChart_independent v hv σ).injective
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := two_touches_signs hi B ey ec
  have balance : steps v (σ 0)+steps v (σ 1)+steps v (σ 2)+steps v (σ 3)=0 := by
    have he' := congrArg (toLp 2) (AreaNormals.outward_balance v σ)
    simpa only [steps, toLp_add,toLp_zero] using he'
  have e1 : steps v (σ 1)=Z-X := by dsimp [Z,X]; abel
  have e2 : steps v (σ 2)=-Y := by simp [Y]
  have e3 : steps v (σ 3)=Y-Z := by
    rw [eq_neg_of_add_eq_zero_right balance]; dsimp [X,Y,Z]; abel
  have e (i : Face) : (steps v ∘ σ) i = (![X,Z-X,-Y,Y-Z] : Face → Point) i := by
    fin_cases i
    · rfl
    · exact e1
    · exact e2
    · exact e3
  apply SparseRightAngles.of_perm σ
  refine ⟨![0,1,3,2], ?_⟩
  intro i j hij
  rw [e,e]
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three] at *
  all_goals
    simp_all only [real_inner_comm]
  all_goals
    refine ⟨?_, ?_⟩
  all_goals
    first
    | rfl
    | linarith
    | (intro heq; first | rfl | linarith)

end HearingTetrahedra.ContactTypes
