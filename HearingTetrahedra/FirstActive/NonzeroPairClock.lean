import HearingTetrahedra.FirstActive.NonzeroPairActive
import HearingTetrahedra.FirstActive.ProductEndpoint.Clock

/-!
# The first active length for the type `pair false`

Every active nonright pair is a cross edge.  Its reflection bound is at least `2*dOff` away from
the hinge and at least `2*dHinge` on the hinge.  The explicit common-foot triangles attain the
corresponding bound, so these are the exact first-active times.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram CumulativeOrders
open InnerProductGeometry WithLp
open scoped RealInnerProductSpace BigOperators

namespace NonzeroPairChart

variable {w : Face → Point} (C : NonzeroPairChart w)

/-- A nonright face pair is one of the four cross pairs, in either orientation. -/
theorem nonright_cross_pairs {a b : Face} (h : ProductEndpoint.NonRightFacePair w a b) :
    (a = C.σ 1 ∧ b = C.σ 3) ∨ (a = C.σ 3 ∧ b = C.σ 1) ∨
    (a = C.σ 0 ∧ b = C.σ 2) ∨ (a = C.σ 2 ∧ b = C.σ 0) ∨
    (a = C.σ 0 ∧ b = C.σ 3) ∨ (a = C.σ 3 ∧ b = C.σ 0) ∨
    (a = C.σ 1 ∧ b = C.σ 2) ∨ (a = C.σ 2 ∧ b = C.σ 1) := by
  have hab : dihedral w (C.σ 0) (C.σ 1) = Real.pi / 2 :=
    dihedral_eq_right_of_inner_zero C.independent C.right_ab
  have hcd : dihedral w (C.σ 2) (C.σ 3) = Real.pi / 2 :=
    dihedral_eq_right_of_inner_zero C.independent C.right_cd
  rcases C.four.cases a with rfl | rfl | rfl | rfl <;>
  rcases C.four.cases b with rfl | rfl | rfl | rfl <;>
  first
    | exact (h.1 rfl).elim
    | exact (h.2 hab).elim
    | exact (h.2 hcd).elim
    | exact (h.2 ((dihedral_comm w _ _).trans hab)).elim
    | exact (h.2 ((dihedral_comm w _ _).trans hcd)).elim
    | simp

/-- Off the hinge, a `bd` mark with mirrors `a,c` has the selected lower bound. -/
theorem off_lower_bd {X Y Z : Point}
    (t : MarkedTriangle w (C.σ 1) (C.σ 3) (C.σ 0) (C.σ 2) X Y Z) :
    2 * C.dOff ≤ trianglePerimeter (X, Y, Z) := by
  have hb := markedTriangle_perimeter_lower_bound C.independent t
  rw [mul_assoc, C.reflectionHalf_ac] at hb
  exact hb

/-- Off the hinge, an `ac` mark with mirrors `b,d` has the selected lower bound. -/
theorem off_lower_ac {X Y Z : Point}
    (t : MarkedTriangle w (C.σ 0) (C.σ 2) (C.σ 1) (C.σ 3) X Y Z) :
    2 * C.dOff ≤ trianglePerimeter (X, Y, Z) := by
  have hb := markedTriangle_perimeter_lower_bound C.independent t
  rw [mul_assoc, C.reflectionHalf_bd] at hb
  have hs := Real.sqrt_le_sqrt C.rhoSq_ac_le_bd
  dsimp only [dOff]
  nlinarith

/-- Off the hinge, an `ad` mark with mirrors `b,c` has the selected lower bound. -/
theorem off_lower_ad {X Y Z : Point}
    (t : MarkedTriangle w (C.σ 0) (C.σ 3) (C.σ 1) (C.σ 2) X Y Z) :
    2 * C.dOff ≤ trianglePerimeter (X, Y, Z) := by
  have hb := markedTriangle_perimeter_lower_bound C.independent t
  rw [mul_assoc, C.reflectionHalf_bc] at hb
  have hs := Real.sqrt_le_sqrt C.rhoSq_ac_lt_bc.le
  dsimp only [dOff]
  nlinarith

/-- Off the hinge, a `bc` mark with mirrors `a,d` has the selected lower bound. -/
theorem off_lower_bc {X Y Z : Point}
    (t : MarkedTriangle w (C.σ 1) (C.σ 2) (C.σ 0) (C.σ 3) X Y Z) :
    2 * C.dOff ≤ trianglePerimeter (X, Y, Z) := by
  have hb := markedTriangle_perimeter_lower_bound C.independent t
  rw [mul_assoc, C.reflectionHalf_ad] at hb
  have hs := Real.sqrt_le_sqrt C.rhoSq_ac_lt_ad.le
  dsimp only [dOff]
  nlinarith

/-- On the hinge, the `bd` reflection half-length is exactly `dHinge`. -/
theorem hinge_sqrt_bd (hh : C.H = C.u * C.v) :
    Real.sqrt (C.rhoSq (C.u * C.v * C.U)) = C.dHinge := by
  have heq : C.rhoSq (C.u * C.v * C.U) = C.dHinge ^ 2 := by
    rw [C.hinge_rhoSq_bd hh, C.dHinge_sq, one_div]
  have hd : 0 ≤ C.dHinge := by
    have h := C.dHinge_gt_one hh
    linarith
  rw [heq, Real.sqrt_sq hd]

/-- On the hinge, `dHinge` is below the square root of any value whose square
majorizes `1/U`. -/
theorem hinge_dHinge_le_sqrt {T : ℝ} (hh : C.H = C.u * C.v)
    (hT : 0 ≤ C.rhoSq T) (h : C.dHinge ^ 2 ≤ C.rhoSq T) :
    C.dHinge ≤ Real.sqrt (C.rhoSq T) := by
  have hd : 0 ≤ C.dHinge := by
    have hpos := C.dHinge_gt_one hh
    linarith
  apply (sq_le_sq₀ hd (Real.sqrt_nonneg _)).mp
  rwa [Real.sq_sqrt hT]

/-- On the hinge, an `ac` mark has perimeter at least `2*dHinge`. -/
theorem hinge_lower_ac (hh : C.H = C.u * C.v) {X Y Z : Point}
    (t : MarkedTriangle w (C.σ 0) (C.σ 2) (C.σ 1) (C.σ 3) X Y Z) :
    2 * C.dHinge ≤ trianglePerimeter (X, Y, Z) := by
  have hb := markedTriangle_perimeter_lower_bound C.independent t
  rw [mul_assoc, C.reflectionHalf_bd, C.hinge_sqrt_bd hh] at hb
  exact hb

/-- On the hinge, an `ad` mark has perimeter at least `2*dHinge`. -/
theorem hinge_lower_ad (hh : C.H = C.u * C.v) {X Y Z : Point}
    (t : MarkedTriangle w (C.σ 0) (C.σ 3) (C.σ 1) (C.σ 2) X Y Z) :
    2 * C.dHinge ≤ trianglePerimeter (X, Y, Z) := by
  have hb := markedTriangle_perimeter_lower_bound C.independent t
  rw [mul_assoc, C.reflectionHalf_bc] at hb
  have hle : C.dHinge ^ 2 ≤ C.rhoSq (C.u * C.y * (1 - C.U)) := by
    rw [C.dHinge_sq, ← one_div, C.hinge_rhoSq_bc hh]
    exact one_div_le_one_div_of_le C.hy0 (C.hinge_y_lt_U hh).le
  have hnonneg : 0 ≤ C.rhoSq (C.u * C.y * (1 - C.U)) := by
    rw [C.hinge_rhoSq_bc hh]
    exact (one_div_pos.mpr C.hy0).le
  have hs := C.hinge_dHinge_le_sqrt hh hnonneg hle
  nlinarith

/-- On the hinge, a `bc` mark has perimeter at least `2*dHinge`. -/
theorem hinge_lower_bc (hh : C.H = C.u * C.v) {X Y Z : Point}
    (t : MarkedTriangle w (C.σ 1) (C.σ 2) (C.σ 0) (C.σ 3) X Y Z) :
    2 * C.dHinge ≤ trianglePerimeter (X, Y, Z) := by
  have hb := markedTriangle_perimeter_lower_bound C.independent t
  rw [mul_assoc, C.reflectionHalf_ad] at hb
  have hle : C.dHinge ^ 2 ≤ C.rhoSq (C.x * C.v * (1 - C.U)) := by
    rw [C.dHinge_sq, ← one_div, C.hinge_rhoSq_ad hh]
    exact one_div_le_one_div_of_le C.hx0 (C.hinge_x_lt_U hh).le
  have hnonneg : 0 ≤ C.rhoSq (C.x * C.v * (1 - C.U)) := by
    rw [C.hinge_rhoSq_ad hh]
    exact (one_div_pos.mpr C.hx0).le
  have hs := C.hinge_dHinge_le_sqrt hh hnonneg hle
  nlinarith

/-- A lower bound for one ordering of the mirrors holds for either ordering. -/
private theorem triangle_bound_of_mark {a b c d c' d' : Face} {s : Triple} {m : ℝ}
    (f : Four a b c' d') (tm : MarkedTriangle w a b c d s.1 s.2.1 s.2.2)
    (hb : ∀ X Y Z, MarkedTriangle w a b c' d' X Y Z → m ≤ trianglePerimeter (X, Y, Z)) :
    m ≤ trianglePerimeter s := by
  rcases ProductEndpoint.Four.complement_eq_or_swap tm.four f with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · subst hc hd
    exact hb _ _ _ tm
  · subst hc hd
    rw [← ProductEndpoint.trianglePerimeter_mirror_swap s]
    exact hb _ _ _ (ProductEndpoint.MarkedTriangle.swapMirrors tm)

/-- Every feasible triangle has perimeter at least `2*dOff` off the hinge. -/
theorem two_mul_dOff_le_triangle {t : Triple}
    (ht : FeasibleTriangle w t) : 2 * C.dOff ≤ trianglePerimeter t := by
  obtain ⟨s, a, b, c, d, -, hact, tm, -, hper⟩ :=
    ProductEndpoint.exists_markedTriangle_of_feasible ht
  refine le_trans ?_ hper
  rcases C.nonright_cross_pairs (ProductEndpoint.ActiveEdge.nonRightFacePair hact) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact triangle_bound_of_mark C.four_bd tm
      fun _ _ _ m => C.off_lower_bd m
  · exact triangle_bound_of_mark C.four_bd (ProductEndpoint.MarkedTriangle.swapMark tm)
      fun _ _ _ m => C.off_lower_bd m
  · exact triangle_bound_of_mark C.four_ac tm
      fun _ _ _ m => C.off_lower_ac m
  · exact triangle_bound_of_mark C.four_ac (ProductEndpoint.MarkedTriangle.swapMark tm)
      fun _ _ _ m => C.off_lower_ac m
  · exact triangle_bound_of_mark C.four_ad tm
      fun _ _ _ m => C.off_lower_ad m
  · exact triangle_bound_of_mark C.four_ad (ProductEndpoint.MarkedTriangle.swapMark tm)
      fun _ _ _ m => C.off_lower_ad m
  · exact triangle_bound_of_mark C.four_bc tm
      fun _ _ _ m => C.off_lower_bc m
  · exact triangle_bound_of_mark C.four_bc (ProductEndpoint.MarkedTriangle.swapMark tm)
      fun _ _ _ m => C.off_lower_bc m

/-- Every feasible triangle has perimeter at least `2*dHinge` on the hinge. -/
theorem two_mul_dHinge_le_triangle (hh : C.H = C.u * C.v) {t : Triple}
    (ht : FeasibleTriangle w t) : 2 * C.dHinge ≤ trianglePerimeter t := by
  obtain ⟨s, a, b, c, d, -, hact, tm, -, hper⟩ :=
    ProductEndpoint.exists_markedTriangle_of_feasible ht
  refine le_trans ?_ hper
  have hn := ProductEndpoint.ActiveEdge.nonRightFacePair hact
  rcases C.nonright_cross_pairs hn with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hn.2 (C.dihedral_bd_hinge hh)).elim
  · exact (hn.2 ((dihedral_comm w _ _).trans (C.dihedral_bd_hinge hh))).elim
  · exact triangle_bound_of_mark C.four_ac tm
      fun _ _ _ m => C.hinge_lower_ac hh m
  · exact triangle_bound_of_mark C.four_ac (ProductEndpoint.MarkedTriangle.swapMark tm)
      fun _ _ _ m => C.hinge_lower_ac hh m
  · exact triangle_bound_of_mark C.four_ad tm
      fun _ _ _ m => C.hinge_lower_ad hh m
  · exact triangle_bound_of_mark C.four_ad (ProductEndpoint.MarkedTriangle.swapMark tm)
      fun _ _ _ m => C.hinge_lower_ad hh m
  · exact triangle_bound_of_mark C.four_bc tm
      fun _ _ _ m => C.hinge_lower_bc hh m
  · exact triangle_bound_of_mark C.four_bc (ProductEndpoint.MarkedTriangle.swapMark tm)
      fun _ _ _ m => C.hinge_lower_bc hh m

/-- Off the hinge, the exact first-active time is `2*dOff`. -/
theorem firstActive_off_hinge (hh : C.H ≠ C.u * C.v) :
    firstActive w = ((2 * C.dOff : ℝ) : WithTop ℝ) := by
  obtain ⟨t, ht, hp⟩ := C.offTriangle_dOff (C.active_bd_off_hinge hh)
  apply le_antisymm (firstActive_le_of_feasibleTriangle C.independent ht _ hp.le)
  obtain ⟨m, hm, he, -⟩ := exists_firstActive_minimizer C.independent ⟨t, ht⟩
  rw [he]
  exact WithTop.coe_le_coe.mpr (C.two_mul_dOff_le_triangle hm)

/-- On the hinge, the exact first-active time is `2/sqrt(U)`. -/
theorem firstActive_hinge (hh : C.H = C.u * C.v) :
    firstActive w = ((2 * C.dHinge : ℝ) : WithTop ℝ) := by
  obtain ⟨t, ht, hp⟩ := C.hingeTriangle_exists (C.active_ac_hinge hh)
  apply le_antisymm (firstActive_le_of_feasibleTriangle C.independent ht _ hp.le)
  obtain ⟨m, hm, he, -⟩ := exists_firstActive_minimizer C.independent ⟨t, ht⟩
  rw [he]
  exact WithTop.coe_le_coe.mpr (C.two_mul_dHinge_le_triangle hh hm)

end NonzeroPairChart

end HearingTetrahedra.FirstActive
