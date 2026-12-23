import HearingTetrahedra.FirstActive.TetraNormals
import HearingTetrahedra.FirstActive.TwoMirrorGeometry

/-!
# Per-edge bounds and perimeter-two contact models

The perimeter of a marked triangle is at least twice the distance of the two opposite edge lines times the sine of the dihedral angle between the two mirror faces. This holds for every marked triangle with
specified contacts on all four faces.  It requires no minimizing path or
reflection law.  The two elementary perimeter-two constructions are the
altitude degeneracy through an active edge and an open opposite foot pair.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram WedgeBounds
open InnerProductGeometry
open scoped RealInnerProductSpace

/-- A triangle with an explicit four-label contact scheme. -/
structure MarkedTriangle (v : Face → Point) (a b c d : Face) (X Y Z : Point) : Prop where
  /-- The four labels are distinct. -/
  four : Four a b c d
  /-- All three corners belong to the solid. -/
  insideX : Inside v X
  /-- The second corner belongs to the solid. -/
  insideY : Inside v Y
  /-- The third corner belongs to the solid. -/
  insideZ : Inside v Z
  /-- The first corner meets the first marked face. -/
  xa : a ∈ faces v X
  /-- The first corner meets the second marked face. -/
  xb : b ∈ faces v X
  /-- The second corner meets the first mirror face. -/
  yc : c ∈ faces v Y
  /-- The third corner meets the second mirror face. -/
  zd : d ∈ faces v Z

/-- The perpendicular foot on the opposite edge belongs to that edge's face locus. -/
theorem oppositeFoot_mem_complement {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b : Face} (X : Point) :
    oppositeFoot v a b X ∈ edgeLine v ({a, b} : Finset Face)ᶜ := by
  intro l hl
  have hla : l ≠ a := by
    intro he
    subst a
    exact (Finset.mem_compl.mp hl) (Finset.mem_insert_self _ _)
  have hlb : l ≠ b := by
    intro he
    subst b
    exact (Finset.mem_compl.mp hl) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [oppositeFoot, bary_add_smul_eq_of_inner_zero v l
    (grad_inner_vertex_sub hv hlb hla), bary_vertex v hv, if_neg hla]

/-- A triangle with one corner on the edge of the faces `a` and `b` and the other two corners on the faces `c` and `d` has perimeter at least `2 sin θ · w`, where `θ` is the dihedral angle of `c` and `d` and `w` is the distance of the two opposite edge lines. -/
theorem markedTriangle_perimeter_lower_bound {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} {X Y Z : Point} (t : MarkedTriangle v a b c d X Y Z) :
    2 * Real.sin (dihedral v c d) * pairWidth v a b ≤ trianglePerimeter (X, Y, Z) := by
  have hXmem : X ∈ edgeLine v ({a, b} : Finset Face) := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact mem_faces.mp t.xa
    · exact mem_faces.mp t.xb
  let F := oppositeFoot v a b X
  have hFmem : F ∈ edgeLine v ({a, b} : Finset Face)ᶜ := oppositeFoot_mem_complement hv X
  have hpw : pairWidth v a b ≤ dist X F :=
    (pairWidth_isLeast v hv a b t.four.ab).2 ⟨X, hXmem, F, hFmem, rfl⟩
  have hpw' : pairWidth v a b ≤ ‖transverse (v b - v a) (X - v a)‖ := by
    rw [← dist_oppositeFoot v a b X]
    exact hpw
  have hsin : 0 ≤ Real.sin (dihedral v c d) := (sin_dihedral_pos v hv c d t.four.cd).le
  have hmul : 2 * Real.sin (dihedral v c d) * pairWidth v a b ≤
      2 * Real.sin (dihedral v c d) * ‖transverse (v b - v a) (X - v a)‖ := by
    exact mul_le_mul_of_nonneg_left hpw' (mul_nonneg (by norm_num) hsin)
  rw [← dist_faceMirror_sub_eq hv t.four X] at hmul
  have hY : faceMirror v c Y = Y := faceMirror_eq_self_of_mem_faces v c t.yc
  have hZ : faceMirror v d Z = Z := faceMirror_eq_self_of_mem_faces v d t.zd
  have hXY : dist (faceMirror v c X) Y = dist X Y := by
    have h := dist_faceMirror hv c X Y
    rw [hY] at h
    exact h
  have hZX : dist Z (faceMirror v d X) = dist Z X := by
    have h := dist_faceMirror hv d Z X
    rw [hZ] at h
    exact h
  have hchain : dist (faceMirror v c X) (faceMirror v d X) ≤
      dist (faceMirror v c X) Y + dist Y Z + dist Z (faceMirror v d X) := by
    have h₁ := dist_triangle (faceMirror v c X) Y (faceMirror v d X)
    have h₂ := dist_triangle Y Z (faceMirror v d X)
    linarith
  rw [hXY, hZX] at hchain
  exact hmul.trans (hchain.trans_eq (by rfl))

/-- A vertex belongs to the closed solid. -/
theorem inside_vertex {v : Face → Point} (hv : AffineIndependent ℝ v) (a : Face) : Inside v (v a) := by
  intro i
  rw [bary_vertex v hv]
  split_ifs <;> norm_num

/-- A feasible triangle bounds the first active length by its perimeter. -/
theorem firstActive_le_of_feasibleTriangle {v : Face → Point} (hv : AffineIndependent ℝ v)
    {t : Triple} (ht : FeasibleTriangle v t) (r : ℝ) (hr : trianglePerimeter t ≤ r) :
    firstActive v ≤ (r : WithTop ℝ) := by
  obtain ⟨m, hm, he, hmin⟩ := exists_firstActive_minimizer hv ⟨t, ht⟩
  rw [he]
  apply WithTop.coe_le_coe.mpr
  exact (hmin t ht).trans hr

/-- An active contact at the apex and the normalized altitude foot give a
feasible triangle of perimeter two. -/
theorem exists_altitude_triangle_of_active {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hh : altitude v 0 = 1) (hw : 1 ≤ width v) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hact : ActiveEdge v j.succ k.succ) :
    ∃ t : Triple, FeasibleTriangle v t ∧ trianglePerimeter t = 2 := by
  let Z := v 0 + altitudeBaseNormal v
  have hXj : j.succ ∈ faces v (v 0) := mem_faces_vertex_of_ne hv (Fin.succ_ne_zero j)
  have hXk : k.succ ∈ faces v (v 0) := mem_faces_vertex_of_ne hv (Fin.succ_ne_zero k)
  have hYi : i.succ ∈ faces v (v 0) := mem_faces_vertex_of_ne hv (Fin.succ_ne_zero i)
  have hZ0 : (0 : Face) ∈ faces v Z := by
    apply mem_faces.mpr
    rw [bary_zero_vadd_altitudeBaseNormal hv, real_inner_self_eq_norm_sq,
      norm_altitudeBaseNormal hh]
    norm_num
  have hfour : Four j.succ k.succ i.succ 0 :=
    ⟨by simpa using hjk, by simpa using (Ne.symm hij), Fin.succ_ne_zero j,
      by simpa using (Ne.symm hik), Fin.succ_ne_zero k, Fin.succ_ne_zero i⟩
  have ht : FeasibleTriangle v (v 0, v 0, Z) := feasible_of_faces hfour _ _ _ hact
    (inside_vertex hv _) (inside_vertex hv _) (inside_altitudeBaseNormal hv hh hw)
    hXj hXk hYi hZ0
  refine ⟨(v 0, v 0, Z), ht, ?_⟩
  simp only [trianglePerimeter, dist_self, zero_add, dist_comm]
  have hd : dist (v 0) Z = 1 := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_altitudeBaseNormal hh]
  rw [hd]
  norm_num

/-- Two open opposite contacts of unit distance give a perimeter-two triangle. -/
theorem exists_triangle_of_unit_opposite_contact {v : Face → Point} (_hv : AffineIndependent ℝ v)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (P Y : Point) (hP : Inside v P) (hY : Inside v Y) (hd : dist P Y = 1)
    (hPj : j.succ ∈ faces v P) (hPk : k.succ ∈ faces v P)
    (hY0 : (0 : Face) ∈ faces v Y) (hYi : i.succ ∈ faces v Y)
    (hact : ActiveEdge v 0 i.succ) :
    ∃ t : Triple, FeasibleTriangle v t ∧ trianglePerimeter t = 2 := by
  have hfour : Four 0 i.succ j.succ k.succ :=
    ⟨Fin.succ_ne_zero i |>.symm, Fin.succ_ne_zero j |>.symm, Fin.succ_ne_zero k |>.symm,
      by simpa using hij, by simpa using hik, by simpa using hjk⟩
  have ht : FeasibleTriangle v (Y, P, P) := feasible_of_faces hfour _ _ _ hact hY hP hP
    hY0 hYi hPj hPk
  refine ⟨(Y, P, P), ht, ?_⟩
  simp only [trianglePerimeter, dist_self, add_zero, dist_comm]
  rw [hd]
  norm_num

end HearingTetrahedra.FirstActive
