import HearingTetrahedra.FourFacePaths.VertexExclusion
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The first active length

The first active length is the least perimeter of a triangle whose first corner lies on a
nonimage edge and whose three corners collectively meet every closed face.  Vertices and
collapsed legs are allowed.  The minimum is represented in `WithTop ℝ`, with `⊤` when there is
no such edge.  The chord bound compares it with an arbitrary closed polygon.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram

variable {v : Face → Point}

/-- An angle is an image angle when it is π over a positive integer. -/
def ImageAngle (θ : ℝ) : Prop := ∃ n : ℕ, 0 < n ∧ θ = Real.pi / n

/-- An active edge has two distinct incident faces and a nonimage opening. -/
def ActiveEdge (v : Face → Point) (i j : Face) : Prop :=
  i ≠ j ∧ ¬ ImageAngle (dihedral v i j)

/-- Every face label appears in a four-label scheme with pairwise distinct entries. -/
theorem four_label_cases {a b c d : Face} (h : Four a b c d) (i : Face) :
    i = a ∨ i = b ∨ i = c ∨ i = d := by
  rcases h with ⟨hab, hac, had, hbc, hbd, hcd⟩
  fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp_all

/-- The first corner lies on an active edge, with its two incident faces recorded. -/
def ActiveContact (v : Face → Point) (x : Point) : Prop :=
  ∃ i j : Face, ActiveEdge v i j ∧ i ∈ faces v x ∧ j ∈ faces v x

/-- A point of a product is on the interior of a flight or is a free contact. -/
abbrev Triple := Point × Point × Point

/-- The perimeter of a closed triangle, including any collapsed legs. -/
def trianglePerimeter (t : Triple) : ℝ :=
  dist t.1 t.2.1 + dist t.2.1 t.2.2 + dist t.2.2 t.1

/-- Feasible triangles: the active mark is the first projection,
all three points lie in the solid, and every face contains a corner. -/
def FeasibleTriangle (v : Face → Point) (t : Triple) : Prop :=
  Inside v t.1 ∧ Inside v t.2.1 ∧ Inside v t.2.2 ∧
    ActiveContact v t.1 ∧ ∀ i : Face,
      i ∈ faces v t.1 ∨ i ∈ faces v t.2.1 ∨ i ∈ faces v t.2.2

/-- The first active time, extended by infinity when no active edge exists. -/
def firstActive (v : Face → Point) : WithTop ℝ := by
  classical
  exact if {t | FeasibleTriangle v t}.Nonempty then
    (sInf (trianglePerimeter '' {t | FeasibleTriangle v t}) : ℝ) else ⊤

/-- A face of a closed nondegenerate tetrahedron is compact. -/
theorem isCompact_inside_mem_face (hv : AffineIndependent ℝ v) (i : Face) :
    IsCompact {x | Inside v x ∧ i ∈ faces v x} := by
  have he : {x | Inside v x ∧ i ∈ faces v x} =
      ((tetrahedron hv).faceOpposite i).closedInterior := by
    ext x
    exact (mem_closed_face_iff hv i).symm
  rw [he]
  exact Affine.Simplex.isCompact_closedInterior _

/-- The trace of the three corners in the closed solid is compact. -/
private theorem isCompact_inside_triple (hv : AffineIndependent ℝ v) :
    IsCompact {t : Triple | Inside v t.1 ∧ Inside v t.2.1 ∧ Inside v t.2.2} := by
  have hi : IsCompact {x : Point | Inside v x} := by
    rw [show {x : Point | Inside v x} = (tetrahedron hv).closedInterior from
      Set.ext fun _ => inside_iff_mem_simplex hv]
    exact Affine.Simplex.isCompact_closedInterior _
  have he : {t : Triple | Inside v t.1 ∧ Inside v t.2.1 ∧ Inside v t.2.2} =
      {x : Point | Inside v x} ×ˢ ({x : Point | Inside v x} ×ˢ {x : Point | Inside v x}) := by
    ext t
    simp only [Set.mem_prod, Set.mem_ofPred_eq]
  rw [he]
  exact hi.prod (hi.prod hi)

/-- Each closed-face membership at a fixed corner is a closed condition. -/
private theorem closed_face_constraint (hv : AffineIndependent ℝ v) :
    (∀ i : Face, IsClosed {t : Triple | Inside v t.1 ∧ i ∈ faces v t.1}) ∧
    (∀ i : Face, IsClosed {t : Triple | Inside v t.2.1 ∧ i ∈ faces v t.2.1}) ∧
    ∀ i : Face, IsClosed {t : Triple | Inside v t.2.2 ∧ i ∈ faces v t.2.2} := by
  have hc (i : Face) : IsClosed {x : Point | Inside v x ∧ i ∈ faces v x} :=
    (isCompact_inside_mem_face hv i).isClosed
  exact ⟨fun i => (hc i).preimage continuous_fst,
    fun i => (hc i).preimage (continuous_fst.comp continuous_snd),
    fun i => (hc i).preimage (continuous_snd.comp continuous_snd)⟩

/-- Closed-face coverage of one label by any of the three corners is closed. -/
private theorem closed_face_coverage (hv : AffineIndependent ℝ v) (i : Face) :
    IsClosed {t : Triple |
      (Inside v t.1 ∧ i ∈ faces v t.1) ∨
      (Inside v t.2.1 ∧ i ∈ faces v t.2.1) ∨
      Inside v t.2.2 ∧ i ∈ faces v t.2.2} := by
  obtain ⟨hx, hy, hz⟩ := closed_face_constraint hv
  have he : {t : Triple |
      (Inside v t.1 ∧ i ∈ faces v t.1) ∨
      (Inside v t.2.1 ∧ i ∈ faces v t.2.1) ∨
      Inside v t.2.2 ∧ i ∈ faces v t.2.2} =
      ({t : Triple | Inside v t.1 ∧ i ∈ faces v t.1} ∪
        {t : Triple | Inside v t.2.1 ∧ i ∈ faces v t.2.1}) ∪
        {t : Triple | Inside v t.2.2 ∧ i ∈ faces v t.2.2} := by
    simp only [Set.union_def, Set.mem_ofPred_eq, or_assoc]
  rw [he]
  exact ((hx i).union (hy i)).union (hz i)

/-- Each barycoordinate zero set is closed in ambient Euclidean space. -/
private theorem closed_face_incidence (v : Face → Point) (i : Face) :
    IsClosed {x | i ∈ faces v x} := by
  have hc : Continuous (bary v i) := by
    unfold bary
    fun_prop
  rw [show {x | i ∈ faces v x} = {x | bary v i x = 0} from Set.ext fun _ => mem_faces]
  exact isClosed_eq hc continuous_const

/-- Active contact at the first corner is a finite union of closed conditions. -/
private theorem closed_active_contact (v : Face → Point) :
    IsClosed {t : Triple | ActiveContact v t.1} := by
  classical
  let A : Face × Face → Set Triple := fun ij =>
    if ActiveEdge v ij.1 ij.2 then
      {t | ij.1 ∈ faces v t.1} ∩ {t | ij.2 ∈ faces v t.1} else ∅
  have he : {t : Triple | ActiveContact v t.1} = ⋃ ij, A ij := by
    apply Set.ext
    intro t
    constructor
    · rintro ⟨i, j, hact, hi, hj⟩
      apply Set.mem_iUnion.mpr
      refine ⟨(i, j), ?_⟩
      dsimp only [A]
      rw [if_pos hact]
      exact ⟨hi, hj⟩
    · intro ht
      obtain ⟨⟨i, j⟩, ht⟩ := Set.mem_iUnion.mp ht
      dsimp only [A] at ht
      by_cases hact : ActiveEdge v i j
      · rw [if_pos hact] at ht
        exact ⟨i, j, hact, ht.1, ht.2⟩
      · rw [if_neg hact] at ht
        exact ht.elim
  rw [he]
  apply isClosed_iUnion_of_finite
  intro ij
  dsimp only [A]
  split_ifs with hact
  · exact ((closed_face_incidence v ij.1).preimage continuous_fst).inter
      ((closed_face_incidence v ij.2).preimage continuous_fst)
  · exact isClosed_empty

/-- The set of feasible triangles is compact, including closed faces and vertices. -/
theorem isCompact_feasible (hv : AffineIndependent ℝ v) :
    IsCompact {t : Triple | FeasibleTriangle v t} := by
  let S : Set Triple := {t | Inside v t.1 ∧ Inside v t.2.1 ∧ Inside v t.2.2}
  let C : Face → Set Triple := fun i => {t |
    (Inside v t.1 ∧ i ∈ faces v t.1) ∨
    (Inside v t.2.1 ∧ i ∈ faces v t.2.1) ∨
    Inside v t.2.2 ∧ i ∈ faces v t.2.2}
  let A : Set Triple := {t | ActiveContact v t.1}
  have he : {t : Triple | FeasibleTriangle v t} = (S ∩ ⋂ i, C i) ∩ A := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, FeasibleTriangle]
    constructor
    · rintro ⟨hx, hy, hz, ha, hc⟩
      refine ⟨⟨⟨hx, hy, hz⟩, fun i => ?_⟩, ha⟩
      have h := hc i
      rcases h with h | h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (Or.inl ⟨hy, h⟩)
      · exact Or.inr (Or.inr ⟨hz, h⟩)
    · rintro ⟨⟨⟨hx, hy, hz⟩, hc⟩, ha⟩
      refine ⟨hx, hy, hz, ha, fun i => ?_⟩
      have h : (Inside v t.1 ∧ i ∈ faces v t.1) ∨
          (Inside v t.2.1 ∧ i ∈ faces v t.2.1) ∨
          Inside v t.2.2 ∧ i ∈ faces v t.2.2 := hc i
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  rw [he]
  exact ((isCompact_inside_triple hv).inter_right
    (isClosed_iInter (closed_face_coverage hv))).inter_right (closed_active_contact v)

/-- Perimeter depends continuously on the three contacts. -/
theorem continuous_trianglePerimeter : Continuous trianglePerimeter := by
  exact (((continuous_fst.dist (continuous_fst.comp continuous_snd)).add
    ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd))).add
    ((continuous_snd.comp continuous_snd).dist continuous_fst))

/-- Every admissible triangle has strictly positive perimeter: equality would put
one point of the solid in the zero set of all four barycentric coordinates. -/
theorem trianglePerimeter_pos {v : Face → Point} {t : Triple}
    (ht : FeasibleTriangle v t) : 0 < trianglePerimeter t := by
  rcases ht with ⟨hx, hy, hz, hactive, hall⟩
  have hnonneg : 0 ≤ trianglePerimeter t := by
    dsimp only [trianglePerimeter]
    positivity
  refine hnonneg.lt_of_ne ?_
  intro he
  have hep : trianglePerimeter t = 0 := he.symm
  have hxy : dist t.1 t.2.1 = 0 := by
    have h0 : 0 ≤ dist t.1 t.2.1 := dist_nonneg
    have h₁ : 0 ≤ dist t.2.1 t.2.2 := dist_nonneg
    have h₂ : 0 ≤ dist t.2.2 t.1 := dist_nonneg
    dsimp only [trianglePerimeter] at hep
    linarith
  have hzx : dist t.2.2 t.1 = 0 := by
    have h₀ : 0 ≤ dist t.1 t.2.1 := dist_nonneg
    have h₁ : 0 ≤ dist t.2.1 t.2.2 := dist_nonneg
    have h₂ : 0 ≤ dist t.2.2 t.1 := dist_nonneg
    dsimp only [trianglePerimeter] at hep
    linarith
  have hxyz : t.2.1 = t.1 := (dist_eq_zero.mp hxy).symm
  have hzxt : t.2.2 = t.1 := dist_eq_zero.mp hzx
  have hzero : ∀ i : Face, bary v i t.1 = 0 := by
    intro i
    rcases hall i with hi | hi | hi
    · exact mem_faces.mp hi
    · rw [← hxyz]
      exact mem_faces.mp hi
    · rw [← hzxt]
      exact mem_faces.mp hi
  have hs := bary_sum v t.1
  simp only [hzero, Finset.sum_const_zero] at hs
  exact zero_ne_one hs

/-- On a nonempty active-edge list the minimum is attained, positive, and is
smaller than or equal to every admissible triangle. -/
theorem exists_firstActive_minimizer (hv : AffineIndependent ℝ v)
    (hne : {t : Triple | FeasibleTriangle v t}.Nonempty) :
    ∃ t : Triple, FeasibleTriangle v t ∧
      firstActive v = (trianglePerimeter t : ℝ) ∧
      (∀ s : Triple, FeasibleTriangle v s → trianglePerimeter t ≤ trianglePerimeter s) := by
  obtain ⟨t, ht, hmin⟩ := (isCompact_feasible hv).exists_isMinOn hne
    continuous_trianglePerimeter.continuousOn
  have hle (s : Triple) (hs : FeasibleTriangle v s) : trianglePerimeter t ≤ trianglePerimeter s :=
    hmin hs
  have hba : BddBelow (trianglePerimeter '' {t : Triple | FeasibleTriangle v t}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (trianglePerimeter_pos hs).le
  have heq : sInf (trianglePerimeter '' {t : Triple | FeasibleTriangle v t}) =
      trianglePerimeter t := by
    apply le_antisymm
    · exact csInf_le hba ⟨t, ht, rfl⟩
    · exact le_csInf (hne.image trianglePerimeter) (by
        rintro _ ⟨s, hs, rfl⟩
        exact hle s hs)
  exact ⟨t, ht, by rw [firstActive, if_pos hne, heq], hle⟩

/-- The extended first active length is positive whenever its domain is nonempty. -/
theorem firstActive_pos (hv : AffineIndependent ℝ v)
    (hne : {t : Triple | FeasibleTriangle v t}.Nonempty) : 0 < firstActive v := by
  obtain ⟨t, ht, he, _⟩ := exists_firstActive_minimizer hv hne
  rw [he]
  exact_mod_cast trianglePerimeter_pos ht

/-- An active contact and complementary face contacts can be read from any two
distinct faces incident to that contact. -/
theorem feasible_of_faces {v : Face → Point} {a b c d : Face}
    (habcd : Four a b c d) (x y z : Point) (hact : ActiveEdge v a b)
    (hx : Inside v x) (hy : Inside v y) (hz : Inside v z)
    (hxa : a ∈ faces v x) (hxb : b ∈ faces v x)
    (hyc : c ∈ faces v y) (hzd : d ∈ faces v z) :
    FeasibleTriangle v (x, y, z) := by
  refine ⟨hx, hy, hz, ⟨a, b, hact, hxa, hxb⟩, fun i => ?_⟩
  rcases four_label_cases habcd i with rfl | rfl | rfl | rfl
  · exact Or.inl hxa
  · exact Or.inl hxb
  · exact Or.inr (Or.inl hyc)
  · exact Or.inr (Or.inr hzd)

end HearingTetrahedra.FirstActive
