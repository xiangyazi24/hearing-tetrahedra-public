import HearingTetrahedra.FirstActive.TwoMirror
import HearingTetrahedra.WedgeBounds.CrossSection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import HearingTetrahedra.FourFacePaths.Width
import HearingTetrahedra.WedgeBounds.Labeled
import Mathlib.Tactic.Module

/-!
# Reflection and common-foot geometry for the two-mirror contact

The affine reflections in the two open mirror planes straighten the broken path into an ordered
segment.  The separation of the two reflected first contacts equals twice the sine of the
opposite dihedral angle times the distance to the opposite edge line.  The triangle inequality
gives a lower bound touching the perimeter at the minimizing contact, and first variation then
identifies the contact as the unique common perpendicular foot of the two opposite edge lines.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram WedgeBounds
open InnerProductGeometry
open scoped RealInnerProductSpace Topology
open NormedSpace Filter

/-- A barycentric gradient is nonzero on a nondegenerate tetrahedron. -/
theorem grad_ne_zero {v : Face → Point} (hv : AffineIndependent ℝ v) (i : Face) :
    grad v i ≠ 0 := by
  rw [grad]
  exact smul_ne_zero (inv_ne_zero (signedContent_ne_zero v hv))
    (normal_ne_zero v hv i)

/-- A vertex lies in every face except its own. -/
theorem mem_faces_vertex_of_ne {v : Face → Point} (hv : AffineIndependent ℝ v)
    {i a : Face} (hia : i ≠ a) : i ∈ faces v (v a) := by
  rw [mem_faces, bary_vertex v hv, if_neg hia]

/-- A face normal is orthogonal to an edge direction missing its face. -/
theorem normal_inner_vertex_sub_zero {v : Face → Point} {i j k : Face}
    (hij : i ≠ j) (hik : i ≠ k) :
    ⟪normal v i, v j - v k⟫ = 0 := by
  rw [normal_inner_sub, if_neg hij, if_neg hik, sub_self]

/-- The normal pairing of a displacement from a point of a face gives its
barycentric coordinate. -/
theorem bary_normal_relation {v : Face → Point} (hv : AffineIndependent ℝ v)
    {i : Face} {p x : Point} (hp : bary v i p = 0) :
    ⟪normal v i, x - p⟫ = signedContent v * bary v i x := by
  have h := bary_sub v i x p
  rw [hp, sub_zero, grad, real_inner_smul_left] at h
  have hsc := signedContent_ne_zero v hv
  calc
    ⟪normal v i, x - p⟫ =
        (signedContent v * (signedContent v)⁻¹) * ⟪normal v i, x - p⟫ := by
      rw [mul_inv_cancel₀ hsc, one_mul]
    _ = signedContent v * ((signedContent v)⁻¹ * ⟪normal v i, x - p⟫) := by ring
    _ = signedContent v * bary v i x := by rw [← h]

/-- Reflection of a point in the affine plane of face `i`. -/
def faceMirror (v : Face → Point) (i : Face) (x : Point) : Point :=
  x - (2 * bary v i x / ‖grad v i‖ ^ 2) • grad v i

/-- Effect of a face reflection on any barycentric coordinate. -/
theorem bary_faceMirror_eq (v : Face → Point) (i j : Face) (x : Point) :
    bary v i (faceMirror v j x) =
      bary v i x -
        (2 * bary v j x / ‖grad v j‖ ^ 2) * ⟪grad v i, grad v j⟫ := by
  have h := bary_sub v i (faceMirror v j x) x
  have hvec : faceMirror v j x - x =
      (-(2 * bary v j x / ‖grad v j‖ ^ 2)) • grad v j := by
    have h1 : x - (2 * bary v j x / ‖grad v j‖ ^ 2) • grad v j - x =
        -((2 * bary v j x / ‖grad v j‖ ^ 2) • grad v j) := by abel
    dsimp only [faceMirror]
    rw [h1, neg_smul]
  rw [hvec, real_inner_smul_right] at h
  linarith

/-- Reflection in a face reverses its own barycentric coordinate. -/
theorem bary_faceMirror_self {v : Face → Point} (hv : AffineIndependent ℝ v)
    (i : Face) (x : Point) :
    bary v i (faceMirror v i x) = - bary v i x := by
  rw [bary_faceMirror_eq v i i x, real_inner_self_eq_norm_sq]
  have hg : ‖grad v i‖ ≠ 0 := norm_ne_zero_iff.mpr (grad_ne_zero hv i)
  have hg2 : ‖grad v i‖ ^ 2 ≠ 0 := pow_ne_zero 2 hg
  field_simp [hg, hg2]
  ring

/-- A face reflection fixes its own face plane. -/
theorem faceMirror_eq_self_of_mem_faces (v : Face → Point) (i : Face) {x : Point}
    (hx : i ∈ faces v x) : faceMirror v i x = x := by
  rw [faceMirror, mem_faces.mp hx]
  simp

/-- Reflection in the plane of face `i` about any point of that plane. -/
theorem faceMirror_eq_about {v : Face → Point} (hv : AffineIndependent ℝ v)
    (i : Face) {p : Point} (x : Point) (hp : bary v i p = 0) :
    faceMirror v i x = p + mirror (normalize (normal v i)) (x - p) := by
  let N := normal v i
  let n := normalize N
  let c := signedContent v
  let bc := bary v i x
  have hN : N ≠ 0 := normal_ne_zero v hv i
  have hNnorm : ‖N‖ ≠ 0 := norm_ne_zero_iff.mpr hN
  have hsc : c ≠ 0 := signedContent_ne_zero v hv
  have hinner : ⟪N, x - p⟫ = c * bc := bary_normal_relation hv hp
  have hA : ⟪n, x - p⟫ = c * bc / ‖N‖ := by
    dsimp only [n]
    rw [NormedSpace.normalize, real_inner_smul_left, hinner]
    field_simp [hNnorm]
  have hnormgrad : ‖grad v i‖ ^ 2 = (c⁻¹) ^ 2 * ‖N‖ ^ 2 := by
    rw [grad, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hvec : (2 * ⟪n, x - p⟫) • n =
      (2 * bc / ‖grad v i‖ ^ 2) • grad v i := by
    rw [hA, hnormgrad]
    dsimp only [n]
    rw [NormedSpace.normalize, grad]
    simp only [smul_smul]
    dsimp only [c]
    congr 1
    field_simp [hNnorm, signedContent_ne_zero v hv]
  calc
    faceMirror v i x = x - (2 * bc / ‖grad v i‖ ^ 2) • grad v i := rfl
    _ = x - (2 * ⟪n, x - p⟫) • n := by rw [hvec]
    _ = p + mirror n (x - p) := by
      rw [mirror_apply]
      abel

/-- Reflection in face `i` based at a vertex outside that face. -/
theorem faceMirror_eq_affine {v : Face → Point} (hv : AffineIndependent ℝ v)
    {i a : Face} (hia : i ≠ a) (x : Point) :
    faceMirror v i x = v a + mirror (normalize (normal v i)) (x - v a) := by
  exact faceMirror_eq_about hv i x (by rw [bary_vertex v hv, if_neg hia])

/-- A linear reflection in a unit normal is involutive. -/
theorem mirror_mirror {n : Point} (hn : ‖n‖ = 1) (x : Point) : mirror n (mirror n x) = x := by
  have hnn : ⟪n, n⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  rw [mirror_apply, mirror_apply]
  have hinner : ⟪n, x - (2 * ⟪n, x⟫) • n⟫ = -⟪n, x⟫ := by
    rw [inner_sub_right, real_inner_smul_right, hnn]
    ring
  rw [hinner]
  have hsc : (2 : ℝ) * (-⟪n, x⟫) = -(2 * ⟪n, x⟫) := by ring
  rw [hsc, neg_smul]
  abel

/-- Reflection commutes with normalization of its argument. -/
theorem mirror_normalize {n : Point} (hn : ‖n‖ = 1) (x : Point) :
    mirror n (normalize x) = normalize (mirror n x) := by
  rw [NormedSpace.normalize, map_smul, NormedSpace.normalize, norm_mirror hn x]

/-- A face reflection is an isometry. -/
theorem dist_faceMirror {v : Face → Point} (hv : AffineIndependent ℝ v)
    (i : Face) (x y : Point) :
    dist (faceMirror v i x) (faceMirror v i y) = dist x y := by
  obtain ⟨a, hia⟩ := exists_ne i
  rw [faceMirror_eq_affine hv hia.symm x, faceMirror_eq_affine hv hia.symm y]
  let n := normalize (normal v i)
  have hn : ‖n‖ = 1 := norm_normalize (normal_ne_zero v hv i)
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : (v a + mirror n (x - v a)) - (v a + mirror n (y - v a)) =
      mirror n (x - y) := by
    rw [show (v a + mirror n (x - v a)) - (v a + mirror n (y - v a)) =
        mirror n (x - v a) - mirror n (y - v a) by abel]
    rw [← map_sub]
    congr 1
    abel
  rw [hdiff, norm_mirror hn]

/-- Applying a unit mirror to a specular law gives the reflected incoming leg. -/
theorem mirror_eq_smul_of_specular {n a b : Point} (hn : ‖n‖ = 1)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hlaw : normalize a = mirror n (normalize b)) :
    mirror n a = (‖a‖ / ‖b‖) • b := by
  have h1 : mirror n (normalize a) = normalize b := by
    have := congrArg (mirror n) hlaw
    rw [mirror_mirror hn (normalize b)] at this
    exact this
  have hnorm : normalize (mirror n a) = normalize b := by
    rw [← mirror_normalize hn a]
    exact h1
  have hb_eq := eq_smul_of_normalize_eq hnorm
  rw [norm_mirror hn a] at hb_eq
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hcoef : (‖a‖ / ‖b‖) * (‖b‖ / ‖a‖) = 1 := by
    field_simp [hna, hnb]
  calc
    mirror n a = (1 : ℝ) • mirror n a := (one_smul _ _).symm
    _ = ((‖a‖ / ‖b‖) * (‖b‖ / ‖a‖)) • mirror n a := by rw [hcoef]
    _ = (‖a‖ / ‖b‖) • ((‖b‖ / ‖a‖) • mirror n a) := by rw [smul_smul]
    _ = (‖a‖ / ‖b‖) • b := by rw [← hb_eq]

variable {a b c d : Face} {X Y Z : Point}

/-- Unfolding the specular contact at the second corner across the first mirror. -/
theorem faceMirror_X_at_Y {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z)
    (hmin : ∀ q : Triple, FeasibleTriangle v q →
      trianglePerimeter (X, Y, Z) ≤ trianglePerimeter q) :
    faceMirror v c X = Y + (dist X Y / dist Y Z) • (Y - Z) := by
  let n := normalize (normal v c)
  have hn : ‖n‖ = 1 := norm_normalize (normal_ne_zero v hv c)
  have hlaw := specular_at_Y hv cfg hmin
  have ha : Y - X ≠ 0 := sub_ne_zero.mpr cfg.X_ne_Y.symm
  have hb : Z - Y ≠ 0 := sub_ne_zero.mpr cfg.Y_ne_Z.symm
  have hm := mirror_eq_smul_of_specular hn ha hb hlaw
  have hface : faceMirror v c X = Y + mirror n (X - Y) := by
    rw [faceMirror_eq_about hv c X (mem_faces.mp cfg.yc)]
  rw [hface]
  have hneg : mirror n (X - Y) = - mirror n (Y - X) := by
    rw [show X - Y = -(Y - X) by abel, map_neg]
  rw [hneg, hm]
  have h1 : ‖Y - X‖ = dist X Y := by rw [dist_eq_norm, norm_sub_rev]
  have h2 : ‖Z - Y‖ = dist Y Z := by rw [dist_eq_norm, norm_sub_rev]
  rw [h1, h2]
  rw [show -((dist X Y / dist Y Z) • (Z - Y)) =
      (dist X Y / dist Y Z) • (Y - Z) by
    rw [← smul_neg, show -(Z - Y) = Y - Z by abel]]

/-- Unfolding the specular contact at the third corner across the second mirror. -/
theorem faceMirror_X_at_Z {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z)
    (hmin : ∀ q : Triple, FeasibleTriangle v q →
      trianglePerimeter (X, Y, Z) ≤ trianglePerimeter q) :
    faceMirror v d X = Z + (dist X Z / dist Y Z) • (Z - Y) := by
  let n := normalize (normal v d)
  have hn : ‖n‖ = 1 := norm_normalize (normal_ne_zero v hv d)
  have hlaw := specular_at_Z hv cfg hmin
  have ha : Z - Y ≠ 0 := sub_ne_zero.mpr cfg.Y_ne_Z.symm
  have hb : X - Z ≠ 0 := sub_ne_zero.mpr cfg.X_ne_Z
  have hm := mirror_eq_smul_of_specular hn ha hb hlaw
  have hface : faceMirror v d X = Z + mirror n (X - Z) := by
    rw [faceMirror_eq_about hv d X (mem_faces.mp cfg.zd)]
  have hmM : mirror n (X - Z) = (‖X - Z‖ / ‖Z - Y‖) • (Z - Y) := by
    have h1 := congrArg (mirror n) hm
    rw [mirror_mirror hn (Z - Y), map_smul] at h1
    let c0 := ‖Z - Y‖ / ‖X - Z‖
    have hc0 : c0 ≠ 0 :=
      div_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)
    calc
      mirror n (X - Z) = c0⁻¹ • (c0 • mirror n (X - Z)) := by
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = c0⁻¹ • (Z - Y) := by rw [← h1]
      _ = (‖X - Z‖ / ‖Z - Y‖) • (Z - Y) := by
        congr 1
        dsimp only [c0]
        field_simp [(norm_ne_zero_iff.mpr ha), (norm_ne_zero_iff.mpr hb)]
  rw [hface, hmM]
  have h1 : ‖Z - Y‖ = dist Y Z := by rw [dist_eq_norm, norm_sub_rev]
  have h2 : ‖X - Z‖ = dist X Z := by rw [dist_eq_norm]
  rw [h1, h2]

/-- The ordered development of the two mirrored contacts. -/
theorem two_mirror_development {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z)
    (hmin : ∀ q : Triple, FeasibleTriangle v q →
      trianglePerimeter (X, Y, Z) ≤ trianglePerimeter q) :
    faceMirror v c X = Y + (dist X Y / dist Y Z) • (Y - Z) ∧
      faceMirror v d X = Z + (dist X Z / dist Y Z) • (Z - Y) ∧
      dist (faceMirror v c X) (faceMirror v d X) = trianglePerimeter (X, Y, Z) := by
  have hYc := faceMirror_X_at_Y hv cfg hmin
  have hZd := faceMirror_X_at_Z hv cfg hmin
  refine ⟨hYc, hZd, ?_⟩
  have hdpos : 0 < dist Y Z := dist_pos.mpr cfg.Y_ne_Z
  let α := dist X Y / dist Y Z
  let β := dist X Z / dist Y Z
  have hα : 0 < α := div_pos (dist_pos.mpr cfg.X_ne_Y) hdpos
  have hβ : 0 < β := div_pos (dist_pos.mpr cfg.X_ne_Z) hdpos
  have hBA : faceMirror v d X - faceMirror v c X = (1 + α + β) • (Z - Y) := by
    rw [hZd, hYc]
    dsimp only [α, β]
    module
  have hnorm : dist (faceMirror v c X) (faceMirror v d X) = (1 + α + β) * dist Y Z := by
    rw [dist_eq_norm, show faceMirror v c X - faceMirror v d X =
      -((1 + α + β) • (Z - Y)) by rw [← hBA]; abel, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hYZ : ‖Z - Y‖ = dist Y Z := by rw [dist_eq_norm, norm_sub_rev]
    rw [hYZ]
  have htri : trianglePerimeter (X, Y, Z) = (1 + α + β) * dist Y Z := by
    have hdne : dist Y Z ≠ 0 := ne_of_gt hdpos
    dsimp only [trianglePerimeter, α, β]
    rw [add_mul, add_mul, one_mul, div_mul_cancel₀ _ hdne,
      div_mul_cancel₀ _ hdne, dist_comm Z X]
    ring
  rw [hnorm, htri]

/-- Separation of the two reflected contacts in terms of the opposite edge line. -/
theorem dist_faceMirror_sub_eq {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} (f : Four a b c d) (x : Point) :
    dist (faceMirror v c x) (faceMirror v d x) =
      2 * Real.sin (dihedral v c d) *
        ‖transverse (v b - v a) (x - v a)‖ := by
  let e := v b - v a
  let nc := normalize (normal v c)
  let nd := normalize (normal v d)
  have hn : ‖nc‖ = 1 := norm_normalize (normal_ne_zero v hv c)
  have hm : ‖nd‖ = 1 := norm_normalize (normal_ne_zero v hv d)
  have he : e ≠ 0 := by
    dsimp only [e]
    rw [sub_ne_zero]
    exact (hv.injective.ne f.ab).symm
  have hnce : ⟪nc, e⟫ = 0 := by
    dsimp only [nc, e]
    rw [NormedSpace.normalize, real_inner_smul_left,
      normal_inner_vertex_sub_zero f.bc.symm f.ac.symm, mul_zero]
  have hnde : ⟪nd, e⟫ = 0 := by
    dsimp only [nd, e]
    rw [NormedSpace.normalize, real_inner_smul_left,
      normal_inner_vertex_sub_zero f.bd.symm f.ad.symm, mul_zero]
  have hc : faceMirror v c x = v a + mirror nc (x - v a) := by
    dsimp only [nc]
    exact faceMirror_eq_affine hv f.ac.symm x
  have hd : faceMirror v d x = v a + mirror nd (x - v a) := by
    dsimp only [nd]
    exact faceMirror_eq_affine hv f.ad.symm x
  have hdist := mirror_displacement (n := nc) (m := nd) (u := e) (x - v a)
    hn hm he hnce hnde
  rw [dist_eq_norm, hc, hd]
  have hdiff : (v a + mirror nc (x - v a)) - (v a + mirror nd (x - v a)) =
      mirror nc (x - v a) - mirror nd (x - v a) := by
    abel
  rw [hdiff, hdist]
  have hsin : Real.sin (Real.pi - angle nc nd) = Real.sin (dihedral v c d) := by
    dsimp only [nc, nd]
    unfold dihedral
    rw [angle_normalize_left, angle_normalize_right]
  have hpos : 0 < Real.sin (dihedral v c d) := sin_dihedral_pos v hv c d f.cd
  rw [hsin, abs_of_pos hpos]
  ring

/-- The foot of the perpendicular from `X` to the opposite edge line. -/
def oppositeFoot (v : Face → Point) (a b : Face) (X : Point) : Point :=
  v a + axial (v b - v a) (X - v a) • (v b - v a)

/-- The distance from `X` to its foot on the opposite edge line. -/
theorem dist_oppositeFoot (v : Face → Point) (a b : Face) (X : Point) :
    dist X (oppositeFoot v a b X) =
      ‖transverse (v b - v a) (X - v a)‖ := by
  rw [dist_eq_norm]
  have h : X - oppositeFoot v a b X =
      transverse (v b - v a) (X - v a) := by
    dsimp only [oppositeFoot]
    rw [transverse_apply]
    abel
  rw [h]

/-- The triangle inequality gives the two-mirror perimeter lower bound. -/
theorem perimeter_lower_bound {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z) (P : Point) :
    2 * Real.sin (dihedral v c d) *
        ‖transverse (v b - v a) (P - v a)‖ ≤
      trianglePerimeter (P, Y, Z) := by
  have hdist := dist_faceMirror_sub_eq hv cfg.four P
  have hY : faceMirror v c Y = Y :=
    faceMirror_eq_self_of_mem_faces v c cfg.yc
  have hZ : faceMirror v d Z = Z :=
    faceMirror_eq_self_of_mem_faces v d cfg.zd
  have hPY : dist (faceMirror v c P) Y = dist P Y := by
    have h := dist_faceMirror hv c P Y
    rw [hY] at h
    exact h
  have hZP : dist Z (faceMirror v d P) = dist Z P := by
    have h := dist_faceMirror hv d Z P
    rw [hZ] at h
    exact h
  have htri : dist (faceMirror v c P) (faceMirror v d P) ≤
      dist (faceMirror v c P) Y + dist Y Z + dist Z (faceMirror v d P) := by
    have h1 := dist_triangle (faceMirror v c P) Y (faceMirror v d P)
    have h2 := dist_triangle Y Z (faceMirror v d P)
    linarith
  rw [hPY, hZP] at htri
  dsimp only [trianglePerimeter]
  linarith

/-- Equality in the lower bound holds at the minimizing first contact. -/
theorem perimeter_eq_lower_bound_X {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z)
    (hmin : ∀ q : Triple, FeasibleTriangle v q →
      trianglePerimeter (X, Y, Z) ≤ trianglePerimeter q) :
    trianglePerimeter (X, Y, Z) =
      2 * Real.sin (dihedral v c d) *
        ‖transverse (v b - v a) (X - v a)‖ := by
  have hdev := (two_mirror_development hv cfg hmin).2.2
  have hdist := dist_faceMirror_sub_eq hv cfg.four X
  rw [hdev] at hdist
  exact hdist

/-- A pair of positive multiples of two nonparallel rays is nonzero. -/
theorem pos_combination_ne_zero {x y : Point} {a b : ℝ}
    (_hx : x ≠ 0) (hy : ∀ c : ℝ, y ≠ c • x) (_ha : 0 < a) (hb : 0 < b) :
    a • x + b • y ≠ 0 := by
  intro h
  have hlin : b • y = (-a) • x := by
    have hcomm : b • y + a • x = 0 := by rw [add_comm]; exact h
    have h' : b • y = -(a • x) := eq_neg_of_add_eq_zero_left hcomm
    simpa [neg_smul] using h'
  have hb0 : b ≠ 0 := ne_of_gt hb
  refine hy (-a / b) ?_
  calc
    y = (b⁻¹ * b) • y := by rw [inv_mul_cancel₀ hb0, one_smul]
    _ = b⁻¹ • (b • y) := by rw [smul_smul]
    _ = b⁻¹ • ((-a) • x) := by rw [hlin]
    _ = (b⁻¹ * (-a)) • x := by rw [smul_smul]
    _ = (-a / b) • x := by
      congr 1
      rw [div_eq_mul_inv]
      ring

/-- A four-label sum expands in the order of the four distinct labels. -/
theorem sum_four_eq {a b c d : Face} (f : Four a b c d) {α : Type*} [AddCommMonoid α]
    (g : Face → α) :
    ∑ i : Face, g i = g a + g b + g c + g d := by
  rcases f with ⟨hab, hac, had, hbc, hbd, hcd⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp_all [Fin.sum_univ_four] <;> abel

/-- A point on the common locus of two faces is a barycentric combination
of the other two vertices. -/
theorem point_eq_two_vertices {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} (f : Four a b c d) {P : Point}
    (ha : a ∈ faces v P) (hb : b ∈ faces v P) :
    P = bary v c P • v c + bary v d P • v d := by
  have hrec := bary_reconstruct hv P
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (bary_sum v P)] at hrec
  rw [sum_four_eq f (fun i => bary v i P • v i), mem_faces.mp ha, mem_faces.mp hb] at hrec
  simp only [zero_smul, add_zero, zero_add] at hrec
  exact hrec.symm

/-- The first contact lies on the active edge line. -/
theorem X_eq_active_edge {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z) :
    X = v c + bary v d X • (v d - v c) := by
  have hX := point_eq_two_vertices hv cfg.four cfg.xa cfg.xb
  have hsum1 : bary v c X + bary v d X = 1 := by
    have hs := bary_sum v X
    rw [sum_four_eq cfg.four (fun i => bary v i X), mem_faces.mp cfg.xa,
      mem_faces.mp cfg.xb] at hs
    linarith
  have hbc : bary v c X = 1 - bary v d X := by linarith
  calc
    X = bary v c X • v c + bary v d X • v d := hX
    _ = (1 - bary v d X) • v c + bary v d X • v d := by rw [hbc]
    _ = v c + bary v d X • (v d - v c) := by module

/-- The projection of the first contact onto the normal section is the
positive combination of the two projected edge directions. -/
theorem transverse_X_eq {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z) :
    transverse (v b - v a) (X - v a) =
      bary v c X • transverse (v b - v a) (v c - v a) +
        bary v d X • transverse (v b - v a) (v d - v a) := by
  have hX := point_eq_two_vertices hv cfg.four cfg.xa cfg.xb
  have hsum1 : bary v c X + bary v d X = 1 := by
    have hs := bary_sum v X
    rw [sum_four_eq cfg.four (fun i => bary v i X), mem_faces.mp cfg.xa,
      mem_faces.mp cfg.xb] at hs
    linarith
  have hvec : X - v a =
      bary v c X • (v c - v a) + bary v d X • (v d - v a) := by
    calc
      X - v a = (bary v c X • v c + bary v d X • v d) - v a := by
        conv_lhs => rw [hX]
      _ = (bary v c X • v c + bary v d X • v d) -
            (bary v c X + bary v d X) • v a := by
        rw [hsum1, one_smul]
      _ = bary v c X • (v c - v a) + bary v d X • (v d - v a) := by
        module
  rw [hvec, map_add, map_smul, map_smul]

/-- The first contact has positive distance to the opposite edge line. -/
theorem transverse_X_ne_zero {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z) :
    transverse (v b - v a) (X - v a) ≠ 0 := by
  have hreg : RegularSection (v a) (v b) (v c) (v d) :=
    OppositeEdges.regular cfg.four hv
  have hx : transverse (v b - v a) (v c - v a) ≠ 0 := by
    simpa only [RegularSection, sectionPoint] using hreg.1
  have hy : ∀ t : ℝ,
      transverse (v b - v a) (v d - v a) ≠
        t • transverse (v b - v a) (v c - v a) := by
    intro t
    simpa only [RegularSection, sectionPoint] using hreg.2 t
  rw [transverse_X_eq hv cfg]
  exact pos_combination_ne_zero hx hy cfg.xc cfg.xd

/-- Derivative of the distance to the opposite edge line along a linear motion. -/
theorem hasDerivAt_transverse_norm (e p q u : Point)
    (hR : transverse e (p - q) ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖transverse e (p + t • u - q)‖)
      (⟪transverse e u, transverse e (p - q)⟫ /
        ‖transverse e (p - q)‖) 0 := by
  let R := transverse e (p - q)
  let w := transverse e u
  have hfun : (fun t : ℝ => ‖transverse e (p + t • u - q)‖) =
      fun t : ℝ => dist (R + t • w) 0 := by
    funext t
    rw [dist_zero_right]
    congr 1
    dsimp only [R, w]
    have hvec : p + t • u - q = (p - q) + t • u := by abel
    rw [hvec, map_add, map_smul]
  rw [hfun]
  have hd := hasDerivAt_dist_move (P := R) (Q := (0 : Point)) (u := w) hR
  simpa [R, w] using hd

/-- The derivative comparison with the lower bound gives the stationarity
orthogonality at the first contact. -/
theorem stationarity_distance_eq_zero {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z)
    (hmin : ∀ q : Triple, FeasibleTriangle v q →
      trianglePerimeter (X, Y, Z) ≤ trianglePerimeter q) :
    ⟪v d - v c, transverse (v b - v a) (X - v a)⟫ = 0 := by
  let e := v b - v a
  let u := v d - v c
  let θ := dihedral v c d
  let R := transverse e (X - v a)
  let w := transverse e u
  let dP := ⟪u, X - Y⟫ / ‖X - Y‖ + ⟪u, X - Z⟫ / ‖X - Z‖
  have hper_der : HasDerivAt (fun t : ℝ => trianglePerimeter (X + t • u, Y, Z)) dP 0 :=
    hasDerivAt_perimeter_move_X cfg.X_ne_Y cfg.X_ne_Z
  have hP0 : dP = 0 := by
    dsimp only [dP]
    rw [← inner_normalize_right u (X - Y), ← inner_normalize_right u (X - Z)]
    exact axial_law hv cfg hmin
  have hRne : R ≠ 0 := by
    dsimp only [R, e]
    exact transverse_X_ne_zero hv cfg
  have hLder : HasDerivAt (fun t : ℝ => ‖transverse e (X + t • u - v a)‖)
      (⟪w, R⟫ / ‖R‖) 0 := by
    dsimp only [R, w]
    exact hasDerivAt_transverse_norm e X (v a) u hRne
  let coef := 2 * Real.sin θ
  let G : ℝ → ℝ := fun t =>
    trianglePerimeter (X + t • u, Y, Z) -
      coef * ‖transverse e (X + t • u - v a)‖
  have hLowDer : HasDerivAt
      (fun t : ℝ => coef * ‖transverse e (X + t • u - v a)‖)
      (coef * (⟪w, R⟫ / ‖R‖)) 0 := hLder.const_mul coef
  have hGder : HasDerivAt G (dP - coef * (⟪w, R⟫ / ‖R‖)) 0 := by
    dsimp only [G]
    exact hper_der.sub hLowDer
  have hEqX : trianglePerimeter (X, Y, Z) = coef * ‖R‖ := by
    dsimp only [coef, θ, R, e]
    exact perimeter_eq_lower_bound_X hv cfg hmin
  have hG0 : G 0 = 0 := by
    dsimp only [G]
    have hX0 : X + (0 : ℝ) • u = X := by simp
    rw [hX0, hEqX]
    ring
  have hGnonneg : ∀ t : ℝ, 0 ≤ G t := by
    intro t
    have hlb := perimeter_lower_bound hv cfg (X + t • u)
    dsimp only [G, coef, θ]
    linarith
  have hloc : IsLocalMin G 0 := by
    filter_upwards [Filter.Eventually.of_forall hGnonneg] with t ht
    rw [hG0]
    exact ht
  have hGzero := hloc.hasDerivAt_eq_zero hGder
  have hprod0 : coef * (⟪w, R⟫ / ‖R‖) = 0 := by
    rw [hP0, zero_sub, neg_eq_zero] at hGzero
    exact hGzero
  have hcpos : 0 < coef := by
    dsimp only [coef, θ]
    exact mul_pos (by norm_num) (sin_dihedral_pos v hv c d cfg.four.cd)
  have hdiv0 : ⟪w, R⟫ / ‖R‖ = 0 :=
    (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt hcpos)
  have hw0 : ⟪w, R⟫ = 0 := by
    rcases (div_eq_zero_iff).mp hdiv0 with h | h
    · exact h
    · exact absurd h (norm_ne_zero_iff.mpr hRne)
  have hinner_eq : ⟪w, R⟫ = ⟪u, R⟫ := by
    dsimp only [w, R]
    rw [transverse_apply, inner_sub_left, real_inner_smul_left,
      inner_transverse e (X - v a), mul_zero, sub_zero]
  rw [← hinner_eq]
  exact hw0

/-- The opposite foot has a perpendicular segment to the active edge. -/
theorem oppositeFoot_inner_active {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z)
    (hmin : ∀ q : Triple, FeasibleTriangle v q →
      trianglePerimeter (X, Y, Z) ≤ trianglePerimeter q) :
    ⟪X - oppositeFoot v a b X, v d - v c⟫ = 0 := by
  have hXQ : X - oppositeFoot v a b X =
      transverse (v b - v a) (X - v a) := by
    dsimp only [oppositeFoot]
    rw [transverse_apply]
    abel
  rw [hXQ, real_inner_comm]
  exact stationarity_distance_eq_zero hv cfg hmin

/-- The opposite foot has a perpendicular segment to the opposite edge. -/
theorem oppositeFoot_inner_normal (v : Face → Point) (a b : Face) (X : Point) :
    ⟪X - oppositeFoot v a b X, v b - v a⟫ = 0 := by
  have hXQ : X - oppositeFoot v a b X =
      transverse (v b - v a) (X - v a) := by
    dsimp only [oppositeFoot]
    rw [transverse_apply]
    abel
  rw [hXQ, real_inner_comm]
  exact inner_transverse (v b - v a) (X - v a)

/-- Two common perpendicular segments between the two opposite edge lines coincide. -/
theorem common_foot_unique {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} (f : Four a b c d)
    {X Q X' Q' : Point} {t s t' s' : ℝ}
    (hX : X = v c + t • (v d - v c))
    (hQ : Q = v a + s • (v b - v a))
    (hX' : X' = v c + t' • (v d - v c))
    (hQ' : Q' = v a + s' • (v b - v a))
    (hperp : ⟪X - Q, v d - v c⟫ = 0 ∧ ⟪X - Q, v b - v a⟫ = 0)
    (hperp' : ⟪X' - Q', v d - v c⟫ = 0 ∧ ⟪X' - Q', v b - v a⟫ = 0) :
    X' = X ∧ Q' = Q := by
  let u := v d - v c
  let e := v b - v a
  have hnonpar : transverse e u ≠ 0 := by
    dsimp only [u, e]
    exact OppositeEdges.nonparallel f hv
  have he : e ≠ 0 := by
    dsimp only [e]
    rw [sub_ne_zero]
    exact (hv.injective.ne f.ab).symm
  have hgram := transverse_gram e u
  have hposL : 0 < ‖transverse e u‖ ^ 2 * ‖e‖ ^ 2 := by
    exact mul_pos (pow_pos (norm_pos_iff.mpr hnonpar) 2)
      (pow_pos (norm_pos_iff.mpr he) 2)
  have hD : 0 < ‖u‖ ^ 2 * ‖e‖ ^ 2 - ⟪e, u⟫ ^ 2 := by
    nlinarith [hgram, hposL]
  let W := (X' - Q') - (X - Q)
  have hWu : ⟪W, u⟫ = 0 := by
    dsimp only [W, u]
    rw [inner_sub_left, hperp'.1, hperp.1, sub_self]
  have hWe : ⟪W, e⟫ = 0 := by
    dsimp only [W, e]
    rw [inner_sub_left, hperp'.2, hperp.2, sub_self]
  have hW : W = (t' - t) • u - (s' - s) • e := by
    dsimp only [W, u, e]
    rw [hX', hQ', hX, hQ]
    module
  have h1 : (t' - t) * ‖u‖ ^ 2 - (s' - s) * ⟪e, u⟫ = 0 := by
    have h := hWu
    rw [hW, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h
    exact h
  have h2 : (t' - t) * ⟪e, u⟫ - (s' - s) * ‖e‖ ^ 2 = 0 := by
    have h := hWe
    rw [hW, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h
    rwa [real_inner_comm e u] at h
  have hdt : (t' - t) * (‖u‖ ^ 2 * ‖e‖ ^ 2 - ⟪e, u⟫ ^ 2) = 0 := by
    have hcalc : (t' - t) * (‖u‖ ^ 2 * ‖e‖ ^ 2 - ⟪e, u⟫ ^ 2) =
        ((t' - t) * ‖u‖ ^ 2 - (s' - s) * ⟪e, u⟫) * ‖e‖ ^ 2 -
          ((t' - t) * ⟪e, u⟫ - (s' - s) * ‖e‖ ^ 2) * ⟪e, u⟫ := by
      ring
    rw [hcalc, h1, h2]
    ring
  have hdt0 : t' - t = 0 := (mul_eq_zero.mp hdt).resolve_right (ne_of_gt hD)
  have hds0 : s' - s = 0 := by
    have h2' : (s' - s) * ‖e‖ ^ 2 = 0 := by
      rw [hdt0, zero_mul, zero_sub] at h2
      exact neg_eq_zero.mp h2
    exact (mul_eq_zero.mp h2').resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr he))
  have hteq : t' = t := by linarith
  have hseq : s' = s := by linarith
  constructor
  · rw [hX', hX, hteq]
  · rw [hQ', hQ, hseq]

/-- The stationary foot is the unique common perpendicular foot of the two
opposite edge lines. -/
theorem stationary_foot_eq {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z)
    (hmin : ∀ q : Triple, FeasibleTriangle v q →
      trianglePerimeter (X, Y, Z) ≤ trianglePerimeter q)
    {X' Q' : Point} {t' s' : ℝ}
    (hX' : X' = v c + t' • (v d - v c))
    (hQ' : Q' = v a + s' • (v b - v a))
    (hperp : ⟪X' - Q', v d - v c⟫ = 0 ∧ ⟪X' - Q', v b - v a⟫ = 0) :
    X' = X ∧ Q' = oppositeFoot v a b X := by
  have hX := X_eq_active_edge hv cfg
  have hQ : oppositeFoot v a b X =
      v a + axial (v b - v a) (X - v a) • (v b - v a) := rfl
  exact common_foot_unique hv cfg.four hX hQ hX' hQ'
    ⟨oppositeFoot_inner_active hv cfg hmin, oppositeFoot_inner_normal v a b X⟩ hperp

end HearingTetrahedra.FirstActive
