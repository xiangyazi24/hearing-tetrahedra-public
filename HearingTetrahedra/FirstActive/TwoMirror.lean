import HearingTetrahedra.FirstActive.Homothety
import HearingTetrahedra.WedgeBounds.Labeled
import HearingTetrahedra.WedgeBounds.Mirror
import Mathlib.Analysis.Normed.Module.Normalize
import HearingTetrahedra.TetraGram
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Two-mirror geometry at a contact triangle

A noncollinear minimizer below vertex time meets two opposite open faces at the second and third
corners and an active edge at the first corner.  First variation gives the specular laws at the
two open faces and the axial law along the active edge.  Reflecting those two contacts
straightens the broken path across the opposite edge and identifies the minimum as the common
perpendicular of the two opposite edge lines.  The ordered development also shows that the
dihedral angle at the common foot is acute.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram WedgeBounds
open scoped RealInnerProductSpace Topology
open NormedSpace Filter

/-- The first variation data at a four-face contact with two open mirrors. -/
structure TwoMirrorConfig (v : Face → Point) (a b c d : Face) (X Y Z : Point) : Prop where
  /-- The four labels are distinct. -/
  four : Four a b c d
  /-- The first corner lies on an active edge. -/
  active : ActiveEdge v a b
  /-- The active edge is the intersection of faces `a` and `b`. -/
  xa : a ∈ faces v X
  /-- The active edge is the intersection of faces `a` and `b`. -/
  xb : b ∈ faces v X
  /-- The first corner is in the open part of the active edge. -/
  xc : 0 < bary v c X
  /-- The first corner is in the open part of the active edge. -/
  xd : 0 < bary v d X
  /-- The second corner lies in face `c`. -/
  yc : c ∈ faces v Y
  /-- The second corner is open in its face. -/
  yOpen : ∀ i : Face, i ≠ c → 0 < bary v i Y
  /-- The third corner lies in face `d`. -/
  zd : d ∈ faces v Z
  /-- The third corner is open in its face. -/
  zOpen : ∀ i : Face, i ≠ d → 0 < bary v i Z
  /-- The triangle is nondegenerate. -/
  nondegenerate : Nondegenerate (X, Y, Z)

/-- A two-mirror configuration that minimizes the perimeter among marked triangles. -/
structure TwoMirrorMinimizer (v : Face → Point) (a b c d : Face) (X Y Z : Point) : Prop where
  /-- The contact configuration. -/
  config : TwoMirrorConfig v a b c d X Y Z
  /-- The perimeter is least among all marked feasible triangles. -/
  minimal : ∀ q : Triple, FeasibleTriangle v q →
    trianglePerimeter (X, Y, Z) ≤ trianglePerimeter q

namespace TwoMirrorConfig

variable {v : Face → Point} {a b c d : Face} {X Y Z : Point}

/-- The first corner is distinct from the second corner. -/
theorem X_ne_Y (cfg : TwoMirrorConfig v a b c d X Y Z) : X ≠ Y := by
  intro h
  have hzero : bary v c X = 0 := by
    rw [h]
    exact mem_faces.mp cfg.yc
  linarith [cfg.xc]

/-- The first corner is distinct from the third corner. -/
theorem X_ne_Z (cfg : TwoMirrorConfig v a b c d X Y Z) : X ≠ Z := by
  intro h
  have hzero : bary v d X = 0 := by
    rw [h]
    exact mem_faces.mp cfg.zd
  linarith [cfg.xd]

/-- The second corner is distinct from the third corner. -/
theorem Y_ne_Z (cfg : TwoMirrorConfig v a b c d X Y Z) : Y ≠ Z := by
  intro h
  have hzero : bary v d Y = 0 := by
    rw [h]
    exact mem_faces.mp cfg.zd
  have hpos : 0 < bary v d Y := cfg.yOpen d cfg.four.cd.symm
  linarith

/-- The first corner lies in the closed solid. -/
theorem inside_X (cfg : TwoMirrorConfig v a b c d X Y Z) : Inside v X := by
  intro i
  have hi := four_label_cases cfg.four i
  rcases hi with rfl | rfl | rfl | rfl
  · rw [mem_faces.mp cfg.xa]
  · rw [mem_faces.mp cfg.xb]
  · exact cfg.xc.le
  · exact cfg.xd.le

/-- The second corner lies in the closed solid. -/
theorem inside_Y (cfg : TwoMirrorConfig v a b c d X Y Z) : Inside v Y := by
  intro i
  by_cases h : i = c
  · subst i
    rw [mem_faces.mp cfg.yc]
  · exact (cfg.yOpen i h).le

/-- The third corner lies in the closed solid. -/
theorem inside_Z (cfg : TwoMirrorConfig v a b c d X Y Z) : Inside v Z := by
  intro i
  by_cases h : i = d
  · subst i
    rw [mem_faces.mp cfg.zd]
  · exact (cfg.zOpen i h).le

end TwoMirrorConfig

/-- The inner product with a normalized vector is the quotient by its length. -/
theorem inner_normalize_right (u z : Point) :
    ⟪u, normalize z⟫ = ⟪u, z⟫ / ‖z‖ := by
  rw [NormedSpace.normalize, real_inner_smul_right, div_eq_mul_inv, mul_comm]

/-- A vector affine in the motion parameter has linearly changing barycentric coordinates. -/
theorem bary_add_smul (v : Face → Point) (i : Face) (x u : Point) (ε : ℝ) :
    bary v i (x + ε • u) = bary v i x + ε * ⟪grad v i, u⟫ := by
  have h := bary_sub v i (x + ε • u) x
  rw [add_sub_cancel_left, real_inner_smul_right] at h
  linarith

/-- Barycentric coordinates are unchanged by a tangent displacement. -/
theorem bary_add_smul_eq_of_inner_zero (v : Face → Point) (i : Face) {x u : Point}
    (h : ⟪grad v i, u⟫ = 0) (ε : ℝ) :
    bary v i (x + ε • u) = bary v i x := by
  rw [bary_add_smul v i x u ε, h, mul_zero, add_zero]

/-- A gradient is orthogonal to an edge direction missing its face. -/
theorem grad_inner_vertex_sub {v : Face → Point} (hv : AffineIndependent ℝ v)
    {i j k : Face} (hij : i ≠ j) (hik : i ≠ k) :
    ⟪grad v i, v j - v k⟫ = 0 := by
  have h := bary_sub v i (v j) (v k)
  rw [bary_vertex v hv, bary_vertex v hv, if_neg hij, if_neg hik, sub_self] at h
  exact h.symm

/-- A displacement perpendicular to a face normal is tangent to that face. -/
theorem grad_inner_eq_zero_of_normal_inner_eq_zero (v : Face → Point) (i : Face)
    {u : Point} (h : ⟪normal v i, u⟫ = 0) :
    ⟪grad v i, u⟫ = 0 := by
  rw [grad, real_inner_smul_left, h, mul_zero]

/-- Positivity of a barycentric coordinate persists eventually under linear motion. -/
theorem eventually_bary_pos {v : Face → Point} {x u : Point} (i : Face)
    (h : 0 < bary v i x) :
    ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), 0 < bary v i (x + ε • u) := by
  have hfun : (fun ε : ℝ => bary v i (x + ε • u)) =
      fun ε => bary v i x + ε * ⟪grad v i, u⟫ := by
    funext ε
    exact bary_add_smul v i x u ε
  have hcont : ContinuousAt
      (fun ε : ℝ => bary v i x + ε * ⟪grad v i, u⟫) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hev := (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0).eventually_lt
    hcont (by simpa using h)
  exact hev.mono fun ε hε => by
    simpa [bary_add_smul v i x u ε] using hε

variable {a b c d : Face} {X Y Z : Point}

/-- Moving the first corner along the active edge stays feasible near time zero. -/
theorem eventually_feasible_move_X {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z) :
    ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      FeasibleTriangle v (X + ε • (v d - v c), Y, Z) := by
  have hposc := eventually_bary_pos (v := v) (x := X) (u := v d - v c) c cfg.xc
  have hposd := eventually_bary_pos (v := v) (x := X) (u := v d - v c) d cfg.xd
  have hfa : ⟪grad v a, v d - v c⟫ = 0 :=
    grad_inner_vertex_sub hv cfg.four.ad cfg.four.ac
  have hfb : ⟪grad v b, v d - v c⟫ = 0 :=
    grad_inner_vertex_sub hv cfg.four.bd cfg.four.bc
  filter_upwards [hposc, hposd] with ε hc hd
  have hxa : a ∈ faces v (X + ε • (v d - v c)) := by
    rw [mem_faces, bary_add_smul_eq_of_inner_zero v a hfa ε]
    exact mem_faces.mp cfg.xa
  have hxb : b ∈ faces v (X + ε • (v d - v c)) := by
    rw [mem_faces, bary_add_smul_eq_of_inner_zero v b hfb ε]
    exact mem_faces.mp cfg.xb
  have hbc : bary v c (X + ε • (v d - v c)) = bary v c X + ε * ⟪grad v c, v d - v c⟫ :=
    bary_add_smul v c X (v d - v c) ε
  have hbd : bary v d (X + ε • (v d - v c)) = bary v d X + ε * ⟪grad v d, v d - v c⟫ :=
    bary_add_smul v d X (v d - v c) ε
  refine ⟨?_, cfg.inside_Y, cfg.inside_Z, ⟨a, b, cfg.active, hxa, hxb⟩, ?_⟩
  · intro i
    by_cases hia : i = a
    · subst i
      rw [mem_faces.mp hxa]
    by_cases hib : i = b
    · subst i
      rw [mem_faces.mp hxb]
    have hi := four_label_cases cfg.four i
    rcases hi with rfl | rfl | rfl | rfl
    · exact (hia rfl).elim
    · exact (hib rfl).elim
    · exact hc.le
    · exact hd.le
  · intro i
    have hi := four_label_cases cfg.four i
    rcases hi with rfl | rfl | rfl | rfl
    · exact Or.inl hxa
    · exact Or.inl hxb
    · exact Or.inr (Or.inl cfg.yc)
    · exact Or.inr (Or.inr cfg.zd)

/-- Moving the second corner tangentially to its face stays feasible near time zero. -/
theorem eventually_feasible_move_Y {v : Face → Point} (_hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z) {u : Point}
    (hu : ⟪normal v c, u⟫ = 0) :
    ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), FeasibleTriangle v (X, Y + ε • u, Z) := by
  have hgc : ⟪grad v c, u⟫ = 0 := grad_inner_eq_zero_of_normal_inner_eq_zero v c hu
  have hev : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      ∀ i : Face, i ≠ c → 0 < bary v i (Y + ε • u) := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i = c
    · simp [hi]
    · simpa [hi] using eventually_bary_pos (v := v) (x := Y) (u := u) i (cfg.yOpen i hi)
  filter_upwards [hev] with ε hpos
  have hyc : c ∈ faces v (Y + ε • u) := by
    rw [mem_faces, bary_add_smul_eq_of_inner_zero v c hgc ε]
    exact mem_faces.mp cfg.yc
  refine ⟨cfg.inside_X, ?_, cfg.inside_Z, ⟨a, b, cfg.active, cfg.xa, cfg.xb⟩, ?_⟩
  · intro i
    by_cases hi : i = c
    · subst i
      rw [mem_faces.mp hyc]
    · exact (hpos i hi).le
  · intro i
    have hi := four_label_cases cfg.four i
    rcases hi with rfl | rfl | rfl | rfl
    · exact Or.inl cfg.xa
    · exact Or.inl cfg.xb
    · exact Or.inr (Or.inl hyc)
    · exact Or.inr (Or.inr cfg.zd)

/-- Moving the third corner tangentially to its face stays feasible near time zero. -/
theorem eventually_feasible_move_Z {v : Face → Point} (_hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z) {u : Point}
    (hu : ⟪normal v d, u⟫ = 0) :
    ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), FeasibleTriangle v (X, Y, Z + ε • u) := by
  have hgd : ⟪grad v d, u⟫ = 0 := grad_inner_eq_zero_of_normal_inner_eq_zero v d hu
  have hev : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      ∀ i : Face, i ≠ d → 0 < bary v i (Z + ε • u) := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i = d
    · simp [hi]
    · simpa [hi] using eventually_bary_pos (v := v) (x := Z) (u := u) i (cfg.zOpen i hi)
  filter_upwards [hev] with ε hpos
  have hzd : d ∈ faces v (Z + ε • u) := by
    rw [mem_faces, bary_add_smul_eq_of_inner_zero v d hgd ε]
    exact mem_faces.mp cfg.zd
  refine ⟨cfg.inside_X, cfg.inside_Y, ?_, ⟨a, b, cfg.active, cfg.xa, cfg.xb⟩, ?_⟩
  · intro i
    by_cases hi : i = d
    · subst i
      rw [mem_faces.mp hzd]
    · exact (hpos i hi).le
  · intro i
    have hi := four_label_cases cfg.four i
    rcases hi with rfl | rfl | rfl | rfl
    · exact Or.inl cfg.xa
    · exact Or.inl cfg.xb
    · exact Or.inr (Or.inl cfg.yc)
    · exact Or.inr (Or.inr hzd)

/-- Derivative of the perimeter when the first corner moves. -/
theorem hasDerivAt_perimeter_move_X {X Y Z u : Point} (hXY : X ≠ Y) (hXZ : X ≠ Z) :
    HasDerivAt (fun ε : ℝ => trianglePerimeter (X + ε • u, Y, Z))
      (⟪u, X - Y⟫ / ‖X - Y‖ + ⟪u, X - Z⟫ / ‖X - Z‖) 0 := by
  have h1 := hasDerivAt_dist_move (P := X) (Q := Y) (u := u) hXY
  have h2 := hasDerivAt_dist_move_right (P := X) (Q := Z) (u := u) hXZ
  have hc : HasDerivAt (fun _ : ℝ => dist Y Z) 0 0 := hasDerivAt_const (0 : ℝ) (dist Y Z)
  have h := (h1.add hc).add h2
  have hfun : (((fun ε : ℝ => dist (X + ε • u) Y) + fun _ : ℝ => dist Y Z) +
      fun ε : ℝ => dist Z (X + ε • u)) =
      fun ε : ℝ => trianglePerimeter (X + ε • u, Y, Z) := by
    funext ε
    rfl
  rw [hfun] at h
  simpa using h

/-- Derivative of the perimeter when the second corner moves. -/
theorem hasDerivAt_perimeter_move_Y {X Y Z u : Point} (hYX : Y ≠ X) (hYZ : Y ≠ Z) :
    HasDerivAt (fun ε : ℝ => trianglePerimeter (X, Y + ε • u, Z))
      (⟪u, Y - X⟫ / ‖Y - X‖ + ⟪u, Y - Z⟫ / ‖Y - Z‖) 0 := by
  have h1 := hasDerivAt_dist_move (P := Y) (Q := X) (u := u) hYX
  have h2 := hasDerivAt_dist_move (P := Y) (Q := Z) (u := u) hYZ
  have hc : HasDerivAt (fun _ : ℝ => dist Z X) 0 0 := hasDerivAt_const (0 : ℝ) (dist Z X)
  have h := (h1.add h2).add hc
  have hfun : (((fun ε : ℝ => dist (Y + ε • u) X) +
      fun ε : ℝ => dist (Y + ε • u) Z) + fun _ : ℝ => dist Z X) =
      fun ε : ℝ => trianglePerimeter (X, Y + ε • u, Z) := by
    funext ε
    simp [trianglePerimeter, dist_comm]
  rw [hfun] at h
  simpa using h

/-- Derivative of the perimeter when the third corner moves. -/
theorem hasDerivAt_perimeter_move_Z {X Y Z u : Point} (hZY : Z ≠ Y) (hZX : Z ≠ X) :
    HasDerivAt (fun ε : ℝ => trianglePerimeter (X, Y, Z + ε • u))
      (⟪u, Z - Y⟫ / ‖Z - Y‖ + ⟪u, Z - X⟫ / ‖Z - X‖) 0 := by
  have h1 := hasDerivAt_dist_move_right (P := Z) (Q := Y) (u := u) hZY
  have h2 := hasDerivAt_dist_move (P := Z) (Q := X) (u := u) hZX
  have hc : HasDerivAt (fun _ : ℝ => dist X Y) 0 0 := hasDerivAt_const (0 : ℝ) (dist X Y)
  have h := (hc.add h1).add h2
  have hfun : (((fun _ : ℝ => dist X Y) +
      fun ε : ℝ => dist Y (Z + ε • u)) +
      fun ε : ℝ => dist (Z + ε • u) X) =
      fun ε : ℝ => trianglePerimeter (X, Y, Z + ε • u) := by
    funext ε
    rfl
  rw [hfun] at h
  simpa using h

/-- The axial law at the first corner moving along the active edge. -/
theorem axial_law {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z)
    (hmin : ∀ q : Triple, FeasibleTriangle v q →
      trianglePerimeter (X, Y, Z) ≤ trianglePerimeter q) :
    ⟪v d - v c, normalize (X - Y)⟫ + ⟪v d - v c, normalize (X - Z)⟫ = 0 := by
  let u := v d - v c
  have hder := hasDerivAt_perimeter_move_X (X := X) (Y := Y) (Z := Z) (u := u)
    cfg.X_ne_Y cfg.X_ne_Z
  have hloc : IsLocalMin (fun ε : ℝ => trianglePerimeter (X + ε • u, Y, Z)) 0 := by
    filter_upwards [eventually_feasible_move_X hv cfg] with ε hε
    simpa using hmin (X + ε • u, Y, Z) hε
  have hzero := hloc.hasDerivAt_eq_zero hder
  rw [← inner_normalize_right u (X - Y), ← inner_normalize_right u (X - Z)] at hzero
  exact hzero

/-- A vector orthogonal to every tangent vector of a hyperplane is parallel to its normal. -/
theorem exists_smul_of_inner_eq_zero_of_perp {n W : Point} (_hn : n ≠ 0)
    (h : ∀ u : Point, ⟪n, u⟫ = 0 → ⟪u, W⟫ = 0) :
    ∃ s : ℝ, W = s • n := by
  let u := transverse n W
  have hnu : ⟪n, u⟫ = 0 := inner_transverse n W
  have huW : ⟪u, W⟫ = 0 := h u hnu
  have hdecomp : W = u + axial n W • n := by
    rw [show u = transverse n W from rfl, transverse_apply]
    abel
  have hun : ⟪u, n⟫ = 0 := by
    rw [real_inner_comm]
    exact hnu
  have huu : ⟪u, u⟫ = 0 := by
    rw [hdecomp, inner_add_right, real_inner_smul_right, hun, mul_zero, add_zero] at huW
    exact huW
  have hu0 : u = 0 := by
    apply (norm_eq_zero).mp
    have hsq : ‖u‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      exact huu
    nlinarith [norm_nonneg u]
  refine ⟨axial n W, ?_⟩
  calc
    W = u + axial n W • n := hdecomp
    _ = 0 + axial n W • n := by rw [hu0]
    _ = axial n W • n := by rw [zero_add]

/-- Two unit vectors with unit difference parallel to a unit normal are mirror images. -/
theorem mirror_of_unit_sub_eq_smul {a b n : Point} {s : ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hn : ‖n‖ = 1)
    (h : a - b = s • n) (hne : a ≠ b) :
    a = mirror n b := by
  have hs : s ≠ 0 := by
    intro hs0
    apply hne
    have h0 : a - b = 0 := by rw [h, hs0, zero_smul]
    exact sub_eq_zero.mp h0
  have ha2 : ⟪a, a⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, ha]
    norm_num
  have hb2 : ⟪b, b⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hb]
    norm_num
  have hn2 : ⟪n, n⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  have haeq' : a = s • n + b := sub_eq_iff_eq_add.mp h
  have haeq : a = b + s • n := by rw [haeq', add_comm]
  have hsq : ⟪b + s • n, b + s • n⟫ = 1 := by
    rw [← haeq, ha2]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hb2, hn2, mul_one] at hsq
  have hzero : s * (s + 2 * ⟪n, b⟫) = 0 := by
    have hcomm : ⟪b, n⟫ = ⟪n, b⟫ := real_inner_comm n b
    have hsum : s * ⟪n, b⟫ + (s * ⟪b, n⟫ + s * s) = s * (s + 2 * ⟪n, b⟫) := by
      rw [hcomm]
      ring
    linarith only [hsq, hsum]
  have hcoef : 2 * ⟪n, b⟫ = -s := by
    have := (mul_eq_zero.mp hzero).resolve_left hs
    linarith
  rw [mirror_apply, hcoef, neg_smul, sub_neg_eq_add, ← haeq]

/-- Equal normalized vectors are positively proportional. -/
theorem eq_smul_of_normalize_eq {P Q : Point}
    (h : normalize P = normalize Q) :
    Q = (‖Q‖ / ‖P‖) • P := by
  calc
    Q = ‖Q‖ • normalize Q := (norm_smul_normalize Q).symm
    _ = ‖Q‖ • normalize P := by rw [h]
    _ = (‖Q‖ / ‖P‖) • P := by
      rw [NormedSpace.normalize, smul_smul, div_eq_mul_inv]

/-- Noncollinearity prevents the incoming and outgoing normalized legs from coinciding. -/
theorem normalize_YX_ne_ZY {X Y Z : Point} (hnc : Noncollinear (X, Y, Z))
    (hXY : X ≠ Y) (hYZ : Y ≠ Z) :
    normalize (Y - X) ≠ normalize (Z - Y) := by
  intro h
  have hP : Y - X ≠ 0 := sub_ne_zero.mpr hXY.symm
  have hQ : Z - Y ≠ 0 := sub_ne_zero.mpr hYZ.symm
  have hQeq := eq_smul_of_normalize_eq h
  let c := ‖Z - Y‖ / ‖Y - X‖
  have hcpos : 0 < c := div_pos (norm_pos_iff.mpr hQ) (norm_pos_iff.mpr hP)
  have hZX : Z - X = (1 + c) • (Y - X) := by
    have hsum : Z - X = (Z - Y) + (Y - X) := by abel
    rw [hsum, hQeq, add_smul, one_smul, add_comm]
  have hdist : dist X Z = dist X Y + dist Y Z := by
    rw [dist_eq_norm, show X - Z = -(Z - X) by abel, norm_neg, hZX, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h1 : dist X Y = ‖Y - X‖ := by rw [dist_eq_norm, norm_sub_rev]
    have h2 : dist Y Z = ‖Z - Y‖ := by rw [dist_eq_norm, norm_sub_rev]
    rw [h1, h2]
    have hc : c * ‖Y - X‖ = ‖Z - Y‖ := by
      dsimp only [c]
      exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hP)
    rw [add_mul, one_mul, hc]
  have hstrict := hnc 0 1 2 (by decide) (by decide) (by decide)
  simp [corner] at hstrict
  linarith

/-- The specular law at the second contact. -/
theorem specular_at_Y {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z)
    (hmin : ∀ q : Triple, FeasibleTriangle v q →
      trianglePerimeter (X, Y, Z) ≤ trianglePerimeter q) :
    normalize (Y - X) = mirror (normalize (normal v c)) (normalize (Z - Y)) := by
  let n := normalize (normal v c)
  let W := normalize (Y - X) + normalize (Y - Z)
  have hstat : ∀ u : Point, ⟪normal v c, u⟫ = 0 → ⟪u, W⟫ = 0 := by
    intro u hu
    have hder := hasDerivAt_perimeter_move_Y (X := X) (Y := Y) (Z := Z) (u := u)
      cfg.X_ne_Y.symm cfg.Y_ne_Z
    have hloc : IsLocalMin (fun ε : ℝ => trianglePerimeter (X, Y + ε • u, Z)) 0 := by
      filter_upwards [eventually_feasible_move_Y hv cfg hu] with ε hε
      simpa using hmin (X, Y + ε • u, Z) hε
    have hzero := hloc.hasDerivAt_eq_zero hder
    rw [← inner_normalize_right u (Y - X), ← inner_normalize_right u (Y - Z)] at hzero
    rw [inner_add_right]
    exact hzero
  have hparn : ∀ u : Point, ⟪n, u⟫ = 0 → ⟪u, W⟫ = 0 := by
    intro u hu
    apply hstat u
    calc
      ⟪normal v c, u⟫ = ⟪‖normal v c‖ • n, u⟫ := by
        rw [norm_smul_normalize]
      _ = ‖normal v c‖ * ⟪n, u⟫ := real_inner_smul_left _ _ _
      _ = 0 := by rw [hu, mul_zero]
  have hn0 : n ≠ 0 := by
    dsimp only [n]
    exact fun h => normal_ne_zero v hv c ((normalize_eq_zero_iff _).mp h)
  obtain ⟨s, hs⟩ := exists_smul_of_inner_eq_zero_of_perp hn0 hparn
  let p := normalize (Y - X)
  let q := normalize (Z - Y)
  have hW : p - q = s • n := by
    have hneg : normalize (Y - Z) = -q := by
      dsimp only [q]
      rw [show Y - Z = -(Z - Y) by abel, normalize_neg]
    dsimp only [W, p] at hs ⊢
    rw [hneg] at hs
    simpa [sub_eq_add_neg] using hs
  have hnormP : ‖p‖ = 1 := by
    dsimp only [p]
    exact norm_normalize (sub_ne_zero.mpr cfg.X_ne_Y.symm)
  have hnormQ : ‖q‖ = 1 := by
    dsimp only [q]
    exact norm_normalize (sub_ne_zero.mpr cfg.Y_ne_Z.symm)
  have hnormN : ‖n‖ = 1 := by
    dsimp only [n]
    exact norm_normalize (normal_ne_zero v hv c)
  have hne : p ≠ q := by
    dsimp only [p, q]
    exact normalize_YX_ne_ZY cfg.nondegenerate.2 cfg.X_ne_Y cfg.Y_ne_Z
  exact mirror_of_unit_sub_eq_smul hnormP hnormQ hnormN hW hne

/-- Noncollinearity prevents the second incoming and outgoing normalized legs from coinciding. -/
theorem normalize_ZY_ne_XZ {X Y Z : Point} (hnc : Noncollinear (X, Y, Z))
    (_hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) :
    normalize (Z - Y) ≠ normalize (X - Z) := by
  intro h
  have hP : Z - Y ≠ 0 := sub_ne_zero.mpr hYZ.symm
  have hQ : X - Z ≠ 0 := sub_ne_zero.mpr hXZ
  have hQeq := eq_smul_of_normalize_eq h
  let c := ‖X - Z‖ / ‖Z - Y‖
  have hcpos : 0 < c := div_pos (norm_pos_iff.mpr hQ) (norm_pos_iff.mpr hP)
  have hXY' : X - Y = (1 + c) • (Z - Y) := by
    have hsum : X - Y = (X - Z) + (Z - Y) := by abel
    rw [hsum, hQeq, add_smul, one_smul, add_comm]
  have hdist : dist X Y = dist X Z + dist Z Y := by
    rw [dist_eq_norm, hXY', norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h1 : dist X Z = ‖X - Z‖ := by rw [dist_eq_norm]
    have h2 : dist Z Y = ‖Z - Y‖ := by rw [dist_eq_norm, norm_sub_rev]
    rw [h2]
    have hc : c * ‖Z - Y‖ = ‖X - Z‖ := by
      dsimp only [c]
      exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hP)
    rw [add_mul, one_mul, hc, h1]
    ring
  have hstrict := hnc 1 2 0 (by decide) (by decide) (by decide)
  simp [corner] at hstrict
  have hdist2 : dist Y Z = dist Z Y := dist_comm Y Z
  have hdist3 : dist Y X = dist X Y := dist_comm Y X
  have hdist4 : dist Z X = dist X Z := dist_comm Z X
  linarith

/-- The specular law at the third contact. -/
theorem specular_at_Z {v : Face → Point} (hv : AffineIndependent ℝ v)
    (cfg : TwoMirrorConfig v a b c d X Y Z)
    (hmin : ∀ q : Triple, FeasibleTriangle v q →
      trianglePerimeter (X, Y, Z) ≤ trianglePerimeter q) :
    normalize (Z - Y) = mirror (normalize (normal v d)) (normalize (X - Z)) := by
  let n := normalize (normal v d)
  let W := normalize (Z - Y) + normalize (Z - X)
  have hstat : ∀ u : Point, ⟪normal v d, u⟫ = 0 → ⟪u, W⟫ = 0 := by
    intro u hu
    have hder := hasDerivAt_perimeter_move_Z (X := X) (Y := Y) (Z := Z) (u := u)
      cfg.Y_ne_Z.symm cfg.X_ne_Z.symm
    have hloc : IsLocalMin (fun ε : ℝ => trianglePerimeter (X, Y, Z + ε • u)) 0 := by
      filter_upwards [eventually_feasible_move_Z hv cfg hu] with ε hε
      simpa using hmin (X, Y, Z + ε • u) hε
    have hzero := hloc.hasDerivAt_eq_zero hder
    rw [← inner_normalize_right u (Z - Y), ← inner_normalize_right u (Z - X)] at hzero
    rw [inner_add_right]
    exact hzero
  have hparn : ∀ u : Point, ⟪n, u⟫ = 0 → ⟪u, W⟫ = 0 := by
    intro u hu
    apply hstat u
    calc
      ⟪normal v d, u⟫ = ⟪‖normal v d‖ • n, u⟫ := by
        rw [norm_smul_normalize]
      _ = ‖normal v d‖ * ⟪n, u⟫ := real_inner_smul_left _ _ _
      _ = 0 := by rw [hu, mul_zero]
  have hn0 : n ≠ 0 := by
    dsimp only [n]
    exact fun h => normal_ne_zero v hv d ((normalize_eq_zero_iff _).mp h)
  obtain ⟨s, hs⟩ := exists_smul_of_inner_eq_zero_of_perp hn0 hparn
  let p := normalize (Z - Y)
  let q := normalize (X - Z)
  have hW : p - q = s • n := by
    have hneg : normalize (Z - X) = -q := by
      dsimp only [q]
      rw [show Z - X = -(X - Z) by abel, normalize_neg]
    dsimp only [W, p] at hs ⊢
    rw [hneg] at hs
    simpa [sub_eq_add_neg] using hs
  have hnormP : ‖p‖ = 1 := by
    dsimp only [p]
    exact norm_normalize (sub_ne_zero.mpr cfg.Y_ne_Z.symm)
  have hnormQ : ‖q‖ = 1 := by
    dsimp only [q]
    exact norm_normalize (sub_ne_zero.mpr cfg.X_ne_Z)
  have hnormN : ‖n‖ = 1 := by
    dsimp only [n]
    exact norm_normalize (normal_ne_zero v hv d)
  have hne : p ≠ q := by
    dsimp only [p, q]
    exact normalize_ZY_ne_XZ cfg.nondegenerate.2 cfg.X_ne_Y cfg.Y_ne_Z cfg.X_ne_Z
  exact mirror_of_unit_sub_eq_smul hnormP hnormQ hnormN hW hne

end HearingTetrahedra.FirstActive
