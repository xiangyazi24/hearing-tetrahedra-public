import HearingTetrahedra.Wave.OrbitCover.EdgeCorner
import HearingTetrahedra.Wave.OrbitCover.Holonomy
import HearingTetrahedra.Wave.OrbitCover.OpticalEndFold

/-!
# The frame of an optical two-mirror row at its active edge

The two mirrors carry the direction of departure from the active edge to the direction of
arrival. If the frozen angle is optical, then the turn by a half turn to one side of the edge,
folded into the wedge, joins the direction of arrival to the direction of departure, and the
fold composed with the mirrors fixes one direction transverse to the ray. This is the direction
of the glide band.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open scoped RealInnerProductSpace ComplexConjugate

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {W : Set Point} {i j k l : Face} {A B P Q : Point} {κ L : ℝ}

/-- The frozen angle of the perpendicular from the active edge is optical. -/
def OpticalAngle (v : Tet) (i j : Face) (A B : Point) : Prop :=
  ∃ φ : ℝ, |φ| < Real.pi / 2 ∧ ⟪B - A, grad v i⟫ = ‖B - A‖ * ‖grad v i‖ * Real.sin φ ∧
    Real.cos (2 * (Real.pi / dihedral v i j) * φ) =
      Real.cos (Real.pi * (Real.pi / dihedral v i j))

namespace EdgeWedge

variable (D : EdgeWedge v W)

/-- The part of a vector transverse to the edge. -/
def planar (x : Point) : ℂ := ⟨⟪x, D.a⟫, ⟪x, D.b⟫⟩

/-- The transverse part of a sum. -/
theorem planar_add (x y : Point) : D.planar (x + y) = D.planar x + D.planar y := by
  apply Complex.ext <;> simp [planar, inner_add_left]

/-- The transverse part of a multiple. -/
theorem planar_smul (r : ℝ) (x : Point) : D.planar (r • x) = r * D.planar x := by
  apply Complex.ext <;> simp [planar, real_inner_smul_left]

/-- The transverse part of the opposite vector. -/
theorem planar_neg (x : Point) : D.planar (-x) = -D.planar x := by
  apply Complex.ext <;> simp [planar, inner_neg_left]

/-- The transverse part of a difference. -/
theorem planar_sub (x y : Point) : D.planar (x - y) = D.planar x - D.planar y := by
  rw [sub_eq_add_neg, planar_add, planar_neg, sub_eq_add_neg]

/-- The transverse part is continuous. -/
theorem continuous_planar : Continuous D.planar := by
  have h1 : D.planar = fun x => ((⟪x, D.a⟫ : ℝ) : ℂ) + ((⟪x, D.b⟫ : ℝ) : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp [planar]
  rw [h1]
  fun_prop

/-- The inner product in terms of the transverse parts. -/
theorem inner_planar (x y : Point) :
    ⟪x, y⟫ = (conj (D.planar x) * D.planar y).re + ⟪x, D.e⟫ * ⟪y, D.e⟫ := by
  rw [D.inner_eq x y, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  simp only [planar]
  ring

/-- Two vectors with the same transverse part and the same component along the edge agree. -/
theorem ext_planar {x y : Point} (h1 : D.planar x = D.planar y) (h2 : ⟪x, D.e⟫ = ⟪y, D.e⟫) :
    x = y := by
  have h3 := D.norm_sq (x - y)
  have h4 := congrArg Complex.re h1
  have h5 := congrArg Complex.im h1
  simp only [planar] at h4 h5
  rw [inner_sub_left, inner_sub_left, inner_sub_left, h4, h5, h2] at h3
  have h6 : ‖x - y‖ ^ 2 = 0 := by rw [h3]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h6))

/-- The point with a given transverse part and a given component along the edge. -/
def place (w : ℂ) (r : ℝ) : Point := w.re • D.a + w.im • D.b + r • D.e

variable (haa : ⟪D.a, D.a⟫ = 1) (hbb : ⟪D.b, D.b⟫ = 1) (hab : ⟪D.a, D.b⟫ = 0)
  (hae : ⟪D.a, D.e⟫ = 0) (hbe : ⟪D.b, D.e⟫ = 0) (hee : ⟪D.e, D.e⟫ = 1)

include haa hbb hab hae hbe hee in
/-- The coordinates of a placed point. -/
theorem place_coords (w : ℂ) (r : ℝ) :
    D.planar (D.place w r) = w ∧ ⟪D.place w r, D.e⟫ = r := by
  have hba : ⟪D.b, D.a⟫ = 0 := (real_inner_comm _ _).trans hab
  have hea : ⟪D.e, D.a⟫ = 0 := (real_inner_comm _ _).trans hae
  have heb : ⟪D.e, D.b⟫ = 0 := (real_inner_comm _ _).trans hbe
  constructor
  · apply Complex.ext <;> simp only [planar, place, inner_add_left, real_inner_smul_left, haa, hbb,
      hab, hba, hea, heb] <;> ring
  · simp only [place, inner_add_left, real_inner_smul_left, hae, hbe, hee]
    ring

/-- The vector product in the coordinates of the edge. -/
def cross (x y : Point) : Point :=
  (⟪x, D.b⟫ * ⟪y, D.e⟫ - ⟪x, D.e⟫ * ⟪y, D.b⟫) • D.a +
    (⟪x, D.e⟫ * ⟪y, D.a⟫ - ⟪x, D.a⟫ * ⟪y, D.e⟫) • D.b +
    (⟪x, D.a⟫ * ⟪y, D.b⟫ - ⟪x, D.b⟫ * ⟪y, D.a⟫) • D.e

/-- The volume form as a scalar product with a vector product. -/
theorem inner_cross (x y z : Point) : ⟪x, D.cross y z⟫ = D.vol x y z := by
  rw [cross, vol, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right]
  ring

/-- The square of the volume form. -/
theorem vol_sq (x y z : Point) : D.vol x y z ^ 2 = ⟪x, x⟫ * (⟪y, y⟫ * ⟪z, z⟫ - ⟪y, z⟫ ^ 2) -
    ⟪x, y⟫ ^ 2 * ⟪z, z⟫ - ⟪x, z⟫ ^ 2 * ⟪y, y⟫ + 2 * ⟪x, y⟫ * ⟪x, z⟫ * ⟪y, z⟫ := by
  rw [D.inner_eq x x, D.inner_eq y y, D.inner_eq z z, D.inner_eq x y, D.inner_eq x z,
    D.inner_eq y z, vol]
  ring

include D in
/-- For a unit vector `p` and an orthogonal vector `d` there is a unit vector `g` orthogonal to
both, and the vectors orthogonal to `d` are combinations of `p` and `g`. -/
theorem exists_transverse {p d : Point} (hp : ⟪p, p⟫ = 1) (hd : d ≠ 0) (hpd : ⟪p, d⟫ = 0) :
    ∃ g : Point, ⟪g, g⟫ = 1 ∧ ⟪p, g⟫ = 0 ∧ ⟪g, d⟫ = 0 ∧
      ∀ w, ⟪w, d⟫ = 0 → w = ⟪w, p⟫ • p + ⟪w, g⟫ • g := by
  have hdd : 0 < ⟪d, d⟫ := real_inner_self_pos.mpr hd
  set c := D.cross p d with hc
  have c1 : ⟪p, c⟫ = 0 := by
    rw [hc, inner_cross, vol]
    ring
  have c2 : ⟪d, c⟫ = 0 := by
    rw [hc, inner_cross, vol]
    ring
  have key (x : Point) (h1 : ⟪x, p⟫ = 0) (h2 : ⟪x, d⟫ = 0) : ⟪x, c⟫ ^ 2 = ⟪x, x⟫ * ⟪d, d⟫ := by
    rw [hc, inner_cross, vol_sq, hp, hpd, h1, h2]
    ring
  have hcc : ⟪c, c⟫ ^ 2 = ⟪c, c⟫ * ⟪d, d⟫ :=
    key c ((real_inner_comm _ _).trans c1) ((real_inner_comm _ _).trans c2)
  have hc0 : c ≠ 0 := by
    intro h0
    obtain ⟨x, h1, h2, h3⟩ : ∃ x : Point, ⟪x, p⟫ = 0 ∧ ⟪x, d⟫ = 0 ∧ x ≠ 0 := by
      by_contra! hcon
      have hdim : Module.finrank ℝ (Submodule.span ℝ ({p, d} : Set Point)) ≤ 2 := by
        classical
        have h3 := finrank_span_finset_le_card (R := ℝ) ({p, d} : Finset Point)
        rw [Finset.coe_pair] at h3
        exact h3.trans Finset.card_le_two
      have hperp : (Submodule.span ℝ ({p, d} : Set Point))ᗮ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        rw [Submodule.mem_orthogonal] at hx
        exact hcon x ((real_inner_comm _ _).trans (hx p (Submodule.subset_span (by simp))))
          ((real_inner_comm _ _).trans (hx d (Submodule.subset_span (by simp))))
      have h4 := (Submodule.span ℝ ({p, d} : Set Point)).finrank_add_finrank_orthogonal
      rw [hperp, finrank_bot, finrank_euclideanSpace, Fintype.card_fin] at h4
      omega
    have h4 := key x h1 h2
    rw [h0, inner_zero_right, zero_pow two_ne_zero] at h4
    exact (mul_pos (real_inner_self_pos.mpr h3) hdd).ne h4
  have hccd : ⟪c, c⟫ = ⟪d, d⟫ := by
    have h1 : 0 < ⟪c, c⟫ := real_inner_self_pos.mpr hc0
    exact mul_left_cancel₀ h1.ne' (by rw [← hcc]; ring)
  set r := (√⟪d, d⟫)⁻¹ with hr
  have hr2 : r ^ 2 * ⟪d, d⟫ = 1 := by
    rw [hr, inv_pow, Real.sq_sqrt hdd.le, inv_mul_cancel₀ hdd.ne']
  have g1 : ⟪r • c, r • c⟫ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, hccd]
    linarith
  have g2 : ⟪p, r • c⟫ = 0 := by rw [real_inner_smul_right, c1, mul_zero]
  have g3 : ⟪r • c, d⟫ = 0 := by rw [real_inner_comm, real_inner_smul_right, c2, mul_zero]
  refine ⟨r • c, g1, g2, g3, fun w hw => ?_⟩
  set x := w - (⟪w, p⟫ • p + ⟪w, r • c⟫ • (r • c)) with hx
  have x1 : ⟪x, p⟫ = 0 := by
    rw [hx, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hp,
      real_inner_comm p (r • c), g2]
    ring
  have x2 : ⟪x, d⟫ = 0 := by
    rw [hx, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hpd, g3, hw]
    ring
  have x3 : ⟪x, r • c⟫ = 0 := by
    rw [hx, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, g2, g1]
    ring
  have h1 := key x x1 x2
  have hr0 : r ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero, zero_mul] at hr2
    exact zero_ne_one hr2
  rw [real_inner_smul_right] at x3
  rw [(mul_eq_zero.mp x3).resolve_left hr0, zero_pow two_ne_zero] at h1
  have h2 : ⟪x, x⟫ = 0 := (mul_eq_zero.mp h1.symm).resolve_right hdd.ne'
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h2)

end EdgeWedge

/-- The data of an optical two-mirror row at its active edge. The ray arrives with direction `p`
and departs with direction `q`; the vector `g` is the direction of the glide band before the edge
and `g'` its direction after the edge. The azimuths `ψ` and `φ` are those of the two sides of the
triangle, and the turn from `ψ` by the half turn with sign `σ` folds to `φ`. -/
structure EndFrame (D : EdgeWedge v W) (k l : Face) (L : ℝ) (p q g g' : Point)
    (ψ φ χ ρ h h' σ : ℝ) (m : ℤ) : Prop where
  /-- The direction of arrival has norm one. -/
  norm_p : ⟪p, p⟫ = 1
  /-- The direction of departure has norm one. -/
  norm_q : ⟪q, q⟫ = 1
  /-- The direction of the band has norm one. -/
  norm_g : ⟪g, g⟫ = 1
  /-- The band is transverse to the ray. -/
  orth : ⟪p, g⟫ = 0
  /-- The transverse speed is positive. -/
  speed : 0 < ρ
  /-- The transverse part of the direction of arrival. -/
  planar_p : D.planar p = -(ρ * direction ψ)
  /-- The transverse part of the direction of departure. -/
  planar_q : D.planar q = ρ * direction φ
  /-- The azimuth of the arrival is inside the wedge. -/
  mem_ψ : ψ ∈ Ioo 0 (Real.pi / D.ν)
  /-- The azimuth of the departure is inside the wedge. -/
  mem_φ : φ ∈ Ioo 0 (Real.pi / D.ν)
  /-- The component along the edge is preserved. -/
  edge_q : ⟪q, D.e⟫ = ⟪p, D.e⟫
  /-- The sense of the turn. -/
  sign : σ = 1 ∨ σ = -1
  /-- The azimuth in the middle of the turn. -/
  middle : χ = ψ + σ * (Real.pi / 2)
  /-- The optical condition. -/
  optical : ψ + σ * Real.pi = 2 * m * (Real.pi / D.ν) - φ
  /-- The band leaves the edge on the side of the turn. -/
  side : 0 < h
  /-- The transverse part of the direction of the band. -/
  planar_g : D.planar g = (h + h' * Complex.I) * direction χ
  /-- The component along the edge is preserved. -/
  edge_g : ⟪g', D.e⟫ = ⟪g, D.e⟫
  /-- The fold carries the band before the edge to the band after the edge. -/
  fold_g : D.planar g' = direction (2 * m * (Real.pi / D.ν)) * conj (D.planar g)
  /-- The mirrors carry the departure to the arrival. -/
  return_q : reflectDir v l (reflectDir v k q) = p
  /-- The mirrors carry the band after the edge to the band before the edge. -/
  return_g : reflectDir v l (reflectDir v k g') = g
  /-- The mirrors move the foot by the length of the ray. -/
  return_foot : reflectFace v l (reflectFace v k D.foot) = D.foot - L • p
  /-- A displacement with the same component along the edge and its image is in the plane of the
  band. -/
  span : ∀ w, ⟪w, reflectDir v l (reflectDir v k D.e)⟫ = ⟪w, D.e⟫ → w = ⟪w, p⟫ • p + ⟪w, g⟫ • g

/-- A nonzero vector strictly inside the wedge has its azimuth in the open interval. -/
theorem azimuth_mem_open {α : ℝ} (hα : α ∈ Ioo 0 Real.pi) {z : ℂ} (h1 : 0 < z.im)
    (h2 : 0 < z.re * Real.sin α - z.im * Real.cos α) : z.arg ∈ Ioo 0 α := by
  have hz : z ≠ 0 := fun h => by rw [h, Complex.zero_im] at h1; exact h1.false
  have h3 := azimuth_mem hα hz h1.le h2.le
  refine ⟨h3.1.lt_of_ne fun h => ?_, h3.2.lt_of_ne fun h => ?_⟩
  · rw [eq_comm, Complex.arg_eq_zero_iff] at h
    exact h1.ne' h.2
  · have h4 := Complex.norm_mul_cos_arg z
    have h5 := Complex.norm_mul_sin_arg z
    rw [h] at h4 h5
    rw [← h4, ← h5] at h2
    linarith

/-- A complex number whose product with the conjugate of a nonzero number is zero is zero. -/
private theorem eq_of_product {x y : ℂ} (hy : y ≠ 0) (h1 : (conj y * x).re = 0)
    (h2 : (conj y * x).im = 0) : x = 0 := by
  have h3 : conj y * x = 0 := Complex.ext h1 h2
  exact (mul_eq_zero.mp h3).resolve_left ((map_ne_zero _).mpr hy)

namespace MirrorTriangle

variable (T : MirrorTriangle v i j k l A B P Q κ L)

include T

/-- The directions of the two sides at the active edge: the mirrors carry the departure to the
arrival, and they move the foot against the arrival by the length of the ray. -/
theorem side_returns :
    reflectDir v l (reflectDir v k ((dist A P)⁻¹ • (P - A))) = (dist A Q)⁻¹ • (A - Q) ∧
      reflectFace v l (reflectFace v k A) = A - L • ((dist A Q)⁻¹ • (A - Q)) := by
  obtain ⟨p, q, hp, hq, d1, d2, e1, e2⟩ := T.side_directions
  have hL := T.pos
  have hk := grad_ne_zero T.independent k
  have hl := grad_ne_zero T.independent l
  rw [d1, d2]
  set C := unfoldedChord v k l A with hC
  have f1 : p⁻¹ • (P - A) = L⁻¹ • reflectDir v k C := by rw [e1, reflectDir]
  have f2 : q⁻¹ • (A - Q) = L⁻¹ • reflectDir v l C := by rw [e2, reflectDir]
  have f3 : reflectFace v k A = reflectFace v l A + -C := by
    rw [hC, unfoldedChord]
    abel
  have f4 : reflectFace v l (reflectFace v l A) = A := by
    have h1 : reflectFace v l A = A + (-(2 * bary v l A / ‖grad v l‖ ^ 2)) • grad v l := by
      rw [reflectFace]
      module
    rw [reflectFace, bary_reflectFace_self T.independent, h1]
    module
  constructor
  · rw [f1, f2, reflectDir_smul, reflectDir_reflectDir hk, reflectDir_smul]
  · rw [f3, reflectFace_add, f4, f2, smul_smul, mul_inv_cancel₀ hL.ne', one_smul,
      ← neg_one_smul ℝ C, reflectDir_smul]
    module

/-- The direction of the active edge is not fixed by the two mirrors. -/
theorem edge_moved (D : EdgeWedge v W) (hgi : ⟪grad v i, D.e⟫ = 0) (hgj : ⟪grad v j, D.e⟫ = 0)
    (hee : ⟪D.e, D.e⟫ = 1) : reflectDir v l (reflectDir v k D.e) ≠ D.e := by
  intro h1
  have hk := grad_ne_zero T.independent k
  have hl := grad_ne_zero T.independent l
  have hgram := T.gram_pos
  have f1 : reflectDir v k D.e = reflectDir v l D.e := by
    have h2 := congrArg (reflectDir v l) h1
    rwa [reflectDir_reflectDir hl] at h2
  rw [reflectDir, reflectDir, sub_right_inj] at f1
  have hnk : ‖grad v k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
  have hnl : ‖grad v l‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hl)
  have f2 := congrArg (fun x => ⟪grad v k, x⟫) f1
  have f3 := congrArg (fun x => ⟪grad v l, x⟫) f1
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq] at f2 f3
  rw [div_mul_cancel₀ _ hnk] at f2
  rw [div_mul_cancel₀ _ hnl, real_inner_comm (grad v k) (grad v l)] at f3
  have f4 : ⟪grad v k, D.e⟫ = 0 := by
    have g₁ : 2 * ⟪grad v k, D.e⟫ * ‖grad v l‖ ^ 2 =
        2 * ⟪grad v l, D.e⟫ * ⟪grad v k, grad v l⟫ := by
      rw [f2, div_mul_eq_mul_div, div_mul_cancel₀ _ hnl]
    have g₂ : 2 * ⟪grad v k, D.e⟫ * ⟪grad v k, grad v l⟫ =
        2 * ⟪grad v l, D.e⟫ * ‖grad v k‖ ^ 2 := by
      rw [← f3, div_mul_eq_mul_div, div_mul_cancel₀ _ hnk]
    have h1 : 2 * ⟪grad v k, D.e⟫ *
        (‖grad v k‖ ^ 2 * ‖grad v l‖ ^ 2 - ⟪grad v k, grad v l⟫ ^ 2) = 0 := by
      linear_combination ‖grad v k‖ ^ 2 * g₁ - ⟪grad v k, grad v l⟫ * g₂
    have h2 := (mul_eq_zero.mp h1).resolve_right hgram.ne'
    linarith
  have f5 : ⟪grad v l, D.e⟫ = 0 := by
    rw [f4, mul_zero, zero_div, zero_mul] at f3
    linarith
  have h5 : A + D.e = A := by
    apply eq_of_bary T.independent
    intro m
    have h6 := bary_sub v m (A + D.e) A
    rw [add_sub_cancel_left] at h6
    have h7 : ⟪grad v m, D.e⟫ = 0 := by
      rcases T.cover m with h | h | h | h <;> rw [h]
      · exact hgi
      · exact hgj
      · exact f4
      · exact f5
    linarith
  rw [add_eq_left.mp h5, inner_zero_left] at hee
  exact zero_ne_one hee

/-- **The frame of an optical row.** -/
theorem exists_endFrame (hopt : OpticalAngle v i j A B) (D : EdgeWedge v W)
    (hf : D.foot = A) (hν : D.ν = Real.pi / dihedral v i j)
    (hgi : grad v i = ‖grad v i‖ • D.b)
    (hgj : grad v j = ‖grad v j‖ • (Real.sin (dihedral v i j) • D.a -
      Real.cos (dihedral v i j) • D.b))
    (ni : 0 < ‖grad v i‖) (nj : 0 < ‖grad v j‖) (hα : dihedral v i j ∈ Ioo 0 Real.pi)
    (haa : ⟪D.a, D.a⟫ = 1) (hbb : ⟪D.b, D.b⟫ = 1) (hab : ⟪D.a, D.b⟫ = 0)
    (hae : ⟪D.a, D.e⟫ = 0) (hbe : ⟪D.b, D.e⟫ = 0) (hee : ⟪D.e, D.e⟫ = 1) :
    ∃ (g g' : Point) (ψ φ χ ρ h h' σ : ℝ) (m : ℤ),
      EndFrame D k l L ((dist A Q)⁻¹ • (A - Q)) ((dist A P)⁻¹ • (P - A)) g g' ψ φ χ ρ h h' σ m := by
  have hk := grad_ne_zero T.independent k
  have hl := grad_ne_zero T.independent l
  have hπ := Real.pi_pos
  have hsin := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hba : ⟪D.b, D.a⟫ = 0 := (real_inner_comm _ _).trans hab
  obtain ⟨r₁, r₂⟩ := T.side_returns
  obtain ⟨p₀, q₀, μ, hp₀, hq₀, hμ, d1, d2, hbis⟩ := T.bisector
  obtain ⟨⟨Pi, Pj, -⟩, Qi, Qj, -⟩ := T.open_contacts
  set β := dihedral v i j with hβ
  have hβν : Real.pi / D.ν = β := by rw [hν, div_div_cancel₀ hπ.ne']
  set p := (dist A Q)⁻¹ • (A - Q) with hp
  set q := (dist A P)⁻¹ • (P - A) with hq
  have hnp : ‖p‖ = 1 := by
    rw [hp, norm_smul, norm_inv, Real.norm_of_nonneg dist_nonneg, ← dist_eq_norm, d2,
      inv_mul_cancel₀ hq₀.ne']
  have hnq : ‖q‖ = 1 := by
    rw [hq, norm_smul, norm_inv, Real.norm_of_nonneg dist_nonneg, ← dist_eq_norm, dist_comm P, d1,
      inv_mul_cancel₀ hp₀.ne']
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnp, one_pow]
  have hqq : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnq, one_pow]
  have hdiff : q - p = μ • (grad v i + grad v j) := by
    rw [← hbis, hq, hp, d1, d2]
    module
  have gie : ⟪grad v i, D.e⟫ = 0 := by rw [hgi, real_inner_smul_left, hbe, mul_zero]
  have gje : ⟪grad v j, D.e⟫ = 0 := by
    rw [hgj, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hae,
      hbe]
    ring
  have heq : ⟪q, D.e⟫ = ⟪p, D.e⟫ := by
    rw [← sub_eq_zero, ← inner_sub_left, hdiff, real_inner_smul_left, inner_add_left, gie, gje]
    ring
  have bi (x : Point) (hx : 0 < bary v i x) : 0 < ⟪x - A, D.b⟫ := by
    have h1 := bary_sub v i x A
    rw [T.A_i, sub_zero, hgi, real_inner_smul_left, real_inner_comm] at h1
    rw [h1] at hx
    exact pos_of_mul_pos_right hx ni.le
  have bj (x : Point) (hx : 0 < bary v j x) :
      0 < ⟪x - A, D.a⟫ * Real.sin β - ⟪x - A, D.b⟫ * Real.cos β := by
    have h1 := bary_sub v j x A
    rw [T.A_j, sub_zero, hgj, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_comm (x - A), real_inner_comm (x - A)] at h1
    rw [h1] at hx
    have h2 := pos_of_mul_pos_right hx nj.le
    linarith
  have hnegp : -p = (dist A Q)⁻¹ • (Q - A) := by rw [hp, ← smul_neg, neg_sub]
  have arc {x : Point} {r : ℝ} (hr : 0 < r) (h1 : 0 < bary v i x) (h2 : 0 < bary v j x) :
      (D.planar (r⁻¹ • (x - A))).arg ∈ Ioo 0 β := by
    have h3 := bi x h1
    have h4 := bj x h2
    have h5 := inv_pos.mpr hr
    refine azimuth_mem_open hα ?_ ?_
    · simp only [EdgeWedge.planar, real_inner_smul_left]
      positivity
    · simp only [EdgeWedge.planar, real_inner_smul_left]
      have h6 := mul_pos h5 h4
      linarith
  have aψ : (D.planar (-p)).arg ∈ Ioo 0 β := by
    rw [hnegp, d2]
    exact arc hq₀ Qi Qj
  have aφ : (D.planar q).arg ∈ Ioo 0 β := by
    rw [hq, d1]
    exact arc hp₀ Pi Pj
  set ψ := (D.planar (-p)).arg with hψ
  set φ := (D.planar q).arg with hφ
  set ρ := ‖D.planar q‖ with hρ
  have hsq (x : Point) : ‖D.planar x‖ ^ 2 = ⟪x, x⟫ - ⟪x, D.e⟫ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, D.inner_eq x x, EdgeWedge.planar]
    ring
  have hρp : ‖D.planar (-p)‖ = ρ := by
    rw [hρ, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hsq, hsq, inner_neg_neg, inner_neg_left,
      hpp, hqq, heq]
    ring
  have hρ0 : 0 < ρ := by
    rw [hρ, norm_pos_iff]
    intro h0
    rw [hφ, h0, Complex.arg_zero] at aφ
    exact aφ.1.false
  have pp : D.planar p = -(ρ * direction ψ) := by
    have h1 := norm_mul_direction (D.planar (-p))
    rw [hρp, ← hψ, D.planar_neg] at h1
    rw [h1, neg_neg]
  have pq : D.planar q = ρ * direction φ := (norm_mul_direction (D.planar q)).symm
  -- the optical condition
  obtain ⟨φ₀, hφ₀, hs₀, hc₀⟩ := hopt
  have hsum : ψ + φ = 2 * φ₀ := by
    have se : ⟪q - p, D.e⟫ = 0 := by rw [inner_sub_left, heq, sub_self]
    have hκ := T.scale
    have hBA : B - A = (κ / μ) • (q - p) := by
      rw [hdiff, T.ray, smul_smul, div_mul_cancel₀ _ hμ.ne']
    have sb : ⟪q - p, D.b⟫ = ‖q - p‖ * Real.sin φ₀ := by
      rw [hBA, real_inner_smul_left, norm_smul, Real.norm_of_nonneg (by positivity), hgi,
        real_inner_smul_right, norm_smul, norm_norm] at hs₀
      have hnb : ‖D.b‖ = 1 := by
        rw [real_inner_self_eq_norm_sq] at hbb
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hbb
      rw [hnb, mul_one] at hs₀
      have h1 : κ / μ * ‖grad v i‖ ≠ 0 := by positivity
      apply mul_left_cancel₀ h1
      linarith
    have sa : ⟪q - p, D.a⟫ = μ * (‖grad v j‖ * Real.sin β) := by
      have a1 : ⟪grad v i, D.a⟫ = 0 := by rw [hgi, real_inner_smul_left, hba, mul_zero]
      have a2 : ⟪grad v j, D.a⟫ = ‖grad v j‖ * Real.sin β :=
        (congrArg (fun x => ⟪x, D.a⟫) hgj).trans (by
          simp only [real_inner_smul_left, inner_sub_left, haa, hba]
          ring)
      rw [hdiff, real_inner_smul_left, inner_add_left, a1, a2, zero_add]
    have hq1 : D.planar (-p) = ⟨-⟪p, D.a⟫, -⟪p, D.b⟫⟩ := by
      rw [EdgeWedge.planar, inner_neg_left, inner_neg_left]
    refine azimuth_sum (z := D.planar (-p)) (w := D.planar q) (N := ‖q - p‖)
      (by rw [hρp]; exact hρ0) hρp hφ₀ ⟨aψ.1.le, aψ.2.trans hα.2⟩ ⟨aφ.1.le, aφ.2.trans hα.2⟩
      (norm_nonneg _) ?_ ?_ ?_
    · rw [hq1]
      change 0 < -⟪p, D.a⟫ + ⟪q, D.a⟫
      rw [inner_sub_left] at sa
      have h1 : 0 < μ * (‖grad v j‖ * Real.sin β) := by positivity
      linarith
    · rw [hq1, D.norm_sq, se]
      change _ = (-⟪p, D.a⟫ + ⟪q, D.a⟫) ^ 2 + (-⟪p, D.b⟫ + ⟪q, D.b⟫) ^ 2
      rw [inner_sub_left, inner_sub_left]
      ring
    · rw [hq1]
      change -⟪p, D.b⟫ + ⟪q, D.b⟫ = _
      rw [← sb, inner_sub_left]
      ring
  obtain ⟨σ, m, hσ, hm⟩ : ∃ (σ : ℝ) (m : ℤ), (σ = 1 ∨ σ = -1) ∧
      ψ + σ * Real.pi = 2 * m * β - φ := by
    have hβ0 : β ≠ 0 := hα.1.ne'
    change Real.cos (2 * (Real.pi / β) * φ₀) = Real.cos (Real.pi * (Real.pi / β)) at hc₀
    rw [Real.cos_eq_cos_iff] at hc₀
    obtain ⟨n, h1 | h1⟩ := hc₀
    · refine ⟨-1, -n, Or.inr rfl, ?_⟩
      field_simp at h1
      push_cast
      linear_combination hsum - h1
    · refine ⟨1, n, Or.inl rfl, ?_⟩
      field_simp at h1
      linear_combination hsum + h1
  -- the direction of the band
  set E := reflectDir v l (reflectDir v k D.e) with hE
  have M_inner (x y : Point) : ⟪reflectDir v l (reflectDir v k x), reflectDir v l
      (reflectDir v k y)⟫ = ⟪x, y⟫ := by rw [inner_reflectDir hl, inner_reflectDir hk]
  have hEE : ⟪E, E⟫ = 1 := (M_inner _ _).trans hee
  have hd0 : E - D.e ≠ 0 := sub_ne_zero.mpr (T.edge_moved D gie gje hee)
  have hpd : ⟪p, E - D.e⟫ = 0 := by
    rw [inner_sub_right, ← heq, sub_eq_zero]
    nth_rw 1 [← r₁]
    exact M_inner _ _
  obtain ⟨g₀, n₀, o₀, t₀, span₀⟩ := D.exists_transverse hpp hd0 hpd
  set χ := ψ + σ * (Real.pi / 2) with hχ
  have hturn : D.planar p * conj (direction χ) = σ * ρ * Complex.I := by
    rw [pp, conj_direction, neg_mul, mul_assoc, ← direction_add, hχ]
    have h1 : ψ + -(ψ + σ * (Real.pi / 2)) = -(σ * (Real.pi / 2)) := by ring
    rw [h1, direction]
    rcases hσ with h | h <;> rw [h]
    · push_cast
      rw [one_mul, neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      ring
    · push_cast
      rw [neg_one_mul, neg_neg, Complex.exp_pi_div_two_mul_I]
      ring
  have hunit : direction χ * conj (direction χ) = 1 := by
    rw [conj_direction, ← direction_add, add_neg_cancel, direction]
    simp
  set c := D.planar g₀ * conj (direction χ) with hc
  have hcre : c.re ≠ 0 := by
    intro h0
    have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    obtain ⟨t, ht⟩ : ∃ t : ℝ, c = t * Complex.I :=
      ⟨c.im, by apply Complex.ext <;> simp [h0]⟩
    have h1 : D.planar (g₀ - (t * σ / ρ) • p) = 0 := by
      have h3 : D.planar (g₀ - (t * σ / ρ) • p) * conj (direction χ) = 0 := by
        have h4 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
        have h5 : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ2
        have h6 : ((t * σ / ρ : ℝ) : ℂ) * (σ * ρ * Complex.I) = σ * σ * (t * Complex.I) := by
          push_cast
          rw [div_mul_eq_mul_div, div_eq_iff h4]
          ring
        rw [D.planar_sub, D.planar_smul, sub_mul, ← hc, mul_assoc, hturn, ht, h6, h5, one_mul,
          sub_self]
      refine (mul_eq_zero.mp h3).resolve_right fun h4 => ?_
      rw [h4, mul_zero] at hunit
      exact zero_ne_one hunit
    set x := g₀ - (t * σ / ρ) • p with hx
    have h2 : ⟪x, E - D.e⟫ = 0 := by
      rw [hx, inner_sub_left, real_inner_smul_left, hpd, t₀]
      ring
    have h3 : ⟪D.e, E - D.e⟫ ≠ 0 := by
      have h4 : ⟪E - D.e, E - D.e⟫ = -2 * ⟪D.e, E - D.e⟫ := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hEE, hee, real_inner_comm D.e E]
        ring
      intro h5
      rw [h5, mul_zero] at h4
      exact hd0 (inner_self_eq_zero.mp h4)
    have h4 : ⟪x, E - D.e⟫ = ⟪x, D.e⟫ * ⟪D.e, E - D.e⟫ := by
      rw [D.inner_planar x (E - D.e), h1, map_zero, zero_mul, Complex.zero_re, zero_add,
        real_inner_comm D.e (E - D.e)]
    rw [h2, eq_comm] at h4
    have h5 : ⟪x, D.e⟫ = 0 := (mul_eq_zero.mp h4).resolve_right h3
    have h6 : x = 0 := D.ext_planar (by rw [h1, EdgeWedge.planar]; simp; rfl)
      (by rw [h5, inner_zero_left])
    have h7 := congrArg (fun y => ⟪g₀, y⟫) (sub_eq_zero.mp h6)
    simp only [real_inner_smul_right] at h7
    rw [n₀, real_inner_comm, o₀, mul_zero] at h7
    exact one_ne_zero h7
  obtain ⟨g, n₁, o₁, t₁, span₁, hside⟩ : ∃ g : Point, ⟪g, g⟫ = 1 ∧ ⟪p, g⟫ = 0 ∧
      ⟪g, E - D.e⟫ = 0 ∧ (∀ w, ⟪w, E - D.e⟫ = 0 → w = ⟪w, p⟫ • p + ⟪w, g⟫ • g) ∧
        0 < (D.planar g * conj (direction χ)).re := by
    rcases hcre.lt_or_gt with h | h
    · refine ⟨-g₀, by rw [inner_neg_neg, n₀], by rw [inner_neg_right, o₀, neg_zero],
        by rw [inner_neg_left, t₀, neg_zero], fun w hw => ?_, ?_⟩
      · rw [inner_neg_right, neg_smul_neg]
        exact span₀ w hw
      · rw [D.planar_neg, neg_mul, Complex.neg_re]
        exact neg_pos.mpr h
    · exact ⟨g₀, n₀, o₀, t₀, span₀, h⟩
  set c₁ := D.planar g * conj (direction χ) with hc₁
  have hgχ : D.planar g = (c₁.re + c₁.im * Complex.I) * direction χ := by
    rw [Complex.re_add_im, hc₁, mul_assoc, mul_comm (conj _), hunit, mul_one]
  -- the band after the edge
  set g' := reflectDir v k (reflectDir v l g) with hg'
  have ret : reflectDir v l (reflectDir v k g') = g := by
    rw [hg', reflectDir_reflectDir hk, reflectDir_reflectDir hl]
  have ge : ⟪g', D.e⟫ = ⟪g, D.e⟫ := by
    rw [← M_inner g' D.e, ret, ← sub_eq_zero, ← inner_sub_right, t₁]
  have M_vol (x y z : Point) : D.vol (reflectDir v l (reflectDir v k x))
      (reflectDir v l (reflectDir v k y)) (reflectDir v l (reflectDir v k z)) = D.vol x y z := by
    rw [D.vol_reflectDir hl, D.vol_reflectDir hk, neg_neg]
  have hea : ⟪D.e, D.a⟫ = 0 := (real_inner_comm _ _).trans hae
  have heb : ⟪D.e, D.b⟫ = 0 := (real_inner_comm _ _).trans hbe
  have ve (y z : Point) : D.vol D.e y z = (conj (D.planar y) * D.planar z).im := by
    rw [EdgeWedge.vol, hea, heb, hee, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    simp only [EdgeWedge.planar]
    ring
  have hvol : D.vol D.e q g' = -D.vol D.e p g := by
    have h1 : D.vol D.e q g' = D.vol E p g := by rw [← M_vol, r₁, ret]
    have h2 : ⟪E + D.e, E - D.e⟫ = 0 := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, hEE, hee, real_inner_comm D.e E]
      ring
    have h3 : D.vol (E + D.e) p g = 0 := by
      rw [span₁ _ h2]
      simp only [EdgeWedge.vol, inner_add_left, real_inner_smul_left]
      ring
    have h4 : D.vol (E + D.e) p g = D.vol E p g + D.vol D.e p g := by
      simp only [EdgeWedge.vol, inner_add_left]
      ring
    linarith
  set τ := direction (2 * m * β) with hτ
  have hττ : conj τ * τ = 1 := by
    rw [hτ, conj_direction, ← direction_add, neg_add_cancel, direction]
    simp
  have hqp : D.planar q = τ * conj (D.planar p) := by
    rw [pq, pp, map_neg, map_mul, Complex.conj_ofReal, conj_direction, hτ]
    have h1 : direction (2 * m * β) * direction (-ψ) = -direction φ := by
      rw [← direction_add]
      have h2 : 2 * m * β + -ψ = φ + σ * Real.pi := by linarith
      rw [h2, direction_add]
      have h3 : direction (σ * Real.pi) = -1 := by
        rw [direction]
        rcases hσ with h | h <;> rw [h] <;> push_cast
        · rw [one_mul, Complex.exp_pi_mul_I]
        · rw [neg_one_mul, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [h3]
      ring
    linear_combination (ρ : ℂ) * h1
  have fold : D.planar g' = τ * conj (D.planar g) := by
    have hq0 : D.planar q ≠ 0 := fun h => by
      rw [hρ, h, norm_zero] at hρ0
      exact hρ0.false
    have e0 : conj (D.planar q) * (τ * conj (D.planar g)) =
        conj (conj (D.planar p) * D.planar g) := by
      rw [hqp]
      simp only [map_mul, Complex.conj_conj]
      linear_combination D.planar p * conj (D.planar g) * hττ
    have hqg : ⟪q, g'⟫ = 0 := by rw [← M_inner, r₁, ret, o₁]
    have i1 := D.inner_planar q g'
    have i2 := D.inner_planar p g
    rw [hqg] at i1
    rw [o₁] at i2
    rw [ve, ve] at hvol
    refine sub_eq_zero.mp (eq_of_product hq0 ?_ ?_)
    · rw [mul_sub, Complex.sub_re, e0, Complex.conj_re]
      rw [ge, heq] at i1
      linarith
    · rw [mul_sub, Complex.sub_im, e0, Complex.conj_im, hvol]
      ring
  exact ⟨g, g', ψ, φ, χ, ρ, c₁.re, c₁.im, σ, m,
    { norm_p := hpp
      norm_q := hqq
      norm_g := n₁
      orth := o₁
      speed := hρ0
      planar_p := pp
      planar_q := pq
      mem_ψ := by rw [hβν]; exact aψ
      mem_φ := by rw [hβν]; exact aφ
      edge_q := heq
      sign := hσ
      middle := hχ
      optical := by rw [hβν]; exact hm
      side := hside
      planar_g := hgχ
      edge_g := ge
      fold_g := by rw [hβν]; exact fold
      return_q := r₁
      return_g := ret
      return_foot := by rw [hf]; exact r₂
      span := fun w hw => span₁ w (by rw [inner_sub_right, hw, sub_self]) }⟩

end MirrorTriangle

end HearingTetrahedra.Wave.OrbitCover
