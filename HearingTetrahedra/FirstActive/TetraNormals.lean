import HearingTetrahedra.FirstActive.SignedSums
import HearingTetrahedra.FirstActive.Length

/-!
# Altitude normals of a tetrahedron

The variation of an altitude uses the three gradients based at a vertex and its three opposite
edge vectors.  This module constructs that dual frame, derives the width and signed-sum
inequalities, and constructs admissible short triangles.  The case with two orthogonal normal
pairs is retained as a separate product residual.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram
open Module InnerProductGeometry
open scoped RealInnerProductSpace

/-- The three nonbase face gradients at vertex zero. -/
def altitudeNormals (v : Face → Point) : Fin 3 → Point :=
  fun l => grad v l.succ

/-- The three edge vectors from vertex zero. -/
def altitudeVertices (v : Face → Point) : Fin 3 → Point :=
  fun l => v l.succ - v 0

/-- The based normal along the altitude from vertex zero. -/
def altitudeBaseNormal (v : Face → Point) : Point := -grad v 0

/-- The nonbase gradients are dual to the based edge vectors. -/
theorem altitude_normal_inner_vertex {v : Face → Point} (hv : AffineIndependent ℝ v)
    (l m : Fin 3) :
    ⟪altitudeNormals v l, altitudeVertices v m⟫ =
      if l = m then (1 : ℝ) else 0 := by
  have h := bary_sub v l.succ (v m.succ) (v 0)
  rw [bary_vertex v hv, bary_vertex v hv] at h
  simp only [altitudeNormals, altitudeVertices]
  rw [← h]
  by_cases hlm : l = m
  · subst m; simp
  · simp [hlm, Fin.succ_ne_zero]

/-- The based altitude is the sum of the three nonbase gradients. -/
theorem altitudeBaseNormal_eq_sum (v : Face → Point) :
    altitudeBaseNormal v = ∑ l, altitudeNormals v l := by
  have h := grad_sum v
  rw [Fin.sum_univ_four] at h
  have hs0 : (Fin.succ 0 : Face) = 1 := by decide
  have hs1 : (Fin.succ 1 : Face) = 2 := by decide
  have hs2 : (Fin.succ 2 : Face) = 3 := by decide
  have ha : grad v 0 + (grad v 1 + grad v 2 + grad v 3) = 0 := by rw [← h]; module
  have h0 : grad v 0 = -(grad v 1 + grad v 2 + grad v 3) := eq_neg_of_add_eq_zero_left ha
  unfold altitudeBaseNormal altitudeNormals
  rw [Fin.sum_univ_three, hs0, hs1, hs2, h0]
  module

/-- The three based edge vectors are linearly independent. -/
theorem linearIndependent_altitudeVertices {v : Face → Point}
    (hv : AffineIndependent ℝ v) : LinearIndependent ℝ (altitudeVertices v) := by
  apply linearIndependent_of_dual (P := altitudeNormals v)
  intro l m
  rw [real_inner_comm]
  simpa only [eq_comm] using altitude_normal_inner_vertex hv m l

/-- A basis formed by the three based edge vectors. -/
def altitudeVertexBasis {v : Face → Point} (hv : AffineIndependent ℝ v) :
    Basis (Fin 3) ℝ Point :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_altitudeVertices hv)
    (by simp)

/-- Height one at the base vertex normalizes the based altitude. -/
theorem norm_altitudeBaseNormal {v : Face → Point} (hh : altitude v 0 = 1) :
    ‖altitudeBaseNormal v‖ = 1 := by
  have h := congrArg (fun x : ℝ => x⁻¹) hh
  simp only [altitude, inv_inv, inv_one] at h
  simp [altitudeBaseNormal, h]

/-- If the height is one and every opposite width is at least one, each
complementary normal pair has norm at most one. -/
theorem norm_base_sub_altitudeNormal_le_one {v : Face → Point}
    (hv : AffineIndependent ℝ v) (hw : 1 ≤ width v) (l : Fin 3) :
    ‖altitudeBaseNormal v - altitudeNormals v l‖ ≤ 1 := by
  have hz : (0 : Face) ≠ l.succ := (Fin.succ_ne_zero l).symm
  have hb := hw.trans (width_le_pair v 0 l.succ hz)
  have hp := pairWidth_pos v hv 0 l.succ hz
  rw [pairWidth, inv_pos] at hp
  rw [pairWidth, ← one_div] at hb
  have hb' := (le_div_iff₀ hp).mp hb
  simp only [one_mul] at hb'
  simpa only [altitudeBaseNormal, altitudeNormals, sub_eq_add_neg, ← neg_add, norm_neg] using hb'

/-- All three nonbase gradients are nonzero, with positive normal length. -/
theorem altitudeNormal_pos {v : Face → Point} (hv : AffineIndependent ℝ v) (l : Fin 3) :
    0 < ‖altitudeNormals v l‖ := by
  rw [norm_pos_iff]
  intro hz
  have h := altitude_normal_inner_vertex hv l l
  rw [hz, inner_zero_left] at h
  norm_num at h

/-- At height one, the width inequalities make every normal projection
strictly positive. -/
theorem inner_base_altitudeNormal_pos {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hh : altitude v 0 = 1) (hw : 1 ≤ width v) (l : Fin 3) :
    0 < ⟪altitudeBaseNormal v, altitudeNormals v l⟫ := by
  have hc := twice_slack_le_norm_sq (norm_altitudeBaseNormal hh)
    (norm_base_sub_altitudeNormal_le_one hv hw l)
  have hp := sq_pos_of_pos (altitudeNormal_pos hv l)
  dsimp only [normalSlack] at hc
  nlinarith

/-- Barycentric coordinates of a point displaced from vertex zero are the
pairings with the based normals. -/
theorem bary_succ_vadd_altitudeNormals {v : Face → Point} (hv : AffineIndependent ℝ v)
    (r : Point) (l : Fin 3) :
    bary v l.succ (v 0 + r) = ⟪altitudeNormals v l, r⟫ := by
  have h := bary_sub v l.succ (v 0 + r) (v 0)
  simp only [bary_vertex v hv, Fin.succ_ne_zero, if_false, sub_zero,
    add_sub_cancel_left] at h
  simpa only [altitudeNormals, sub_zero] using h

/-- The base barycentric coordinate of a displaced point is one minus its
pairing with the based altitude. -/
theorem bary_zero_vadd_altitudeBaseNormal {v : Face → Point}
    (hv : AffineIndependent ℝ v) (r : Point) :
    bary v 0 (v 0 + r) = 1 - ⟪altitudeBaseNormal v, r⟫ := by
  have h := bary_sub v 0 (v 0 + r) (v 0)
  simp only [bary_vertex v hv, if_pos, add_sub_cancel_left] at h
  simp only [altitudeBaseNormal, inner_neg_left]
  linarith

/-- The point defined by a positive normal projection has nonnegative
barycentric coordinate at the corresponding nonbase face. -/
theorem bary_succ_base_nonneg {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hh : altitude v 0 = 1) (hw : 1 ≤ width v) (l : Fin 3) :
    0 ≤ bary v l.succ (v 0 + altitudeBaseNormal v) := by
  rw [bary_succ_vadd_altitudeNormals hv, real_inner_comm]
  exact (inner_base_altitudeNormal_pos hv hh hw l).le

/-- A width certificate together with a nonzero dot product gives nonimage
angles through the gradient cosine formula. -/
theorem dihedral_eq_pi_sub_angle_grad {v : Face → Point} (hv : AffineIndependent ℝ v)
    (a b : Face) : dihedral v a b = Real.pi - angle (grad v a) (grad v b) := by
  rw [dihedral, grad, grad, angle_smul_smul (inv_ne_zero (signedContent_ne_zero v hv))]

/-- The interior dihedral cosine is the negative normalized gradient pairing. -/
theorem cos_dihedral_grad {v : Face → Point} (hv : AffineIndependent ℝ v)
    (a b : Face) :
    Real.cos (dihedral v a b) = -⟪grad v a, grad v b⟫ / (‖grad v a‖ * ‖grad v b‖) := by
  rw [dihedral_eq_pi_sub_angle_grad hv, Real.cos_pi_sub, cos_angle]
  simp only [neg_div]

/-- Either an obtuse opening or the strict cosine bounds between one third
and one half of a turn serve as a dot-product active-angle certificate. -/
def DotAngleCertificate (B : Fin 3 → Point) (j k : Fin 3) : Prop :=
  0 < ⟪B j, B k⟫ ∨
    (⟪B j, B k⟫ < 0 ∧ 4 * ⟪B j, B k⟫ ^ 2 < ‖B j‖ ^ 2 * ‖B k‖ ^ 2)

/-- A signed direction with all signs needed on the two complementary
coordinates and a certificate for the opposite edge. -/
def SignedVariation (B : Fin 3 → Point) (n : Point) (i j k : Fin 3) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 0 < normalSlack B n i ∧
    0 < ⟪B i, oppositeDirection B n i⟫ ∧
    (∀ l, l ≠ i → ⟪B l, oppositeDirection B n i⟫ < 0) ∧ DotAngleCertificate B j k

/-- Two zero off-diagonal pairings at one normal record the product residual. -/
def TwoRightDots (B : Fin 3 → Point) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ⟪B i, B j⟫ = 0 ∧ ⟪B i, B k⟫ = 0

/-- An angle strictly above a third of a turn and different from a right
angle cannot be an image angle. -/
theorem not_imageAngle_of_gt_third {θ : ℝ} (hm : θ ∈ Set.Ioo 0 Real.pi)
    (hθ : Real.pi / 3 < θ) (hright : θ ≠ Real.pi / 2) : ¬ ImageAngle θ := by
  rintro ⟨N, hN, hθN⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : N ≠ 1 := by
    intro h
    subst N
    norm_num at hθN
    linarith [hm.2]
  have hN2 : N ≠ 2 := by
    intro h
    subst N
    norm_num at hθN
    exact hright hθN
  have hN3 : 3 ≤ N := by omega
  have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hdiv : Real.pi / N ≤ Real.pi / 3 := by
    apply (div_le_div_iff₀ hN0 (by norm_num : (0 : ℝ) < 3)).mpr
    nlinarith [Real.pi_pos]
  rw [← hθN] at hdiv
  linarith

/-- A nondegenerate edge with obtuse cosine or acute cosine below one half
has an active opening. -/
theorem activeEdge_of_cos_certificate {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b : Face} (hab : a ≠ b)
    (hc : Real.cos (dihedral v a b) < 0 ∨
      (0 < Real.cos (dihedral v a b) ∧ Real.cos (dihedral v a b) < 1 / 2)) :
    ActiveEdge v a b := by
  have hm := dihedral_mem_Ioo v hv a b hab
  have hthird : Real.pi / 3 < dihedral v a b := by
    by_contra! hle
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hm.1.le
      (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) hle
    rw [Real.cos_pi_div_three] at hcos
    rcases hc with hc | hc <;> linarith
  have hright : dihedral v a b ≠ Real.pi / 2 := by
    intro he
    rw [he, Real.cos_pi_div_two] at hc
    rcases hc with hc | hc <;> linarith
  exact ⟨hab, not_imageAngle_of_gt_third hm hthird hright⟩

/-- Convert a dot-product angle certificate into an active nonbase edge. -/
theorem activeEdge_of_dotAngleCertificate {v : Face → Point} (hv : AffineIndependent ℝ v)
    {B : Fin 3 → Point} {j k : Fin 3} (hjk : j ≠ k)
    (hB : ∀ l, 0 < ‖B l‖) (hc : DotAngleCertificate B j k)
    (hgrad : B = altitudeNormals v) : ActiveEdge v j.succ k.succ := by
  subst B
  apply activeEdge_of_cos_certificate hv (by simpa using hjk)
  rw [show Real.cos (dihedral v j.succ k.succ) =
      -⟪altitudeNormals v j, altitudeNormals v k⟫ /
        (‖altitudeNormals v j‖ * ‖altitudeNormals v k‖) from
    cos_dihedral_grad hv j.succ k.succ]
  have hp : 0 < ‖altitudeNormals v j‖ * ‖altitudeNormals v k‖ := mul_pos (hB j) (hB k)
  rcases hc with hc | ⟨hc, hs⟩
  · exact Or.inl (div_neg_of_neg_of_pos (neg_neg_iff_pos.mpr hc) hp)
  · refine Or.inr ⟨div_pos (neg_pos.mpr hc) hp, (div_lt_iff₀ hp).mpr ?_⟩
    rw [← mul_pow] at hs
    nlinarith [hp.le]

/-- Among three indices, an index different from the first is one of the
other two. -/
theorem eq_of_ne_fin3 {i j k l : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hl : l ≠ i) : l = j ∨ l = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all

/-- The midpoint slack is the negative sum of the two complementary dots. -/
theorem normalSlack_eq_neg_dots {B : Fin 3 → Point} {n : Point} (hn : n = ∑ m, B m)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    normalSlack B n i = -⟪B i, B j⟫ - ⟪B i, B k⟫ := by
  rw [hn]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [normalSlack, Fin.sum_univ_three, inner_add_left,
      real_inner_comm (B 0) (B 1), real_inner_comm (B 0) (B 2),
      real_inner_comm (B 1) (B 2)] <;> ring

/-- Pairing a different normal with a supported opposite direction gives
twice the corresponding dot minus its normal projection. -/
theorem inner_other_oppositeDirection {B : Fin 3 → Point} {n : Point} (i l : Fin 3) :
    ⟪B l, oppositeDirection B n i⟫ = 2 * ⟪B l, B i⟫ - ⟪n, B l⟫ := by
  rw [oppositeDirection, inner_sub_right, real_inner_smul_right, real_inner_comm (B l) n]

/-- The sign assignment supported at one index represents its doubled normal
minus the based altitude. -/
theorem oppositeDirection_eq_signedSum {B : Fin 3 → Point} {n : Point}
    (hn : n = ∑ m, B m) (i : Fin 3) :
    oppositeDirection B n i = signedSum B (fun l => if l = i then 1 else -1) := by
  unfold oppositeDirection signedSum
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp
  all_goals
    conv_lhs => rw [hn, Fin.sum_univ_three]
    module

/-- Every one-or-minus-one signed sum has the length either of the altitude
or of one of its three supported opposite directions. -/
theorem norm_signedSum_pm {B : Fin 3 → Point} {n : Point} (hn : n = ∑ m, B m)
    (s : Fin 3 → ℝ) (hs : ∀ l, s l = 1 ∨ s l = -1) :
    ‖signedSum B s‖ = ‖n‖ ∨ ∃ l, ‖signedSum B s‖ = ‖oppositeDirection B n l‖ := by
  rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2
  · have he : signedSum B s = n := by
      simp only [signedSum, Fin.sum_univ_three, h0, h1, h2, one_smul]
      simpa only [Fin.sum_univ_three] using hn.symm
    exact Or.inl (by rw [he])
  · have he : signedSum B s = -oppositeDirection B n 2 := by
      unfold signedSum oppositeDirection
      simp only [Fin.sum_univ_three, h0, h1, h2, one_smul, neg_smul]
      conv_rhs => rw [hn, Fin.sum_univ_three]
      module
    exact Or.inr ⟨2, by rw [he, norm_neg]⟩
  · have he : signedSum B s = -oppositeDirection B n 1 := by
      unfold signedSum oppositeDirection
      simp only [Fin.sum_univ_three, h0, h1, h2, one_smul, neg_smul]
      conv_rhs => rw [hn, Fin.sum_univ_three]
      module
    exact Or.inr ⟨1, by rw [he, norm_neg]⟩
  · have he : signedSum B s = oppositeDirection B n 0 := by
      unfold signedSum oppositeDirection
      simp only [Fin.sum_univ_three, h0, h1, h2, one_smul, neg_smul]
      conv_rhs => rw [hn, Fin.sum_univ_three]
      module
    exact Or.inr ⟨0, by rw [he]⟩
  · have he : signedSum B s = -oppositeDirection B n 0 := by
      unfold signedSum oppositeDirection
      simp only [Fin.sum_univ_three, h0, h1, h2, one_smul, neg_smul]
      conv_rhs => rw [hn, Fin.sum_univ_three]
      module
    exact Or.inr ⟨0, by rw [he, norm_neg]⟩
  · have he : signedSum B s = oppositeDirection B n 1 := by
      unfold signedSum oppositeDirection
      simp only [Fin.sum_univ_three, h0, h1, h2, one_smul, neg_smul]
      conv_rhs => rw [hn, Fin.sum_univ_three]
      module
    exact Or.inr ⟨1, by rw [he]⟩
  · have he : signedSum B s = oppositeDirection B n 2 := by
      unfold signedSum oppositeDirection
      simp only [Fin.sum_univ_three, h0, h1, h2, one_smul, neg_smul]
      conv_rhs => rw [hn, Fin.sum_univ_three]
      module
    exact Or.inr ⟨2, by rw [he]⟩
  · have he : signedSum B s = -n := by
      unfold signedSum
      simp only [Fin.sum_univ_three, h0, h1, h2, neg_smul]
      conv_rhs => rw [hn, Fin.sum_univ_three]
      module
    exact Or.inl (by rw [he, norm_neg])

/-- A supported direction with positive largest slack is longest among all
signed sums and carries its supported plus-one sign assignment. -/
theorem longest_supportedDirection {B : Fin 3 → Point} {n : Point}
    (hn : n = ∑ m, B m) (hnorm : ‖n‖ = 1) {i : Fin 3}
    (hpos : 0 < normalSlack B n i) (hmax : ∀ l, normalSlack B n l ≤ normalSlack B n i) :
    let s := fun l => if l = i then (1 : ℝ) else -1
    oppositeDirection B n i = signedSum B s ∧
      (∀ t : Fin 3 → ℝ, (∀ l, t l = 1 ∨ t l = -1) →
        ‖signedSum B t‖ ≤ ‖signedSum B s‖) ∧
      (∀ l, s l = 1 ∨ l ≠ i ∧ s l = -1) ∧ s i = 1 := by
  let s := fun l => if l = i then (1 : ℝ) else -1
  have he : oppositeDirection B n i = signedSum B s := oppositeDirection_eq_signedSum hn i
  have hs : ∀ l, s l = 1 ∨ s l = -1 := by
    intro l
    dsimp only [s]
    split_ifs <;> simp
  have hc : 0 ≤ 1 + 4 * normalSlack B n i := by nlinarith
  have hlong : ∀ t : Fin 3 → ℝ, (∀ l, t l = 1 ∨ t l = -1) →
      ‖signedSum B t‖ ≤ ‖signedSum B s‖ := by
    intro t ht
    have hsq : ‖signedSum B t‖ ^ 2 ≤ ‖signedSum B s‖ ^ 2 := by
      rcases norm_signedSum_pm hn t ht with ht' | ⟨l, ht'⟩
      · rw [ht', ← he, oppositeDirection_norm_sq hnorm i, hnorm]
        nlinarith
      · rw [ht', ← he, oppositeDirection_norm_sq hnorm i, oppositeDirection_norm_sq hnorm l]
        have hl := hmax l
        nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hsi : s i = 1 := by simp [s]
  exact ⟨he, hlong, fun l => by
    by_cases hl : l = i
    · subst l; exact Or.inl hsi
    · exact Or.inr ⟨hl, by simp [hl]⟩, hsi⟩

/-- Strictly acute cosine bounds follow when one squared normal strictly
exceeds twice the negative dot and the other weakly exceeds it, in either order. -/
theorem dotAngleCertificate_of_norm_sq_bounds {B : Fin 3 → Point} {j k : Fin 3}
    (he : ⟪B j, B k⟫ < 0)
    (hb : 2 * (-⟪B j, B k⟫) < ‖B j‖ ^ 2 ∧ 2 * (-⟪B j, B k⟫) ≤ ‖B k‖ ^ 2 ∨
      2 * (-⟪B j, B k⟫) ≤ ‖B j‖ ^ 2 ∧ 2 * (-⟪B j, B k⟫) < ‖B k‖ ^ 2) :
    DotAngleCertificate B j k := by
  refine Or.inr ⟨he, ?_⟩
  have hy : 0 < -⟪B j, B k⟫ := neg_pos.mpr he
  have hsq : 4 * ⟪B j, B k⟫ ^ 2 < ‖B j‖ ^ 2 * ‖B k‖ ^ 2 := by
    rcases hb with ⟨hbj, hbk⟩ | ⟨hbj, hbk⟩
    · have hbj0 : 0 < ‖B j‖ ^ 2 := by nlinarith
      have h₁ := mul_lt_mul_of_pos_right hbj (by positivity : 0 < 2 * (-⟪B j, B k⟫))
      have h₂ := mul_le_mul_of_nonneg_left hbk (sq_nonneg ‖B j‖)
      nlinarith only [h₁, h₂]
    · have hbj0 : 0 < ‖B j‖ ^ 2 := by nlinarith
      have h₁ := mul_le_mul_of_nonneg_right hbj (by positivity : 0 ≤ 2 * (-⟪B j, B k⟫))
      have h₂ := mul_lt_mul_of_pos_left hbk hbj0
      nlinarith only [h₁, h₂]
  exact hsq

/-- In the all-negative branch, both complementary width inequalities are
strict enough to make the opposite edge active. -/
theorem dotAngleCertificate_of_all_negative {B : Fin 3 → Point} {n : Point}
    (hn : n = ∑ m, B m) (hnorm : ‖n‖ = 1)
    (hw : ∀ l, ‖n - B l‖ ≤ 1) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (heij : ⟪B i, B j⟫ < 0) (heik : ⟪B i, B k⟫ < 0) (hejk : ⟪B j, B k⟫ < 0) :
    DotAngleCertificate B j k := by
  have hcj := normalSlack_eq_neg_dots hn (i := j) (j := i) (k := k) (Ne.symm hij) hjk hik
  have hck := normalSlack_eq_neg_dots hn (i := k) (j := i) (k := j) (Ne.symm hik) (Ne.symm hjk) hij
  have hwj := twice_slack_le_norm_sq hnorm (hw j)
  have hwk := twice_slack_le_norm_sq hnorm (hw k)
  rw [real_inner_comm (B i) (B j)] at hcj
  rw [real_inner_comm (B i) (B k), real_inner_comm (B j) (B k)] at hck
  rw [hcj] at hwj
  rw [hck] at hwk
  apply dotAngleCertificate_of_norm_sq_bounds hejk
  left
  constructor <;> nlinarith

/-- Excluding two right dots at one normal produces a signed altitude
variation with an active-angle certificate; otherwise that product residual
is returned explicitly. -/
theorem exists_signedVariationOr_twoRightDots {B : Fin 3 → Point} {n : Point}
    (hn : n = ∑ m, B m) (hnorm : ‖n‖ = 1)
    (hB : ∀ l, 0 < ‖B l‖) (hu : ∀ l, 0 < ⟪n, B l⟫)
    (hw : ∀ l, ‖n - B l‖ ≤ 1)
    (hpos : ∃ l, 0 < normalSlack B n l) :
    (∃ i j k, SignedVariation B n i j k) ∨ TwoRightDots B := by
  obtain ⟨i, hmax⟩ := Finite.exists_max (normalSlack B n)
  have hipos : 0 < normalSlack B n i := by
    obtain ⟨l, hl⟩ := hpos
    exact hl.trans_le (hmax l)
  obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have eij_le : ⟪B i, B j⟫ ≤ ⟪B j, B k⟫ := by
    have hsub := slack_sub_right hn hij hik hjk
    have hm := hmax k
    nlinarith
  have eik_le : ⟪B i, B k⟫ ≤ ⟪B j, B k⟫ := by
    have hsub := slack_sub_left hn hij hik hjk
    have hm := hmax j
    nlinarith
  have standardVariation (hc : DotAngleCertificate B j k) :
      ∃ i j k, SignedVariation B n i j k := by
    let signs := fun l => if l = i then (1 : ℝ) else -1
    have he : oppositeDirection B n i = signedSum B signs := oppositeDirection_eq_signedSum hn i
    have hsign : ∀ l, signs l = 1 ∨ signs l = -1 := by
      intro l
      dsimp only [signs]
      split_ifs <;> simp
    have hlong := (longest_supportedDirection hn hnorm hipos hmax).2.1
    refine ⟨i, j, k, hij, hik, hjk, hipos, ?_, ?_, hc⟩
    · exact positive_oppositeDirection_of_longest i (hB i) signs he hlong hsign (by simp [signs])
    · intro l hli
      exact negative_oppositeDirection_of_longest i l (hB l) signs he hlong hsign
        (by simp [signs, hli])
  by_cases hjkpos : 0 < ⟪B j, B k⟫
  · exact Or.inl (standardVariation (Or.inl hjkpos))
  by_cases hjkneg : ⟪B j, B k⟫ < 0
  · have heij : ⟪B i, B j⟫ < 0 := lt_of_le_of_lt eij_le hjkneg
    have heik : ⟪B i, B k⟫ < 0 := lt_of_le_of_lt eik_le hjkneg
    exact Or.inl (standardVariation
      (dotAngleCertificate_of_all_negative hn hnorm hw hij hik hjk heij heik hjkneg))
  have hjk0 : ⟪B j, B k⟫ = 0 := le_antisymm (le_of_not_gt hjkpos) (le_of_not_gt hjkneg)
  by_cases heij0 : ⟪B i, B j⟫ = 0
  · exact Or.inr ⟨j, i, k, (Ne.symm hij), hjk, hik, by rw [real_inner_comm]; exact heij0, hjk0⟩
  by_cases heik0 : ⟪B i, B k⟫ = 0
  · exact Or.inr ⟨k, i, j, (Ne.symm hik), (Ne.symm hjk), hij, by rw [real_inner_comm]; exact heik0,
      by rw [real_inner_comm]; exact hjk0⟩
  have heij : ⟪B i, B j⟫ < 0 := lt_of_le_of_ne (eij_le.trans_eq hjk0) heij0
  have heik : ⟪B i, B k⟫ < 0 := lt_of_le_of_ne (eik_le.trans_eq hjk0) heik0
  refine Or.inl ⟨j, i, k, (Ne.symm hij), hjk, hik, ?_, ?_, ?_, ?_⟩
  · have hc := normalSlack_eq_neg_dots hn (i := j) (j := i) (k := k) (Ne.symm hij) hjk hik
    rw [real_inner_comm (B i) (B j), hjk0] at hc
    nlinarith
  · rw [inner_oppositeDirection]
    have hc := normalSlack_eq_neg_dots hn (i := j) (j := i) (k := k) (Ne.symm hij) hjk hik
    rw [real_inner_comm (B i) (B j), hjk0] at hc
    have hb := sq_pos_of_pos (hB j)
    nlinarith
  · intro l hlj
    have hl : l = i ∨ l = k := eq_of_ne_fin3 (Ne.symm hij) hjk hik hlj
    rw [inner_other_oppositeDirection]
    rcases hl with hl | hl
    · rw [hl]
      nlinarith [hu i, real_inner_comm (B i) (B j)]
    · rw [hl, real_inner_comm (B j) (B k), hjk0]
      nlinarith [hu k]
  · have hci := normalSlack_eq_neg_dots hn hij hik hjk
    have hck := normalSlack_eq_neg_dots hn (i := k) (j := i) (k := j)
      (Ne.symm hik) (Ne.symm hjk) hij
    have hw_i := twice_slack_le_norm_sq hnorm (hw i)
    have hw_k := twice_slack_le_norm_sq hnorm (hw k)
    rw [real_inner_comm (B i) (B k), real_inner_comm (B j) (B k), hjk0] at hck
    rw [hci] at hw_i
    rw [hck] at hw_k
    apply dotAngleCertificate_of_norm_sq_bounds heik
    left
    constructor <;> nlinarith

/-- The standard square-root estimate used for the small-scale perimeter. -/
theorem sqrt_one_add_le_half_altitude {x : ℝ} (hx : -1 ≤ x) :
    Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith : 0 ≤ 1 + x / 2)).mp
  rw [Real.sq_sqrt (by linarith : 0 ≤ 1 + x)]
  nlinarith only [sq_nonneg x]

/-- The same quadratic estimate bounds a displacement at every nonnegative scale. -/
theorem norm_altitude_displacement_le {n r : Point} (hn : ‖n‖ = 1)
    {ε : ℝ} (he : 0 ≤ ε) :
    ‖n - ε • r‖ ≤ 1 - ε * ⟪n, r⟫ + ε ^ 2 * ‖r‖ ^ 2 / 2 := by
  let x := -2 * ε * ⟪n, r⟫ + ε ^ 2 * ‖r‖ ^ 2
  have habs : |⟪n, r⟫| ≤ ‖r‖ := by
    simpa only [hn, one_mul] using abs_real_inner_le_norm n r
  have hx : -1 ≤ x := by
    have hup : ⟪n, r⟫ ≤ ‖r‖ := le_trans (le_abs_self _) habs
    have hmul : ε * ⟪n, r⟫ ≤ ε * ‖r‖ := mul_le_mul_of_nonneg_left hup he
    dsimp only [x]
    nlinarith only [hmul, sq_nonneg (ε * ‖r‖ - 1)]
  have hsq : ‖n - ε • r‖ ^ 2 = 1 + x := by
    rw [norm_sub_sq_real, hn, norm_smul, Real.norm_eq_abs, abs_of_nonneg he,
      real_inner_smul_right]
    dsimp only [x]
    ring
  calc
    ‖n - ε • r‖ = Real.sqrt (1 + x) := by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ 1 + x / 2 := sqrt_one_add_le_half_altitude hx
    _ = _ := by dsimp only [x]; ring

/-- Any positive upper bound admits a smaller scale with both the altitude
perimeter deficit and the desired barycentric smallness. -/
theorem exists_small_altitude_triangle_lt_two {n p q : Point} (hn : ‖n‖ = 1)
    (h : ‖p - q‖ < ⟪n, p + q⟫) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ altitudePerimeter n p q ε < 2 := by
  let δ := ⟪n, p + q⟫ - ‖p - q‖
  let K := (‖p‖ ^ 2 + ‖q‖ ^ 2) / 2
  have hδ : 0 < δ := sub_pos.mpr h
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let ε := min η (δ / (2 * (K + 1)))
  have he : 0 < ε := lt_min hη (div_pos hδ (by positivity))
  have heη : ε ≤ η := min_le_left _ _
  have heK : ε * K < δ := by
    by_cases hK0 : K = 0
    · rw [hK0, mul_zero]
      exact hδ
    · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
      have helt : ε < δ / (2 * K) := (min_le_right _ _).trans_lt (by
        apply (div_lt_div_iff_of_pos_left hδ (by positivity) (by positivity)).mpr
        nlinarith)
      have heK' := (lt_div_iff₀ (by positivity : 0 < 2 * K)).mp helt
      nlinarith [heK']

  have hleft : dist n (ε • p) ≤ 1 - ε * ⟪n, p⟫ + ε ^ 2 * ‖p‖ ^ 2 / 2 := by
    rw [dist_eq_norm]
    exact norm_altitude_displacement_le hn he.le
  have hright : dist (ε • q) n ≤ 1 - ε * ⟪n, q⟫ + ε ^ 2 * ‖q‖ ^ 2 / 2 := by
    rw [dist_comm, dist_eq_norm]
    exact norm_altitude_displacement_le hn he.le
  have hmiddle : dist (ε • p) (ε • q) = ε * ‖p - q‖ := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg he.le]
  have hsum : altitudePerimeter n p q ε ≤ 2 - ε * δ + ε ^ 2 * K := by
    dsimp only [altitudePerimeter]
    rw [hmiddle]
    dsimp only [δ, K]
    rw [inner_add_right]
    linarith only [hleft, hright]
  have hlt : ε ^ 2 * K < ε * δ := by nlinarith only [he, heK]
  exact ⟨ε, he, heη, hsum.trans_lt (by linarith only [hlt])⟩

/-- The scaled dual-vertex point used on the marked opposite edge. -/
def variationP (B P : Fin 3 → Point) (z : Point) (i : Fin 3) : Point :=
  ⟪B i, z⟫ • P i

/-- The complementary dual-vertex point used on the supported face. -/
def variationQ (B P : Fin 3 → Point) (z : Point) (i : Fin 3) : Point :=
  -∑ l ∈ Finset.univ.erase i, ⟪B l, z⟫ • P l

/-- Normal coordinates of the marked edge displacement. -/
theorem inner_variationP {B P : Fin 3 → Point} (z : Point) (i l : Fin 3)
    (hdual : ∀ a b, ⟪B a, P b⟫ = if a = b then (1 : ℝ) else 0) :
    ⟪B l, variationP B P z i⟫ = if l = i then ⟪B i, z⟫ else 0 := by
  rw [variationP, real_inner_smul_right, hdual]
  split_ifs <;> simp

/-- Normal coordinates of the complementary face displacement. -/
theorem inner_variationQ {B P : Fin 3 → Point} (z : Point) (i l : Fin 3)
    (hdual : ∀ a b, ⟪B a, P b⟫ = if a = b then (1 : ℝ) else 0) :
    ⟪B l, variationQ B P z i⟫ = if l = i then 0 else -⟪B l, z⟫ := by
  by_cases hl : l = i
  · subst l
    simp only [variationQ, inner_neg_right, inner_sum, real_inner_smul_right, hdual,
      ite_true, neg_eq_zero]
    have hz : (∑ m ∈ Finset.univ.erase i, ⟪B m, z⟫ * (if i = m then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      rw [if_neg (Ne.symm (Finset.mem_erase.mp hm).1), mul_zero]
    rw [hz]
  · simp only [variationQ, inner_neg_right, inner_sum, real_inner_smul_right, hdual,
      if_neg hl]
    rw [Finset.sum_eq_single l]
    · simp only [ite_true, mul_one]
    · intro m _ hm
      rw [if_neg (Ne.symm hm), mul_zero]
    · exact fun h => (h (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)).elim

/-- The normalized altitude point is interior to its base face. -/
theorem inside_altitudeBaseNormal {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hh : altitude v 0 = 1) (hw : 1 ≤ width v) :
    Inside v (v 0 + altitudeBaseNormal v) := by
  intro a
  refine Fin.cases ?_ (fun l => ?_) a
  · rw [bary_zero_vadd_altitudeBaseNormal hv, real_inner_self_eq_norm_sq,
      norm_altitudeBaseNormal hh]
    norm_num
  · exact bary_succ_base_nonneg hv hh hw l

/-- A signed altitude variation produces an admissible triangle below twice
the normalized altitude at its active nonbase edge. -/
theorem exists_feasibleTriangle_lt_two_of_signedVariation {v : Face → Point}
    (hv : AffineIndependent ℝ v) (hh : altitude v 0 = 1) (hw : 1 ≤ width v) {i j k : Fin 3}
    (hc : SignedVariation (altitudeNormals v) (altitudeBaseNormal v) i j k)
    (hact : ActiveEdge v j.succ k.succ) :
    ∃ t : Triple, FeasibleTriangle v t ∧ trianglePerimeter t < 2 := by
  rcases hc with ⟨hij, hik, hjk, hCi, hii, hother, _⟩
  let B := altitudeNormals v
  let P := altitudeVertices v
  let n := altitudeBaseNormal v
  let z := oppositeDirection B n i
  let p := variationP B P z i
  let q := variationQ B P z i
  have hn : n = ∑ l, B l := altitudeBaseNormal_eq_sum v
  have hnn : ‖n‖ = 1 := norm_altitudeBaseNormal hh
  have hdual : ∀ a b, ⟪B a, P b⟫ = if a = b then (1 : ℝ) else 0 :=
    altitude_normal_inner_vertex hv
  obtain ⟨hpq, hsum⟩ := dual_displacement (altitudeVertexBasis hv) hn hdual
      (i := i) (z := z)
  have hsmall : ‖p - q‖ < ⟪n, p + q⟫ := by
    change p - q = z at hpq
    rw [hpq]
    change ⟪n, p + q⟫ = ⟪2 • B i - n, z⟫ at hsum
    rw [hsum]
    have hzdef : 2 • B i - n = z := by
      dsimp only [z, oppositeDirection]
      simp only [two_smul ℝ, two_smul ℕ]
    rw [hzdef, real_inner_self_eq_norm_sq]
    have hz := oppositeDirection_norm_sq (B := B) hnn i
    change ‖z‖ ^ 2 = 1 + 4 * normalSlack B n i at hz
    nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
  let D := ‖p‖ + ‖q‖ + 1
  have hD : 0 < D := by dsimp only [D]; positivity
  obtain ⟨ε, he, heD, hperim⟩ := exists_small_altitude_triangle_lt_two hnn hsmall
    (show 0 < D⁻¹ from inv_pos.mpr hD)
  have hscale : ε * D ≤ 1 := by
    calc
      ε * D ≤ D⁻¹ * D := mul_le_mul_of_nonneg_right heD hD.le
      _ = 1 := inv_mul_cancel₀ hD.ne'
  have hsmallInner (r : Point) (hr : ‖r‖ < D) : ε * ⟪n, r⟫ < 1 := by
    have habs : |⟪n, r⟫| ≤ ‖r‖ := by
      simpa only [hnn, one_mul] using abs_real_inner_le_norm n r
    have hle : ⟪n, r⟫ ≤ |⟪n, r⟫| := le_abs_self _
    have hmul := mul_le_mul_of_nonneg_left (hle.trans habs) he.le
    have hrlt : ε * ‖r‖ < ε * D := mul_lt_mul_of_pos_left hr he
    nlinarith
  have hpD : ‖p‖ < D := by dsimp only [D]; nlinarith [norm_nonneg q]
  have hqD : ‖q‖ < D := by dsimp only [D]; nlinarith [norm_nonneg p]
  have hip : ε * ⟪n, p⟫ < 1 := hsmallInner p hpD
  have hiq : ε * ⟪n, q⟫ < 1 := hsmallInner q hqD
  let X := v 0 + ε • p
  let Y := v 0 + ε • q
  let Z := v 0 + n
  have hX : Inside v X := by
    intro a
    refine Fin.cases ?_ (fun l => ?_) a
    · rw [bary_zero_vadd_altitudeBaseNormal hv, real_inner_smul_right]
      nlinarith
    · rw [bary_succ_vadd_altitudeNormals hv, real_inner_smul_right]
      change 0 ≤ ε * ⟪B l, p⟫
      rw [inner_variationP z i l hdual]
      split_ifs with hl
      · subst l
        exact mul_nonneg he.le hii.le
      · exact mul_nonneg he.le le_rfl
  have hY : Inside v Y := by
    intro a
    refine Fin.cases ?_ (fun l => ?_) a
    · rw [bary_zero_vadd_altitudeBaseNormal hv, real_inner_smul_right]
      nlinarith
    · rw [bary_succ_vadd_altitudeNormals hv, real_inner_smul_right]
      change 0 ≤ ε * ⟪B l, q⟫
      rw [inner_variationQ z i l hdual]
      split_ifs with hl
      · exact mul_nonneg he.le le_rfl
      · exact mul_nonneg he.le (le_of_lt (neg_pos.mpr (hother l hl)))
  have hZ : Inside v Z := inside_altitudeBaseNormal hv hh hw
  have hface (l : Fin 3) :
      bary v l.succ X = if l = i then ε * ⟪B i, z⟫ else 0 := by
    rw [bary_succ_vadd_altitudeNormals hv, real_inner_smul_right]
    change ε * ⟪B l, p⟫ = if l = i then ε * ⟪B i, z⟫ else 0
    rw [inner_variationP z i l hdual]
    split_ifs <;> simp
  have hYi : i.succ ∈ faces v Y := by
    apply mem_faces.mpr
    rw [bary_succ_vadd_altitudeNormals hv, real_inner_smul_right]
    change ε * ⟪B i, q⟫ = 0
    rw [inner_variationQ z i i hdual]
    simp
  have hZ0 : (0 : Face) ∈ faces v Z := by
    apply mem_faces.mpr
    change bary v 0 (v 0 + n) = 0
    rw [bary_zero_vadd_altitudeBaseNormal hv, real_inner_self_eq_norm_sq, hnn]
    norm_num
  have hfour : Four j.succ k.succ i.succ 0 :=
    ⟨by simpa using hjk, by simpa using (Ne.symm hij), Fin.succ_ne_zero j,
      by simpa using (Ne.symm hik), Fin.succ_ne_zero k, Fin.succ_ne_zero i⟩
  have ht : FeasibleTriangle v (X, Y, Z) := by
    apply feasible_of_faces hfour X Y Z hact hX hY hZ
    · exact mem_faces.mpr (by rw [hface j, if_neg (Ne.symm hij)])
    · exact mem_faces.mpr (by rw [hface k, if_neg (Ne.symm hik)])
    · exact hYi
    · exact hZ0
  refine ⟨(X, Y, Z), ht, ?_⟩
  have hlength : trianglePerimeter (X, Y, Z) = altitudePerimeter n p q ε := by
    simp only [trianglePerimeter, altitudePerimeter, X, Y, Z, dist_add_left]
    ring
  rw [hlength]
  exact hperim

/-- A signed variation at a tetrahedral altitude implies a first
active length strictly below two. -/
theorem firstActive_lt_two_of_signedVariation {v : Face → Point}
    (hv : AffineIndependent ℝ v) (hh : altitude v 0 = 1) (hw : 1 ≤ width v) {i j k : Fin 3}
    (hc : SignedVariation (altitudeNormals v) (altitudeBaseNormal v) i j k)
    (hact : ActiveEdge v j.succ k.succ) : firstActive v < 2 := by
  obtain ⟨t, ht, hlt⟩ := exists_feasibleTriangle_lt_two_of_signedVariation hv hh hw hc hact
  obtain ⟨m, hm, he, hmin⟩ := exists_firstActive_minimizer hv ⟨t, ht⟩
  rw [he]
  apply WithTop.coe_lt_coe.mpr
  exact (hmin t ht).trans_lt hlt

/-- Every positive-slack nonproduct altitude case has a signed variation at
an active edge, with the two-right-dot case kept as the other alternative. -/
theorem exists_active_signedVariationOr_twoRightDots {v : Face → Point}
    (hv : AffineIndependent ℝ v) (hh : altitude v 0 = 1) (hw : 1 ≤ width v)
    (hpos : ∃ l, 0 < normalSlack (altitudeNormals v) (altitudeBaseNormal v) l) :
    (∃ i j k, SignedVariation (altitudeNormals v) (altitudeBaseNormal v) i j k ∧
      ActiveEdge v j.succ k.succ) ∨ TwoRightDots (altitudeNormals v) := by
  rcases exists_signedVariationOr_twoRightDots (altitudeBaseNormal_eq_sum v)
    (norm_altitudeBaseNormal hh) (altitudeNormal_pos hv)
    (inner_base_altitudeNormal_pos hv hh hw) (norm_base_sub_altitudeNormal_le_one hv hw) hpos with
    ⟨i, j, k, hc⟩ | hr
  · refine Or.inl ⟨i, j, k, hc, activeEdge_of_dotAngleCertificate hv hc.2.2.1
      (altitudeNormal_pos hv) hc.2.2.2.2.2.2 rfl⟩
  · exact Or.inr hr

/-- The nonproduct altitude comparison, retaining product geometry explicitly. -/
theorem firstActive_lt_two_or_twoRightDots {v : Face → Point}
    (hv : AffineIndependent ℝ v) (hh : altitude v 0 = 1) (hw : 1 ≤ width v)
    (hpos : ∃ l, 0 < normalSlack (altitudeNormals v) (altitudeBaseNormal v) l) :
    firstActive v < 2 ∨ TwoRightDots (altitudeNormals v) := by
  rcases exists_active_signedVariationOr_twoRightDots hv hh hw hpos with
    ⟨i, j, k, hc, hact⟩ | hr
  · exact Or.inl (firstActive_lt_two_of_signedVariation hv hh hw hc hact)
  · exact Or.inr hr

/-- A barycentric gradient is nonzero on a nondegenerate tetrahedron. -/
private theorem face_gradient_ne_zero {v : Face → Point} (hv : AffineIndependent ℝ v) (i : Face) :
    grad v i ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  have h := bary_sub v i (v i) (v j)
  rw [bary_vertex v hv, bary_vertex v hv, if_pos rfl, if_neg hj.symm, sub_zero] at h
  intro hz
  rw [hz, inner_zero_left] at h
  exact one_ne_zero h

/-- The gradients of two orthogonal faces are orthogonal. -/
theorem inner_grad_eq_zero_of_right {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a c : Face} (h : dihedral v a c = Real.pi / 2) :
    ⟪grad v a, grad v c⟫ = 0 := by
  have hh := cos_dihedral_grad hv a c
  rw [h, Real.cos_pi_div_two] at hh
  have hn := mul_ne_zero (norm_pos_iff.mpr (face_gradient_ne_zero hv a)).ne'
    (norm_pos_iff.mpr (face_gradient_ne_zero hv c)).ne'
  have hz := (div_eq_iff hn).mp hh.symm
  simpa using hz

/-- The sine of an angle of a triangle other than a right angle is less than one. -/
theorem sin_lt_one_of_not_right {x : ℝ}
    (hx : x ∈ Set.Ioo 0 Real.pi) (hr : x ≠ Real.pi/2) : Real.sin x < 1 := by
  refine lt_of_le_of_ne (Real.sin_le_one x) ?_
  intro h
  have hcs := Real.sin_sq_add_cos_sq x
  rw [h] at hcs
  have hc : Real.cos x = 0 := by nlinarith only [hcs]
  apply hr
  apply Real.strictAntiOn_cos.injOn
  · exact ⟨hx.1.le,hx.2.le⟩
  · exact ⟨by positivity,by linarith [Real.pi_pos]⟩
  · rw [hc,Real.cos_pi_div_two]

end HearingTetrahedra.FirstActive
