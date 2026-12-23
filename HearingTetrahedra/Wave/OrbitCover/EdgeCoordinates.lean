import HearingTetrahedra.Wave.OrbitCover.EdgePassage
import HearingTetrahedra.TetraGram.Geometry
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal coordinates at an edge of a tetrahedron

At a point of the edge common to two faces the first coordinate direction lies in the first
face, the second is its inner normal and the third is the direction of the edge. In these
coordinates the tetrahedron lies in the sector between azimuth zero and the dihedral angle.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open scoped Topology RealInnerProductSpace ContDiff

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet}

/-- The positions off the edge of the faces `i` and `j` and off the two other faces. -/
def edgeRegion (v : Tet) (i j : Face) : Set Point :=
  {x | (0 < bary v i x ∨ 0 < bary v j x) ∧ ∀ k, k ≠ i → k ≠ j → 0 < bary v k x}

/-- The azimuth of a point of the closed sector of opening `α`. -/
theorem azimuth_mem {α : ℝ} (hα : α ∈ Ioo 0 Real.pi) {z : ℂ} (hz : z ≠ 0) (h1 : 0 ≤ z.im)
    (h2 : 0 ≤ z.re * Real.sin α - z.im * Real.cos α) : z.arg ∈ Icc 0 α := by
  have h3 : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr h1
  refine ⟨h3, ?_⟩
  by_contra h4
  push Not at h4
  have h5 : ‖z‖ * Real.sin (α - z.arg) = z.re * Real.sin α - z.im * Real.cos α := by
    rw [Real.sin_sub]
    have e1 := Complex.norm_mul_cos_arg z
    have e2 := Complex.norm_mul_sin_arg z
    linear_combination Real.sin α * e1 - Real.cos α * e2
  have h6 : Real.sin (α - z.arg) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Complex.arg_le_pi z, hα.1])
  have h7 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  nlinarith

/-- Orthonormal coordinates at an edge. The faces are described by the two inner normals. -/
theorem exists_edgeWedge (hv : AffineIndependent ℝ v) {i j : Face} (hij : i ≠ j) {p : Point}
    (hi : bary v i p = 0) (hj : bary v j p = 0) :
    ∃ D : EdgeWedge v (edgeRegion v i j), D.foot = p ∧ D.ν = Real.pi / dihedral v i j ∧
      grad v i = ‖grad v i‖ • D.b ∧
      grad v j = ‖grad v j‖ • (Real.sin (dihedral v i j) • D.a -
        Real.cos (dihedral v i j) • D.b) ∧
      0 < ‖grad v i‖ ∧ 0 < ‖grad v j‖ ∧ dihedral v i j ∈ Ioo 0 Real.pi ∧
      ⟪D.a, D.a⟫ = 1 ∧ ⟪D.b, D.b⟫ = 1 ∧ ⟪D.a, D.b⟫ = 0 ∧ ⟪D.a, D.e⟫ = 0 ∧ ⟪D.b, D.e⟫ = 0 ∧
      ⟪D.e, D.e⟫ = 1 := by
  have hα : dihedral v i j ∈ Ioo 0 Real.pi := dihedral_mem_Ioo v hv _ _ hij
  set α := dihedral v i j with hαdef
  have hne (k : Face) : grad v k ≠ 0 := by
    intro h
    have h1 := bary_vertex v hv k k
    obtain ⟨l, hl⟩ : ∃ l : Face, l ≠ k := exists_ne k
    have h2 := bary_vertex v hv k l
    rw [if_pos rfl] at h1
    rw [if_neg hl.symm] at h2
    simp only [bary, h, inner_zero_left, add_zero] at h1 h2
    linarith
  have hgi : 0 < ‖grad v i‖ := norm_pos_iff.mpr (hne i)
  have hgj : 0 < ‖grad v j‖ := norm_pos_iff.mpr (hne j)
  have hcos : ⟪grad v i, grad v j⟫ = -(‖grad v i‖ * ‖grad v j‖ * Real.cos α) := by
    have h1 : InnerProductGeometry.angle (grad v i) (grad v j) = Real.pi - α := by
      rw [hαdef, dihedral, sub_sub_cancel]
      unfold grad
      exact InnerProductGeometry.angle_smul_smul (inv_ne_zero (signedContent_ne_zero v hv)) _ _
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, h1, Real.cos_pi_sub]
    ring
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hsc := Real.sin_sq_add_cos_sq α
  let b : Point := ‖grad v i‖⁻¹ • grad v i
  let c : Point := ‖grad v j‖⁻¹ • grad v j
  let a : Point := (Real.sin α)⁻¹ • (c + Real.cos α • b)
  have hbb : ⟪b, b⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp only [b]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgi.ne', one_pow]
  have hcc : ⟪c, c⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp only [c]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgj.ne', one_pow]
  have hbc : ⟪b, c⟫ = -Real.cos α := by
    simp only [b, c, real_inner_smul_left, real_inner_smul_right, hcos]
    field_simp
  have hcb : ⟪c, b⟫ = -Real.cos α := by rw [real_inner_comm, hbc]
  have hab : ⟪a, b⟫ = 0 := by
    simp only [a, real_inner_smul_left, inner_add_left, hbb, hcb]
    ring
  have haa : ⟪a, a⟫ = 1 := by
    simp only [a, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      hbb, hcb, hbc, hcc]
    field_simp
    linarith
  have hon : Orthonormal ℝ ![a, b] := by
    constructor
    · intro k
      have h1 (x : Point) (hx : ⟪x, x⟫ = 1) : ‖x‖ = 1 := by
        rw [real_inner_self_eq_norm_sq] at hx
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).mp hx
      fin_cases k
      · exact h1 a haa
      · exact h1 b hbb
    · intro k l hkl
      fin_cases k <;> fin_cases l
      · exact (hkl rfl).elim
      · exact hab
      · exact (real_inner_comm a b).trans hab
      · exact (hkl rfl).elim
  obtain ⟨e, hae, hbe, hee, hnorm⟩ : ∃ e : Point, ⟪a, e⟫ = 0 ∧ ⟪b, e⟫ = 0 ∧ ⟪e, e⟫ = 1 ∧
      ∀ ξ : Point, ‖ξ‖ ^ 2 = ⟪ξ, a⟫ ^ 2 + ⟪ξ, b⟫ ^ 2 + ⟪ξ, e⟫ ^ 2 := by
    let f : Fin 3 → Point := ![a, b, 0]
    have h1 : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict f) := by
      constructor
      · rintro ⟨k, hk | hk⟩
        · subst hk
          exact hon.1 0
        · rw [mem_singleton_iff] at hk
          subst hk
          exact hon.1 1
      · rintro ⟨k, hk | hk⟩ ⟨l, hl | hl⟩ hkl
        · exact (hkl (Subtype.ext (hk.trans hl.symm))).elim
        · rw [mem_singleton_iff] at hl
          subst hk hl
          exact hab
        · rw [mem_singleton_iff] at hk
          subst hk hl
          exact (real_inner_comm a b).trans hab
        · exact (hkl (Subtype.ext (hk.trans hl.symm))).elim
    obtain ⟨B, hB⟩ := h1.exists_orthonormalBasis_extension_of_card_eq (by simp)
    have b0 : B 0 = a := hB 0 (by simp)
    have b1 : B 1 = b := hB 1 (by simp)
    refine ⟨B 2, ?_, ?_, ?_, fun ξ => ?_⟩
    · rw [← b0]
      exact B.orthonormal.2 (by decide)
    · rw [← b1]
      exact B.orthonormal.2 (by decide)
    · rw [real_inner_self_eq_norm_sq, B.orthonormal.1, one_pow]
    · have h2 := B.sum_sq_norm_inner_left ξ
      rw [← h2, Fin.sum_univ_three, b0, b1]
      simp only [Real.norm_eq_abs, sq_abs]
  have egi : grad v i = ‖grad v i‖ • b := by
    simp only [b, smul_smul, mul_inv_cancel₀ hgi.ne', one_smul]
  have ec : c = Real.sin α • a - Real.cos α • b := by
    simp only [a, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel_right]
  have egj : grad v j = ‖grad v j‖ • (Real.sin α • a - Real.cos α • b) := by
    rw [← ec]
    simp only [c, smul_smul, mul_inv_cancel₀ hgj.ne', one_smul]
  clear_value a
  clear_value b c
  have ebi (x : Point) : bary v i x = ‖grad v i‖ * ⟪x - p, b⟫ := by
    have h1 := bary_sub v i x p
    rw [hi, sub_zero] at h1
    rw [h1, egi, real_inner_smul_left, ← egi, real_inner_comm]
  have ebj (x : Point) : bary v j x =
      ‖grad v j‖ * (⟪x - p, a⟫ * Real.sin α - ⟪x - p, b⟫ * Real.cos α) := by
    have h1 := bary_sub v j x p
    rw [hj, sub_zero] at h1
    rw [h1, egj, real_inner_smul_left, ← egj, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_comm a, real_inner_comm b]
    ring
  have hfaces (x : Point) (hx : x ∈ edgeRegion v i j) (k : Face) (hk : k ∈ faces v x) :
      k = i ∨ k = j := by
    by_contra h1
    push Not at h1
    exact (hx.2 k h1.1 h1.2).ne' (mem_faces.mp hk)
  have hsector (x : Point) (hx : Inside v x) (hW : x ∈ edgeRegion v i j) :
      (⟨⟪x - p, a⟫, ⟪x - p, b⟫⟩ : ℂ) ≠ 0 ∧
        Complex.arg ⟨⟪x - p, a⟫, ⟪x - p, b⟫⟩ ∈ Icc 0 α := by
    have hz : (⟨⟪x - p, a⟫, ⟪x - p, b⟫⟩ : ℂ) ≠ 0 := by
      intro h1
      have h2 : ⟪x - p, a⟫ = 0 := congrArg Complex.re h1
      have h3 : ⟪x - p, b⟫ = 0 := congrArg Complex.im h1
      have h4 := ebi x
      have h5 := ebj x
      rw [h3, mul_zero] at h4
      rw [h2, h3, zero_mul, zero_mul, sub_zero, mul_zero] at h5
      rcases hW.1 with h6 | h6 <;> linarith
    refine ⟨hz, azimuth_mem hα hz ?_ ?_⟩
    · have h1 := hx i
      rw [ebi] at h1
      exact nonneg_of_mul_nonneg_right h1 hgi
    · have h1 := hx j
      rw [ebj] at h1
      exact nonneg_of_mul_nonneg_right h1 hgj
  have hbc' (k : Face) : Continuous (bary v k) := by
    unfold bary
    fun_prop
  refine ⟨{
    foot := p
    a := a
    b := b
    e := e
    ν := Real.pi / α
    ν_pos := div_pos Real.pi_pos hα.1
    isOpen := ?_
    norm_sq := hnorm
    edge_tangent := ?_
    radial_tangent := ?_
    slit := ?_
    wall := ?_ }, rfl, rfl, egi, egj, hgi, hgj, hα,
    haa, hbb, hab, hae, hbe, hee⟩
  · apply IsOpen.inter
    · exact (isOpen_lt continuous_const (hbc' i)).union (isOpen_lt continuous_const (hbc' j))
    · have h1 : IsOpen {x : Point | ∀ k, k ≠ i → k ≠ j → 0 < bary v k x} := by
        simp only [ofPred_forall]
        exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
          isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (hbc' k)
      exact h1
  · intro x _ hW k hk
    rcases hfaces x hW k hk with rfl | rfl
    · rw [egi, real_inner_smul_left, hbe, mul_zero]
    · rw [egj, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        hae, hbe]
      ring
  · intro x _ hW k hk
    have hba : ⟪b, a⟫ = 0 := (real_inner_comm a b).trans hab
    rcases hfaces x hW k hk with rfl | rfl
    · have h1 := ebi x
      rw [mem_faces.mp hk] at h1
      have h2 : ⟪x - p, b⟫ = 0 := by
        rcases mul_eq_zero.mp h1.symm with h3 | h3
        · exact (hgi.ne' h3).elim
        · exact h3
      rw [egi, real_inner_smul_left, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, hba, hbb, h2]
      ring
    · have h1 := ebj x
      rw [mem_faces.mp hk] at h1
      rw [egj, real_inner_smul_left, inner_sub_left (Real.sin α • a), real_inner_smul_left,
        real_inner_smul_left]
      simp only [inner_add_right, real_inner_smul_right, haa, hab, hba, hbb]
      linear_combination -h1
  · intro x hx hW
    obtain ⟨h1, h2⟩ := hsector x hx hW
    exact Complex.mem_slitPlane_iff_arg.mpr ⟨by linarith [h2.2, hα.2], h1⟩
  · rintro x hx hW ⟨k, hk⟩
    obtain ⟨h1, h2⟩ := hsector x hx hW
    set z : ℂ := ⟨⟪x - p, a⟫, ⟪x - p, b⟫⟩ with hzdef
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr h1
    rcases hfaces x hW k hk with rfl | rfl
    · have h3 := ebi x
      rw [mem_faces.mp hk] at h3
      have h4 : z.im = 0 := by
        rcases mul_eq_zero.mp h3.symm with h5 | h5
        · exact (hgi.ne' h5).elim
        · exact h5
      have h5 : Real.sin z.arg = 0 := by rw [Complex.sin_arg, h4, zero_div]
      have h6 : z.arg = 0 := by
        by_contra h7
        exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne h2.1 (Ne.symm h7))
          (by linarith [h2.2, hα.2])).ne' h5
      rw [h6, mul_zero, Real.sin_zero]
    · have h3 := ebj x
      rw [mem_faces.mp hk] at h3
      have h4 : z.re * Real.sin α - z.im * Real.cos α = 0 := by
        rcases mul_eq_zero.mp h3.symm with h5 | h5
        · exact (hgj.ne' h5).elim
        · exact h5
      have h5 : ‖z‖ * Real.sin (α - z.arg) = 0 := by
        rw [← h4, Real.sin_sub]
        have e1 := Complex.norm_mul_cos_arg z
        have e2 := Complex.norm_mul_sin_arg z
        linear_combination Real.sin α * e1 - Real.cos α * e2
      have h6 : z.arg = α := by
        by_contra h7
        have h8 : z.arg < α := lt_of_le_of_ne h2.2 h7
        exact (mul_pos hnz (Real.sin_pos_of_pos_of_lt_pi (by linarith)
          (by linarith [h2.1, hα.2]))).ne' h5
      rw [h6, div_mul_cancel₀ _ hα.1.ne', Real.sin_pi]

end HearingTetrahedra.Wave.OrbitCover
