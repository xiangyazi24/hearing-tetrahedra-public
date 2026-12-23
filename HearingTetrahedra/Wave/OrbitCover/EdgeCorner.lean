import HearingTetrahedra.Wave.OrbitCover.EdgeCoordinates
import HearingTetrahedra.Wave.OrbitCover.OpenContacts

/-!
# The corner of the least triangle at the active edge

The common perpendicular bisects the azimuths of the two sides of the least triangle at the
active edge. If the frozen angle is not optical, then the sum of the two azimuths does not
satisfy the optical condition.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {i j k l : Face} {A B P Q : Point} {κ L : ℝ}

/-- The frozen angle of the perpendicular from the active edge is not optical. -/
def RegularAngle (v : Tet) (i j : Face) (A B : Point) : Prop :=
  ∃ φ : ℝ, |φ| < Real.pi / 2 ∧ ⟪B - A, grad v i⟫ = ‖B - A‖ * ‖grad v i‖ * Real.sin φ ∧
    Real.cos (2 * (Real.pi / dihedral v i j) * φ) ≠
      Real.cos (Real.pi * (Real.pi / dihedral v i j))

/-- Two complex numbers of the same modulus whose sum has direction `φ` have the azimuth sum
`2 φ`, if their azimuths lie in the interval from zero to a half turn. -/
theorem azimuth_sum {z w : ℂ} (hz : 0 < ‖z‖) (h : ‖z‖ = ‖w‖) {φ N : ℝ}
    (hφ : |φ| < Real.pi / 2) (hzr : z.arg ∈ Ico 0 Real.pi) (hwr : w.arg ∈ Ico 0 Real.pi)
    (hN : 0 ≤ N) (hre : 0 < z.re + w.re)
    (hsq : N ^ 2 = (z.re + w.re) ^ 2 + (z.im + w.im) ^ 2)
    (him : z.im + w.im = N * Real.sin φ) : z.arg + w.arg = 2 * φ := by
  set ρ := ‖z‖ with hρ
  set ψ := (z.arg + w.arg) / 2 with hψ
  set η := (z.arg - w.arg) / 2 with hη
  have e1 : z.arg = ψ + η := by rw [hψ, hη]; ring
  have e2 : w.arg = ψ - η := by rw [hψ, hη]; ring
  have z1 := Complex.norm_mul_cos_arg z
  have z2 := Complex.norm_mul_sin_arg z
  have w1 := Complex.norm_mul_cos_arg w
  have w2 := Complex.norm_mul_sin_arg w
  rw [← h, e2] at w1 w2
  rw [← hρ, e1] at z1 z2
  rw [Real.cos_add] at z1
  rw [Real.sin_add] at z2
  rw [Real.cos_sub] at w1
  rw [Real.sin_sub] at w2
  have hη' : 0 < Real.cos η := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> rw [hη] <;> linarith [hzr.1, hzr.2, hwr.1, hwr.2]
  have r1 : z.re + w.re = 2 * ρ * Real.cos η * Real.cos ψ := by linear_combination -z1 - w1
  have r2 : z.im + w.im = 2 * ρ * Real.cos η * Real.sin ψ := by linear_combination -z2 - w2
  have hM : 0 < 2 * ρ * Real.cos η := by positivity
  have hNM : N = 2 * ρ * Real.cos η := by
    rw [← sq_eq_sq₀ hN hM.le, hsq, r1, r2]
    linear_combination (2 * ρ * Real.cos η) ^ 2 * Real.sin_sq_add_cos_sq ψ
  have hsin : Real.sin ψ = Real.sin φ := by
    apply mul_left_cancel₀ hM.ne'
    rw [← r2, him, hNM]
  have hcos : 0 < Real.cos ψ := by
    rw [r1] at hre
    exact pos_of_mul_pos_right hre hM.le
  have hψ0 : 0 ≤ ψ := by rw [hψ]; linarith [hzr.1, hwr.1]
  have hψ1 : ψ < Real.pi := by rw [hψ]; linarith [hzr.2, hwr.2]
  have hψ2 : ψ < Real.pi / 2 := by
    by_contra h1
    push Not at h1
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [Real.pi_pos])]
  have h1 := abs_lt.mp hφ
  have h2 : ψ = φ := Real.injOn_sin ⟨by linarith [Real.pi_pos], hψ2.le⟩ ⟨h1.1.le, h1.2.le⟩ hsin
  rw [← h2, hψ]
  ring

namespace MirrorTriangle

variable (T : MirrorTriangle v i j k l A B P Q κ L)

include T

/-- The coordinates at the active edge of two points at the same distance on the two sides of
the least triangle: they have the same distance to the edge, and their azimuths do not satisfy
the optical condition. -/
theorem corner (hreg : RegularAngle v i j A B) {W : Set Point} (D : EdgeWedge v W)
    (hf : D.foot = A) (hν : D.ν = Real.pi / dihedral v i j)
    (hgi : grad v i = ‖grad v i‖ • D.b)
    (hgj : grad v j = ‖grad v j‖ • (Real.sin (dihedral v i j) • D.a -
      Real.cos (dihedral v i j) • D.b))
    (ni : 0 < ‖grad v i‖) (nj : 0 < ‖grad v j‖) (hα : dihedral v i j ∈ Ioo 0 Real.pi)
    (haa : ⟪D.a, D.a⟫ = 1) (hbb : ⟪D.b, D.b⟫ = 1) (hab : ⟪D.a, D.b⟫ = 0)
    (hae : ⟪D.a, D.e⟫ = 0) (hbe : ⟪D.b, D.e⟫ = 0) {δ : ℝ} (hδ : 0 < δ) {M N : Point}
    (hM : M - A = δ • ((dist A P)⁻¹ • (P - A))) (hN : N - A = δ • ((dist A Q)⁻¹ • (Q - A)))
    (iM : Inside v M) (iN : Inside v N) (hM0 : 0 < bary v i M) :
    0 < D.distSq M ∧ D.distSq N = D.distSq M ∧
      Real.cos (D.ν * ((D.pos N).arg + (D.pos M).arg)) ≠ Real.cos (D.ν * Real.pi) := by
  obtain ⟨φ, hφ, hs, hopt⟩ := hreg
  obtain ⟨p, q, μ, hp, hq, hμ, d1, d2, hu⟩ := T.bisector
  rw [d1] at hM
  rw [d2] at hN
  have hba : ⟪D.b, D.a⟫ = 0 := by rw [real_inner_comm, hab]
  have hsinα := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  set α := dihedral v i j
  have hκ := T.scale
  have hsum : (M - A) + (N - A) = (δ * μ) • (‖grad v i‖ • D.b + ‖grad v j‖ •
      (Real.sin α • D.a - Real.cos α • D.b)) := by
    rw [hM, hN, ← smul_add, hu, ← hgi, ← hgj, smul_smul]
  have hX : B - A = κ • (‖grad v i‖ • D.b + ‖grad v j‖ •
      (Real.sin α • D.a - Real.cos α • D.b)) := by rw [← hgi, ← hgj]; exact T.ray
  have se : ⟪M - A, D.e⟫ + ⟪N - A, D.e⟫ = 0 := by
    rw [← inner_add_left, hsum]
    simp only [real_inner_smul_left, inner_add_left, inner_sub_left, hae, hbe]
    ring
  have sa : ⟪M - A, D.a⟫ + ⟪N - A, D.a⟫ = δ * μ * (‖grad v j‖ * Real.sin α) := by
    rw [← inner_add_left, hsum]
    simp only [real_inner_smul_left, inner_add_left, inner_sub_left, haa, hba]
    ring
  have sb : ⟪M - A, D.b⟫ + ⟪N - A, D.b⟫ = δ * μ * (‖grad v i‖ - ‖grad v j‖ * Real.cos α) := by
    rw [← inner_add_left, hsum]
    simp only [real_inner_smul_left, inner_add_left, inner_sub_left, hbb, hab]
    ring
  have Xa : ⟪B - A, D.a⟫ = κ * (‖grad v j‖ * Real.sin α) := by
    rw [hX]
    simp only [real_inner_smul_left, inner_add_left, inner_sub_left, haa, hba]
    ring
  have Xb : ⟪B - A, D.b⟫ = κ * (‖grad v i‖ - ‖grad v j‖ * Real.cos α) := by
    rw [hX]
    simp only [real_inner_smul_left, inner_add_left, inner_sub_left, hbb, hab]
    ring
  have Xe : ⟪B - A, D.e⟫ = 0 := by
    rw [hX]
    simp only [real_inner_smul_left, inner_add_left, inner_sub_left, hae, hbe]
    ring
  have Xs : ⟪B - A, D.b⟫ = ‖B - A‖ * Real.sin φ := by
    apply mul_left_cancel₀ ni.ne'
    rw [← real_inner_smul_right, ← hgi, hs]
    ring
  have Xn := D.norm_sq (B - A)
  rw [Xe] at Xn
  have nM : ‖M - A‖ = δ := by
    rw [hM, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hp.le, ← dist_eq_norm,
      dist_comm P A, d1, inv_mul_cancel₀ hp.ne', mul_one, Real.norm_of_nonneg hδ.le]
  have nN : ‖N - A‖ = δ := by
    rw [hN, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hq.le, ← dist_eq_norm,
      dist_comm Q A, d2, inv_mul_cancel₀ hq.ne', mul_one, Real.norm_of_nonneg hδ.le]
  have qM := D.norm_sq (M - A)
  have qN := D.norm_sq (N - A)
  rw [nM] at qM
  rw [nN, eq_neg_of_add_eq_zero_right se] at qN
  have bi (x : Point) : bary v i x = ‖grad v i‖ * ⟪x - A, D.b⟫ := by
    have h1 := bary_sub v i x A
    rwa [T.A_i, sub_zero, hgi, real_inner_smul_left, real_inner_comm] at h1
  have bj (x : Point) : bary v j x =
      ‖grad v j‖ * (⟪x - A, D.a⟫ * Real.sin α - ⟪x - A, D.b⟫ * Real.cos α) := by
    have h1 := bary_sub v j x A
    rw [T.A_j, sub_zero, hgj, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_comm (x - A), real_inner_comm (x - A)] at h1
    rw [h1]
    ring
  have hdist : D.distSq N = D.distSq M := by
    rw [EdgeWedge.distSq, EdgeWedge.distSq, hf]
    linear_combination qM - qN
  have hMpos : 0 < D.distSq M := by
    rw [bi] at hM0
    have h1 : 0 < ⟪M - A, D.b⟫ := pos_of_mul_pos_right hM0 ni.le
    rw [EdgeWedge.distSq, hf]
    positivity
  have hnorm (x : Point) : ‖D.pos x‖ ^ 2 = D.distSq x := by
    rw [Complex.sq_norm, Complex.normSq_apply, EdgeWedge.distSq, EdgeWedge.pos]
    ring
  have hzM : 0 < ‖D.pos M‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h1 => ?_
    have h2 := hnorm M
    rw [← h1, zero_pow two_ne_zero] at h2
    exact hMpos.ne h2
  have hzN : ‖D.pos M‖ = ‖D.pos N‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm, hnorm, hdist]
  have sector (x : Point) (hx : Inside v x) (h0 : D.pos x ≠ 0) :
      (D.pos x).arg ∈ Ico 0 Real.pi := by
    have h1 := hx i
    have h2 := hx j
    rw [bi] at h1
    rw [bj] at h2
    have h3 := azimuth_mem hα h0
      (by rw [EdgeWedge.pos, hf]; exact nonneg_of_mul_nonneg_right h1 ni)
      (by rw [EdgeWedge.pos, hf]; exact nonneg_of_mul_nonneg_right h2 nj)
    exact ⟨h3.1, h3.2.trans_lt hα.2⟩
  have rM := sector M iM (norm_pos_iff.mp hzM)
  have rN := sector N iN (norm_pos_iff.mp (hzN ▸ hzM))
  have key := azimuth_sum (N := δ * μ / κ * ‖B - A‖) hzM hzN hφ rM rN (by positivity)
    (by
      simp only [EdgeWedge.pos, hf]
      rw [sa]
      positivity)
    (by
      simp only [EdgeWedge.pos, hf]
      rw [mul_pow, Xn, sa, sb, Xa, Xb]
      field_simp
      ring)
    (by
      simp only [EdgeWedge.pos, hf]
      rw [mul_assoc, ← Xs, sb, Xb]
      field_simp)
  refine ⟨hMpos, hdist, fun h1 => hopt ?_⟩
  rw [add_comm, key, hν] at h1
  rw [mul_comm Real.pi, ← h1]
  congr 1
  ring

end MirrorTriangle

end HearingTetrahedra.Wave.OrbitCover
