import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkFrame
import HearingTetrahedra.Wave.RowEvaluation.EdgePlacement
import HearingTetrahedra.Wave.RowEvaluation.KeySkew
import HearingTetrahedra.Wave.RowEvaluation.OpticalLinkCentre
import HearingTetrahedra.Wave.FirstArrival.OrdinaryClockBridge

/-!
# The frame of the section for the least triangle of a two-mirror row

The wedge placement at the active edge and the product of the reflections in the two mirror
faces carry a frame of the section. The two sides of the least triangle have azimuths equal to
the frozen angle plus and minus `arctan c₀`, inside the opening.
-/

noncomputable section

open Set WithLp
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.ActiveRow HearingTetrahedra.Inverse HearingTetrahedra.AreaNormals
open Geometry HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.FirstArrival
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The reflection of velocities in the plane of a face. -/
def faceTurn (v : Fin 4 → Point) (m : Face) : Point ≃ₗᵢ[ℝ] Point := (ℝ ∙ grad v m)ᗮ.reflection

/-- The formula of the reflection of velocities. -/
theorem faceTurn_apply (v : Fin 4 → Point) (m : Face) (w : Point) :
    faceTurn v m w = w - (2 * ⟪grad v m, w⟫ / ‖grad v m‖ ^ 2) • grad v m := by
  rw [faceTurn, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  module

/-- The reflection in the plane of a face, as an isometry of space. -/
def faceMirror (v : Fin 4 → Point) (m : Face) : Point ≃ᵃⁱ[ℝ] Point :=
  (faceTurn v m).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ Point (reflectFace v m 0))

/-- The isometry is the reflection in the face. -/
theorem faceMirror_apply (v : Fin 4 → Point) (m : Face) (x : Point) :
    faceMirror v m x = reflectFace v m x := by
  have h1 := bary_sub v m x 0
  rw [sub_zero] at h1
  have h2 : bary v m x = bary v m 0 + ⟪grad v m, x⟫ := by linarith
  change reflectFace v m 0 + faceTurn v m x = reflectFace v m x
  rw [faceTurn_apply, reflectFace, reflectFace, h2, mul_add, add_div, add_smul]
  module

/-- The linear part of the reflection. -/
theorem faceMirror_linear (v : Fin 4 → Point) (m : Face) (w : Point) :
    (faceMirror v m).linearIsometryEquiv w = faceTurn v m w := rfl

/-- The velocity of the side of the least triangle that arrives at the active edge. -/
def mirrorSideIn (v : Fin 4 → Point) (k l : Face) (A : Point) (L : ℝ) : Point :=
  L⁻¹ • faceTurn v l (unfoldedChord v k l A)

/-- The velocity of the side of the least triangle that leaves the active edge. -/
def mirrorSideOut (v : Fin 4 → Point) (k l : Face) (A : Point) (L : ℝ) : Point :=
  L⁻¹ • faceTurn v k (unfoldedChord v k l A)

/-- The motion of the closed path: the second reflection followed by the first. -/
def mirrorMotion (v : Fin 4 → Point) (k l : Face) : Point ≃ᵃⁱ[ℝ] Point :=
  (faceMirror v l).trans (faceMirror v k)

/-- Coordinates whose azimuth is measured from another direction. -/
theorem azimuthParts_add (χ θ ρ α z : ℝ) :
    azimuthParts (χ + θ) ρ α z = azimuthParts χ (ρ * Real.cos θ - α * Real.sin θ)
      (ρ * Real.sin θ + α * Real.cos θ) z := by
  ext i
  fin_cases i <;> simp [azimuthParts, Real.cos_add, Real.sin_add] <;> ring

/-- **The frame from the coordinates of the orbit.** The motion of the closed path carries the
incoming direction to the outgoing one, and two further vectors as prescribed. -/
theorem mirrorFrame_of_coords (e M : Point ≃ᵃⁱ[ℝ] Point) {δ θ Q σ a b c d X Y : ℝ} {p₀ : Point}
    (hc : MirrorConstants a b c d) (hQ0 : 0 < Q) (hσ0 : 0 < σ) (hb : b = Q * σ)
    (haσ : a ^ 2 = σ ^ 2 * (1 - Q ^ 2)) (hcσ : c ^ 2 = 1 - σ ^ 2)
    (hct : Real.cos θ = Q / d) (hst : Real.sin θ = a * c / σ / d)
    {w : ℝ → ℝ → ℝ → Point} (hw : ∀ ρ α z, e.linearIsometryEquiv (w ρ α z) = azimuthParts δ ρ α z)
    (hbase : e p₀ = azimuthParts δ (X * Q) (-(X * (a * c / σ))) (-(X * a)))
    (himage : e (M p₀) = azimuthParts δ (Y * Q) (Y * (a * c / σ)) (Y * a))
    (h0 : M.linearIsometryEquiv (w (-Q) (a * c / σ) a) = w Q (a * c / σ) a)
    (h1 : M.linearIsometryEquiv (w (-(a / σ)) (-(Q * c)) (-(σ * Q))) =
      w (-(a / σ)) (Q * c) (σ * Q))
    (h2 : M.linearIsometryEquiv (w 0 (-σ) c) = w 0 (-σ) c) :
    ∃ o : OrthonormalBasis (Fin 3) ℝ Point,
      MirrorFrame e (δ + θ) (δ - θ) a b c d X Y o p₀ M ∧ o 0 = w (-Q) (a * c / σ) a := by
  obtain ⟨m, hm⟩ : ∃ z, z = a * c / σ := ⟨_, rfl⟩
  rw [← hm] at hst hbase himage h0 ⊢
  have hdpos := hc.d_pos
  have hsplit := hc.split
  have hdsq : d ^ 2 = 1 - a ^ 2 := by linear_combination hc.unit
  have hbq : b ^ 2 = Q ^ 2 * σ ^ 2 := by rw [hb, mul_pow]
  have hd2 : d ^ 2 = Q ^ 2 + m ^ 2 := by
    have h3 : (m * σ) ^ 2 = a ^ 2 * c ^ 2 := by
      rw [hm, div_mul_cancel₀ _ hσ0.ne', mul_pow]
    refine mul_right_cancel₀ (pow_ne_zero 2 hσ0.ne') ?_
    linear_combination (-1 : ℝ) * h3 + (σ ^ 2) * hdsq - a ^ 2 * hcσ - haσ
  have hunit : Q ^ 2 + m ^ 2 + a ^ 2 = 1 := by linear_combination hdsq - hd2
  have hσne := hσ0.ne'
  have hdne := hdpos.ne'
  have hQne := hQ0.ne'
  have hin (ρ α z ρ' α' z' : ℝ) : ⟪w ρ α z, w ρ' α' z'⟫ = ρ * ρ' + α * α' + z * z' := by
    rw [← e.linearIsometryEquiv.inner_map_map, hw, hw, inner_azimuthParts]
  have haq : a ^ 2 + σ ^ 2 * Q ^ 2 = σ ^ 2 := by
    rw [haσ]
    ring
  have hfin : Orthonormal ℝ ![w (-Q) m a, w (-(a / σ)) (-(Q * c)) (-(σ * Q)), w 0 (-σ) c] := by
    have h00 : -Q * -Q + m * m + a * a = 1 := by linear_combination hunit
    have h11 : -(a / σ) * -(a / σ) + -(Q * c) * -(Q * c) + -(σ * Q) * -(σ * Q) = 1 := by
      field_simp
      linear_combination haq + (Q ^ 2 * σ ^ 2) * hcσ
    have h22 : (0 : ℝ) * 0 + -σ * -σ + c * c = 1 := by linear_combination hcσ
    have h01 : -Q * -(a / σ) + m * -(Q * c) + a * -(σ * Q) = 0 := by
      have h3 : -Q * -(a / σ) + m * -(Q * c) + a * -(σ * Q) =
          Q * a / σ * (1 - c ^ 2 - σ ^ 2) := by
        rw [hm]
        field_simp
        ring
      rw [h3, hcσ]
      ring
    have h02 : -Q * 0 + m * -σ + a * c = 0 := by
      rw [hm]
      field_simp
      ring
    have h12 : -(a / σ) * 0 + -(Q * c) * -σ + -(σ * Q) * c = 0 := by ring
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, hin,
        Fin.reduceEq, if_true, if_false]
    · exact h00
    · exact h01
    · exact h02
    · linear_combination h01
    · exact h11
    · exact h12
    · linear_combination h02
    · linear_combination h12
    · exact h22
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Point := by simp
  let Bs := basisOfOrthonormalOfCardEqFinrank hfin hcard
  have hBs : (Bs : Fin 3 → Point) =
      ![w (-Q) m a, w (-(a / σ)) (-(Q * c)) (-(σ * Q)), w 0 (-σ) c] :=
    coe_basisOfOrthonormalOfCardEqFinrank hfin hcard
  obtain ⟨o, ho⟩ : ∃ o : OrthonormalBasis (Fin 3) ℝ Point,
      ∀ i, o i = ![w (-Q) m a, w (-(a / σ)) (-(Q * c)) (-(σ * Q)), w 0 (-σ) c] i :=
    ⟨Bs.toOrthonormalBasis (hBs ▸ hfin), fun i =>
      (congrFun (Bs.coe_toOrthonormalBasis _) i).trans (congrFun hBs i)⟩
  have ho0 : o 0 = w (-Q) m a := ho 0
  have ho1 : o 1 = w (-(a / σ)) (-(Q * c)) (-(σ * Q)) := ho 1
  have ho2 : o 2 = w 0 (-σ) c := ho 2
  have hparts (θ' ρ α z ρ' α' : ℝ) (x : Point) (hx : x = azimuthParts δ ρ' α' z)
      (h4 : ρ * Real.cos θ' - α * Real.sin θ' = ρ')
      (h5 : ρ * Real.sin θ' + α * Real.cos θ' = α') : HasParts (δ + θ') x ρ α z := by
    rw [hx, ← h4, ← h5, ← azimuthParts_add]
    exact hasParts_azimuthParts _ _ _ _
  have hcm : Real.cos (-θ) = Q / d := by rw [Real.cos_neg, hct]
  have hsm : Real.sin (-θ) = -(m / d) := by rw [Real.sin_neg, hst]
  have c00 : -d * (Q / d) - 0 * -(m / d) = -Q ∧ -d * -(m / d) + 0 * (Q / d) = m := by
    constructor <;> field_simp <;> ring
  have d00 : d * (Q / d) - 0 * (m / d) = Q ∧ d * (m / d) + 0 * (Q / d) = m := by
    constructor <;> field_simp <;> ring
  have c10 : -(a * b) / d * (Q / d) - -(c / d) * -(m / d) = -(a / σ) := by
    rw [hm, hb]
    field_simp
    rw [hsplit, hb]
    ring
  have c11 : -(a * b) / d * -(m / d) + -(c / d) * (Q / d) = -(Q * c) := by
    rw [hm, hb]
    field_simp
    rw [hdsq]
    ring
  have d10 : -(a * b) / d * (Q / d) - c / d * (m / d) = -(a / σ) := by
    rw [hm, hb]
    field_simp
    rw [hsplit, hb]
    ring
  have d11 : -(a * b) / d * (m / d) + c / d * (Q / d) = Q * c := by
    rw [hm, hb]
    field_simp
    rw [hdsq]
    ring
  have hbσ : a ^ 2 * c ^ 2 + σ ^ 2 * Q ^ 2 = σ ^ 2 * d ^ 2 := by
    rw [hdsq, hcσ, haσ]
    ring
  have c20 : a * c / d * (Q / d) - -(b / d) * -(m / d) = 0 := by
    rw [hm, hb]
    field_simp
    ring
  have c21 : a * c / d * -(m / d) + -(b / d) * (Q / d) = -σ := by
    rw [hm, hb]
    field_simp
    linear_combination (-1 : ℝ) * hbσ
  have d20 : -(a * c) / d * (Q / d) - -(b / d) * (m / d) = 0 := by
    rw [hm, hb]
    field_simp
    ring
  have d21 : -(a * c) / d * (m / d) + -(b / d) * (Q / d) = -σ := by
    rw [hm, hb]
    field_simp
    linear_combination (-1 : ℝ) * hbσ
  refine ⟨o, ?_, ho0⟩
  rw [sub_eq_add_neg δ θ]
  exact
    { base := hparts _ _ _ _ _ _ _ hbase
        (by rw [hcm, hsm]; field_simp; ring) (by rw [hcm, hsm]; field_simp; ring)
      image := hparts _ _ _ _ _ _ _ himage
        (by rw [hct, hst]; field_simp; ring) (by rw [hct, hst]; field_simp; ring)
      first := hparts _ _ _ _ _ _ _ (by rw [ho0, hw])
        (by rw [hcm, hsm]; exact c00.1) (by rw [hcm, hsm]; exact c00.2)
      second := hparts _ _ _ _ _ _ _ (by rw [ho1, hw, show σ * Q = b by rw [hb, mul_comm]])
        (by rw [hcm, hsm]; exact c10) (by rw [hcm, hsm]; exact c11)
      third := hparts _ _ _ _ _ _ _ (by rw [ho2, hw])
        (by rw [hcm, hsm]; exact c20) (by rw [hcm, hsm]; exact c21)
      firstImage := hparts _ _ _ _ _ _ _ (by rw [ho0, h0, hw])
        (by rw [hct, hst]; exact d00.1) (by rw [hct, hst]; exact d00.2)
      secondImage := hparts _ _ _ _ _ _ _ (by rw [ho1, h1, hw, show σ * Q = b by rw [hb, mul_comm]])
        (by rw [hct, hst]; exact d10) (by rw [hct, hst]; exact d11)
      thirdImage := hparts _ _ _ _ _ _ _ (by rw [ho2, h2, hw])
        (by rw [hct, hst]; exact d20) (by rw [hct, hst]; exact d21) }

/-- **The coordinates of the two mirror reflections.** The mirror normals are written in the
frame of the active edge; `w ρ α z` is the vector with radial, angular and axial coordinates
`ρ, α, z`. -/
theorem mirror_face_coords (v : Fin 4 → Point) (k l : Face) {w : ℝ → ℝ → ℝ → Point}
    (hin : ∀ ρ α z ρ' α' z', ⟪w ρ α z, w ρ' α' z'⟫ = ρ * ρ' + α * α' + z * z')
    (hcombo : ∀ (μ ν ρ α' z ρ' α'' z' : ℝ), μ • w ρ α' z + ν • w ρ' α'' z' =
      w (μ * ρ + ν * ρ') (μ * α' + ν * α'') (μ * z + ν * z'))
    {N α y t Qk σ L κ : ℝ} {A : Point} (hwk : grad v k = w (-(N / 2) + α) y t)
    (hwl : grad v l = w (-(N / 2) - α) (-y) (-t)) (hgk0 : grad v k ≠ 0)
    (hgl0 : grad v l ≠ 0) (hobl : ⟪grad v k, grad v l⟫ ≠ 0) (hQ0 : 0 < Qk)
    (hQsq : Qk ^ 2 = 1 - ⟪grad v k, grad v l⟫ ^ 2 / (‖grad v k‖ ^ 2 * ‖grad v l‖ ^ 2))
    (hN0 : 0 < N) (hσ0 : 0 < σ) (hskew : σ ^ 2 * (y ^ 2 + t ^ 2) = t ^ 2) (hT0 : 0 < y ^ 2 + t ^ 2)
    (hκ0 : 0 < κ)
    (hchord : unfoldedChord v k l A =
      (2 * (κ * (‖grad v k‖ ^ 2 + ⟪grad v k, grad v l⟫)) / ‖grad v k‖ ^ 2) • grad v k -
        (2 * (κ * (‖grad v l‖ ^ 2 + ⟪grad v k, grad v l⟫)) / ‖grad v l‖ ^ 2) • grad v l)
    (hCL : ‖unfoldedChord v k l A‖ = L) :
    ∃ a c : ℝ, a ^ 2 = σ ^ 2 * (1 - Qk ^ 2) ∧ c ^ 2 = 1 - σ ^ 2 ∧
      faceTurn v k (unfoldedChord v k l A) = L • w Qk (a * c / σ) a ∧
      faceTurn v l (unfoldedChord v k l A) = L • w (-Qk) (a * c / σ) a ∧
      faceTurn v l (w (-(a / σ)) (-(Qk * c)) (-(σ * Qk))) =
        faceTurn v k (w (-(a / σ)) (Qk * c) (σ * Qk)) ∧
      ⟪grad v k, w 0 (-σ) c⟫ = 0 ∧ ⟪grad v l, w 0 (-σ) c⟫ = 0 := by
  obtain ⟨gk, hgk⟩ : ∃ z, z = grad v k := ⟨_, rfl⟩
  obtain ⟨gl, hgl⟩ : ∃ z, z = grad v l := ⟨_, rfl⟩
  rw [← hgk] at hwk hgk0 hobl hQsq hchord
  rw [← hgl] at hwl hgl0 hobl hQsq hchord
  obtain ⟨G, hG⟩ : ∃ z, z = (N / 2 - α) ^ 2 + y ^ 2 + t ^ 2 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ z, z = (N / 2 + α) ^ 2 + y ^ 2 + t ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ z, z = N ^ 2 / 4 - α ^ 2 - y ^ 2 - t ^ 2 := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ z, z = y ^ 2 + t ^ 2 := ⟨_, rfl⟩
  rw [← hT2] at hskew hT0
  have hkk : ‖gk‖ ^ 2 = G := by
    rw [← real_inner_self_eq_norm_sq, hwk, hin, hG]
    ring
  have hll : ‖gl‖ ^ 2 = H := by
    rw [← real_inner_self_eq_norm_sq, hwl, hin, hH]
    ring
  have hkl : ⟪gk, gl⟫ = S := by
    rw [hwk, hwl, hin, hS]
    ring
  have hG0 : 0 < G := hkk ▸ pow_pos (norm_pos_iff.mpr hgk0) 2
  have hH0 : 0 < H := hll ▸ pow_pos (norm_pos_iff.mpr hgl0) 2
  have hS0 : S ≠ 0 := hkl ▸ hobl
  rw [hkl, hkk, hll] at hQsq
  have hGH : N ^ 2 * T2 = G * H - S ^ 2 := by
    rw [hG, hH, hS, hT2]
    ring
  have hGHQ : G * H * Qk ^ 2 = N ^ 2 * T2 := by
    rw [hGH, hQsq]
    field_simp
  have hT0 : 0 < T2 := by
    have h1 : 0 < N ^ 2 * T2 := hGHQ ▸ mul_pos (mul_pos hG0 hH0) (pow_pos hQ0 2)
    exact pos_of_mul_pos_right h1 (sq_nonneg _)
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hskew
    exact (mul_pos (pow_pos hσ0 2) hT0).ne' hskew
  have hT2' : T2 = t ^ 2 / σ ^ 2 := by
    rw [← hskew]
    field_simp
  obtain ⟨K, hK⟩ : ∃ z, z = S * Qk / (N * T2) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ z, z = K * t := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ z, z = σ * y / t := ⟨_, rfl⟩
  have hKT : K ^ 2 * T2 = 1 - Qk ^ 2 := by
    have h1 : K ^ 2 * T2 = S ^ 2 / (G * H) := by
      rw [hK]
      field_simp
      linear_combination hGHQ
    rw [h1, hQsq]
    ring
  have haσ : a ^ 2 = σ ^ 2 * (1 - Qk ^ 2) := by
    rw [ha, mul_pow, ← hskew, ← hKT]
    ring
  have hcσ : c ^ 2 = 1 - σ ^ 2 := by
    rw [hc, div_pow, mul_pow, div_eq_iff (pow_ne_zero 2 ht0)]
    linear_combination hskew - σ ^ 2 * hT2
  have hd2 : 1 - a ^ 2 = Qk ^ 2 + (K * y) ^ 2 := by
    rw [ha]
    linear_combination (-1 : ℝ) * hKT + K ^ 2 * hT2
  have hKy : K * y = a * c / σ := by
    rw [ha, hc]
    field_simp
  obtain ⟨p, hp⟩ : ∃ z, z = S / G := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ z, z = S / H := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ z, z = unfoldedChord v k l A := ⟨_, rfl⟩
  rw [← hC] at hchord hCL ⊢
  have hpG : p * G = S := by rw [hp, div_mul_cancel₀ _ hG0.ne']
  have hqH : q * H = S := by rw [hq, div_mul_cancel₀ _ hH0.ne']
  have hpq : 1 - p * q = Qk ^ 2 := by
    rw [hQsq, hp, hq]
    field_simp
  have hchord' : C = (2 * κ) • ((1 + p) • gk - (1 + q) • gl) := by
    have e1 : 2 * (κ * (‖gk‖ ^ 2 + ⟪gk, gl⟫)) / ‖gk‖ ^ 2 = 2 * κ * (1 + p) := by
      rw [hkk, hkl, hp]
      field_simp
    have e2 : 2 * (κ * (‖gl‖ ^ 2 + ⟪gk, gl⟫)) / ‖gl‖ ^ 2 = 2 * κ * (1 + q) := by
      rw [hll, hkl, hq]
      field_simp
    rw [hchord, e1, e2]
    module
  have hκ : 2 * κ * (N * Qk) = L := by
    have h2 : ‖(1 + p) • gk - (1 + q) • gl‖ ^ 2 = (N * Qk) ^ 2 := by
      have h4 : N ^ 2 = G + H + 2 * S := by
        rw [hG, hH, hS]
        ring
      rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hkk, hll, hkl,
        mul_pow, ← hpq, h4]
      linear_combination (2 + p + q) * hpG + (2 + p + q) * hqH
    have h5 : ‖(1 + p) • gk - (1 + q) • gl‖ = N * Qk :=
      (sq_eq_sq₀ (norm_nonneg _) (mul_pos hN0 hQ0).le).mp h2
    rw [← hCL, hchord', norm_smul, h5, Real.norm_of_nonneg (by positivity)]
  -- the two sides
  have hKS : p + q + 2 * (p * q) = K * N * Qk := by
    have h2 : p + q + 2 * (p * q) = S * N ^ 2 / (G * H) := by
      have h4 : N ^ 2 = G + H + 2 * S := by
        rw [hG, hH, hS]
        ring
      rw [hp, hq, h4]
      field_simp
      ring
    have h5 : K * N * Qk = S * Qk ^ 2 / T2 := by
      rw [hK]
      field_simp
    rw [h2, h5, div_eq_div_iff (mul_pos hG0 hH0).ne' hT0.ne']
    linear_combination (-S) * hGHQ
  have hαK : α * (p + q + 2 * (p * q)) = N * (p - q) / 2 := by
    have h2 : p + q + 2 * (p * q) = S * N ^ 2 / (G * H) := by
      have h4 : N ^ 2 = G + H + 2 * S := by
        rw [hG, hH, hS]
        ring
      rw [hp, hq, h4]
      field_simp
      ring
    have h5 : p - q = S * (2 * N * α) / (G * H) := by
      have h6 : H - G = 2 * N * α := by
        rw [hG, hH]
        ring
      rw [hp, hq, ← h6]
      field_simp
    rw [h2, h5]
    ring
  have hsm (x z₁ z₂ z₃ : ℝ) : x • w z₁ z₂ z₃ = w (x * z₁) (x * z₂) (x * z₃) := by
    have h := hcombo x 0 z₁ z₂ z₃ 0 0 0
    simpa using h
  have hLk : faceTurn v k C = L • w Qk (K * y) a := by
    have h2 : faceTurn v k C =
        (2 * κ * (p + 2 * (p * q) - 1)) • gk + (-(2 * κ * (1 + q))) • gl := by
      have h4 : ⟪gk, C⟫ = 2 * κ * (G * (1 - p * q)) := by
        rw [hchord', real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hkk, hkl]
        linear_combination (2 * κ * (1 + q)) * hpG
      have h5 : 2 * ⟪gk, C⟫ / ‖gk‖ ^ 2 = 4 * κ * (1 - p * q) := by
        rw [h4, hkk]
        field_simp
        ring
      rw [faceTurn_apply, ← hgk, h5, hchord']
      module
    rw [h2, hwk, hwl, hcombo, hsm]
    have h6 : (2 * κ * (p + 2 * (p * q) - 1)) * (-(N / 2) + α) +
        (-(2 * κ * (1 + q))) * (-(N / 2) - α) = L * Qk := by
      have h7 : (2 * κ * (p + 2 * (p * q) - 1)) * (-(N / 2) + α) +
          (-(2 * κ * (1 + q))) * (-(N / 2) - α) = 2 * κ * (N * (1 - p * q)) := by
        linear_combination (2 * κ) * hαK
      rw [h7, hpq, ← hκ]
      ring
    have h8 : (2 * κ * (p + 2 * (p * q) - 1)) * y + (-(2 * κ * (1 + q))) * (-y) =
        L * (K * y) := by
      rw [← hκ]
      linear_combination (2 * κ * y) * hKS
    have h9 : (2 * κ * (p + 2 * (p * q) - 1)) * t + (-(2 * κ * (1 + q))) * (-t) = L * a := by
      rw [← hκ, ha]
      linear_combination (2 * κ * t) * hKS
    rw [h6, h8, h9]
  have hLl : faceTurn v l C = L • w (-Qk) (K * y) a := by
    have h2 : faceTurn v l C =
        (2 * κ * (1 + p)) • gk + (2 * κ * (1 - q - 2 * (p * q))) • gl := by
      have h4 : ⟪gl, C⟫ = -(2 * κ * (H * (1 - p * q))) := by
        rw [hchord', real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm gk, hll, hkl]
        linear_combination (-(2 * κ * (1 + p))) * hqH
      have h5 : 2 * ⟪gl, C⟫ / ‖gl‖ ^ 2 = -(4 * κ * (1 - p * q)) := by
        rw [h4, hll]
        field_simp
        ring
      rw [faceTurn_apply, ← hgl, h5, hchord']
      module
    rw [h2, hwk, hwl, hcombo, hsm]
    have h6 : (2 * κ * (1 + p)) * (-(N / 2) + α) +
        (2 * κ * (1 - q - 2 * (p * q))) * (-(N / 2) - α) = L * (-Qk) := by
      have h7 : (2 * κ * (1 + p)) * (-(N / 2) + α) +
          (2 * κ * (1 - q - 2 * (p * q))) * (-(N / 2) - α) = -(2 * κ * (N * (1 - p * q))) := by
        linear_combination (2 * κ) * hαK
      rw [h7, hpq, ← hκ]
      ring
    have h8 : (2 * κ * (1 + p)) * y + (2 * κ * (1 - q - 2 * (p * q))) * (-y) = L * (K * y) := by
      rw [← hκ]
      linear_combination (2 * κ * y) * hKS
    have h9 : (2 * κ * (1 + p)) * t + (2 * κ * (1 - q - 2 * (p * q))) * (-t) = L * a := by
      rw [← hκ, ha]
      linear_combination (2 * κ * t) * hKS
    rw [h6, h8, h9]
  have hperp : y * c + t * σ = T2 * σ / t := by
    rw [hc, hT2]
    field_simp
  have hturn : faceTurn v l (w (-(a / σ)) (-(Qk * c)) (-(σ * Qk))) =
      faceTurn v k (w (-(a / σ)) (Qk * c) (σ * Qk)) := by
    obtain ⟨o1in, ho1in⟩ : ∃ z, z = w (-(a / σ)) (-(Qk * c)) (-(σ * Qk)) := ⟨_, rfl⟩
    obtain ⟨o1out, ho1out⟩ : ∃ z, z = w (-(a / σ)) (Qk * c) (σ * Qk) := ⟨_, rfl⟩
    rw [← ho1in, ← ho1out]
    have hk1 : ⟪gk, o1out⟫ = G * (σ * Qk * (N / 2 + α) / (t * N)) := by
      have h2 : ⟪gk, o1out⟫ = (N / 2 - α) * (a / σ) + Qk * (y * c + t * σ) := by
        rw [ho1out, hwk, hin]
        ring
      have h4 : S * (N / 2 - α) + N * T2 = (N / 2 + α) * G := by
        rw [hS, hG, hT2]
        ring
      rw [h2, hperp, ha, hK, hT2']
      rw [hT2'] at h4
      field_simp at h4 ⊢
      linear_combination h4
    have hl1 : ⟪gl, o1in⟫ = H * (σ * Qk * (N / 2 - α) / (t * N)) := by
      have h2 : ⟪gl, o1in⟫ = (N / 2 + α) * (a / σ) + Qk * (y * c + t * σ) := by
        rw [ho1in, hwl, hin]
        ring
      have h4 : S * (N / 2 + α) + N * T2 = (N / 2 - α) * H := by
        rw [hS, hH, hT2]
        ring
      rw [h2, hperp, ha, hK, hT2']
      rw [hT2'] at h4
      field_simp at h4 ⊢
      linear_combination h4
    have h2 : 2 * ⟪gl, o1in⟫ / ‖gl‖ ^ 2 = 2 * (σ * Qk * (N / 2 - α) / (t * N)) := by
      rw [hl1, hll]
      field_simp
    have h4 : 2 * ⟪gk, o1out⟫ / ‖gk‖ ^ 2 = 2 * (σ * Qk * (N / 2 + α) / (t * N)) := by
      rw [hk1, hkk]
      field_simp
    rw [faceTurn_apply, faceTurn_apply, ← hgl, ← hgk, h2, h4]
    obtain ⟨μ, hμ⟩ : ∃ z, z = 2 * (σ * Qk * (N / 2 - α) / (t * N)) := ⟨_, rfl⟩
    obtain ⟨ν, hν⟩ : ∃ z, z = 2 * (σ * Qk * (N / 2 + α) / (t * N)) := ⟨_, rfl⟩
    have hsum : μ + ν = 2 * (σ * Qk) / t := by
      rw [hμ, hν]
      field_simp
      ring
    have hrad : μ * (N / 2 + α) = ν * (N / 2 - α) := by
      rw [hμ, hν]
      ring
    have hax : (μ + ν) * t = 2 * (σ * Qk) := by
      rw [hsum]
      field_simp
    have hang : (μ + ν) * y = 2 * (Qk * c) := by
      rw [hsum, hc]
      field_simp
    have key : (1 : ℝ) • o1in + (-μ) • gl = (1 : ℝ) • o1out + (-ν) • gk := by
      rw [ho1in, ho1out, hwk, hwl, hcombo, hcombo]
      congr 1
      · linear_combination hrad
      · linear_combination hang
      · linear_combination hax
    rw [← hμ, ← hν]
    simpa [sub_eq_add_neg, neg_smul] using key
  have h2σ : σ * y = c * t := by
    rw [hc]
    field_simp
  refine ⟨a, c, haσ, hcσ, ?_, ?_, hturn, ?_, ?_⟩
  · rw [← hKy]
    exact hLk
  · rw [← hKy]
    exact hLl
  · rw [← hgk, hwk, hin]
    linear_combination (-1 : ℝ) * h2σ
  · rw [← hgl, hwl, hin]
    linear_combination h2σ

/-- **The frame of the section of a two-mirror row**, for the two mirror faces in either order.
The sign `η` records which of the two running terms the directed orbit sees. -/
theorem exists_row_mirrorFrame {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ}
    {hL : 0 < L} (R : PhysicalRow v hv L hL) {A B P Q : Point} {κ : ℝ}
    {k l : Face} (hkl23 : k = R.ρ 2 ∧ l = R.ρ 3 ∨ k = R.ρ 3 ∧ l = R.ρ 2)
    (T : MirrorTriangle v (R.ρ 0) (R.ρ 1) k l A B P Q κ L)
    {e : Point ≃ᵃⁱ[ℝ] Point} (he : EdgePlacement v (R.ρ 0) (R.ρ 1) A e) :
    ∃ η a b c d : ℝ, (η = 1 ∨ η = -1) ∧ MirrorConstants a b c d ∧
      b = R.row.key.Q * R.row.key.skew ∧ a * c / b = η * R.row.key.c₀ ∧
      (1 - c ^ 2) / b = R.row.key.c₁ ∧
      ∀ X : ℝ, ∃ (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point),
        MirrorFrame e
          (areaFrozenAngle v L hL R.ρ R.row.key + Real.arctan (η * R.row.key.c₀))
          (areaFrozenAngle v L hL R.ρ R.row.key - Real.arctan (η * R.row.key.c₀))
          a b c d X (L - X) o p₀ (mirrorMotion v k l) ∧
        p₀ = A - X • mirrorSideIn v k l A L ∧
        mirrorMotion v k l p₀ = A + (L - X) • mirrorSideOut v k l A L ∧
        o 0 = mirrorSideIn v k l A L ∧
        (mirrorMotion v k l).linearIsometryEquiv (o 0) =
          mirrorSideOut v k l A L := by
  obtain ⟨Qk, hQk⟩ : ∃ z, z = R.row.key.Q := ⟨_, rfl⟩
  obtain ⟨σ, hσk⟩ : ∃ z, z = R.row.key.skew := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ z, z = areaFrozenAngle v L hL R.ρ R.row.key := ⟨_, rfl⟩
  obtain ⟨β, hβk⟩ : ∃ z, z = R.row.key.angle := ⟨_, rfl⟩
  obtain ⟨gi, hgi⟩ : ∃ z, z = grad v (R.ρ 0) := ⟨_, rfl⟩
  obtain ⟨gj, hgj⟩ : ∃ z, z = grad v (R.ρ 1) := ⟨_, rfl⟩
  obtain ⟨gk, hgk⟩ : ∃ z, z = grad v k := ⟨_, rfl⟩
  obtain ⟨gl, hgl⟩ : ∃ z, z = grad v l := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ z, z = e.linearIsometryEquiv := ⟨_, rfl⟩
  have hQ0 : 0 < Qk := hQk ▸ R.row.key.Qpos
  have hσ0 : 0 < σ := hσk ▸ R.row.key.skewPos
  -- the normals of the period-normalized tetrahedron
  have hwi := affineIndependent_periodVertices hv L hL
  have hN3 (m : Face) : toLp 2 (baryNormal (periodVertices v L hL) m) =
      -((L / 2) • grad v m) := by
    have h1 : grad (periodVertices v L hL) m = (2 / L)⁻¹ • grad v m :=
      HearingTetrahedra.FirstActive.grad_smul v hv (by positivity) m
    rw [baryNormal_eq_outwardGradient _ hwi, CumulativeOrders.outwardGradient, toLp_ofLp, h1, inv_div]
  have hbal : gi + gj + (gk + gl) = 0 := by
    rw [hgi, hgj, hgk, hgl]
    exact T.balance
  obtain ⟨n, hn⟩ : ∃ z, z = gi + gj := ⟨_, rfl⟩
  have hn' : gk + gl = -n := eq_neg_of_add_eq_zero_right (hn ▸ hbal)
  obtain ⟨N, hN⟩ : ∃ z, z = ‖n‖ := ⟨_, rfl⟩
  have h23 : grad v (R.ρ 2) + grad v (R.ρ 3) = -n := by
    rcases hkl23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← hgk, ← hgl, hn']
    · rw [← hgk, ← hgl, add_comm, hn']
  have hQN : Qk = L / 2 * N := by
    rw [hQk, row_key_Q, len_toLp_norm, toLp_add, hN3, hN3, ← neg_add, ← smul_add, norm_neg,
      norm_smul, Real.norm_of_nonneg (by positivity), h23, norm_neg, hN]
  have hN0 : 0 < N := by
    have h1 : 0 < L / 2 * N := hQN ▸ hQ0
    exact pos_of_mul_pos_right h1 (by positivity)
  have hβd : β = dihedral v (R.ρ 0) (R.ρ 1) := hβk.trans (row_key_angle_eq_dihedral R)
  -- coordinates at the active edge
  have hcoord (g u : Point) (h : ∀ w, ⟪g, w⟫ = ⟪u, E w⟫) : E g = u := by
    refine ext_inner_right ℝ fun z => ?_
    have h1 := h (E.symm z)
    rw [E.apply_symm_apply] at h1
    rw [← h1, ← E.inner_map_map g, E.apply_symm_apply]
  have h3 (a b c : ℝ) (w : Point) :
      ⟪(!₂[a, b, c] : Point), w⟫ = a * w 0 + b * w 1 + c * w 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  have hEi : E gi = !₂[0, ‖gi‖, 0] := by
    refine hcoord _ _ fun w => ?_
    rw [h3, hgi, he.grad_i, hE]
    ring
  have hEj : E gj = !₂[‖gj‖ * Real.sin β, -(‖gj‖ * Real.cos β), 0] := by
    refine hcoord _ _ fun w => ?_
    rw [h3, hgj, he.grad_j, hβd, hE]
    ring
  have harea (m : Face) : rowArea R m = L / 2 * ‖grad v (R.ρ m)‖ := by
    rw [rowArea, len_toLp_norm, hN3, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsin : N * Real.sin δ = ‖gi‖ - ‖gj‖ * Real.cos β := by
    have h1 := row_frozen_sin R
    rw [← hδ, ← hQk, ← hβk, harea, harea, ← hgi, ← hgj] at h1
    rw [h1, hQN]
    field_simp
  have hδc := abs_lt.mp R.frozen_chart
  rw [← hδ] at hδc
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo hδc
  have hEn : E n = !₂[‖gj‖ * Real.sin β, ‖gi‖ - ‖gj‖ * Real.cos β, 0] := by
    rw [hn, map_add, hEi, hEj]
    ext i
    fin_cases i <;> simp [sub_eq_add_neg]
  have hcosN : ‖gj‖ * Real.sin β = N * Real.cos δ := by
    have h1 : N ^ 2 = (‖gj‖ * Real.sin β) ^ 2 + (‖gi‖ - ‖gj‖ * Real.cos β) ^ 2 := by
      rw [hN, ← E.norm_map n, ← real_inner_self_eq_norm_sq, hEn, h3]
      simp only [Matrix.cons_val]
      ring
    have h2 : 0 ≤ ‖gj‖ * Real.sin β :=
      mul_nonneg (norm_nonneg _)
        (hβk ▸ (Real.sin_pos_of_pos_of_lt_pi R.row.key.anglePos R.row.key.angleLt).le)
    refine (sq_eq_sq₀ h2 (mul_pos hN0 hcos).le).mp ?_
    rw [← hsin] at h1
    linear_combination (-1 : ℝ) * h1 - N ^ 2 * Real.sin_sq_add_cos_sq δ
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ → ℝ → Point,
      w = fun ρ α z => E.symm (azimuthParts δ ρ α z) := ⟨_, rfl⟩
  have hEw (ρ α z : ℝ) : E (w ρ α z) = azimuthParts δ ρ α z := by
    rw [hw]
    exact E.apply_symm_apply _
  have hin (ρ α z ρ' α' z' : ℝ) : ⟪w ρ α z, w ρ' α' z'⟫ = ρ * ρ' + α * α' + z * z' := by
    rw [← E.inner_map_map, hEw, hEw, inner_azimuthParts]
  have hwn : n = w N 0 0 := by
    apply E.injective
    rw [hEw, hEn, hcosN, ← hsin]
    ext i
    fin_cases i <;> simp [azimuthParts]
  -- the coordinates of half the difference of the mirror normals
  obtain ⟨r, hr⟩ : ∃ z, z = E ((2⁻¹ : ℝ) • (gk - gl)) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ z, z = r 0 * Real.cos δ + r 1 * Real.sin δ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ z, z = -(r 0) * Real.sin δ + r 1 * Real.cos δ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ z, z = r 2 := ⟨_, rfl⟩
  have hwm : (2⁻¹ : ℝ) • (gk - gl) = w α y t := by
    apply E.injective
    rw [hEw, ← hr]
    have h1 := Real.sin_sq_add_cos_sq δ
    ext i
    fin_cases i
    · simp [azimuthParts, hα, hy]
      linear_combination (-(r 0)) * h1
    · simp [azimuthParts, hα, hy]
      linear_combination (-(r 1)) * h1
    · simp [azimuthParts, ht]
  have hcombo (μ ν ρ α' z ρ' α'' z' : ℝ) : μ • w ρ α' z + ν • w ρ' α'' z' =
      w (μ * ρ + ν * ρ') (μ * α' + ν * α'') (μ * z + ν * z') := by
    apply E.injective
    rw [map_add, map_smul, map_smul, hEw, hEw, hEw]
    ext i
    fin_cases i <;> simp [azimuthParts] <;> ring
  have hwk : gk = w (-(N / 2) + α) y t := by
    have h1 : gk = (-(2⁻¹) : ℝ) • w N 0 0 + (1 : ℝ) • w α y t := by
      have h2 : n = -(gk + gl) := by rw [hn', neg_neg]
      rw [← hwn, ← hwm, h2]
      module
    rw [h1, hcombo]
    congr 1 <;> ring
  have hwl : gl = w (-(N / 2) - α) (-y) (-t) := by
    have h1 : gl = (-(2⁻¹) : ℝ) • w N 0 0 + (-1 : ℝ) • w α y t := by
      have h2 : n = -(gk + gl) := by rw [hn', neg_neg]
      rw [← hwn, ← hwm, h2]
      module
    rw [h1, hcombo]
    congr 1 <;> ring
  have hgk0 : gk ≠ 0 := hgk ▸ OrbitCover.grad_ne_zero T.independent _
  have hgl0 : gl ≠ 0 := hgl ▸ OrbitCover.grad_ne_zero T.independent _
  have hobl : ⟪gk, gl⟫ ≠ 0 := by
    rw [hgk, hgl]
    exact T.oblique
  have hQsq : Qk ^ 2 = 1 - ⟪gk, gl⟫ ^ 2 / (‖gk‖ ^ 2 * ‖gl‖ ^ 2) := by
    have h1 : Qk = Real.sin (dihedral v (R.ρ 2) (R.ρ 3)) := by
      rw [hQk, row_key_mirror_sin R, rowMirrorAngle_eq_dihedral R]
    have h2 := cos_dihedral_grad hv (R.ρ 2) (R.ρ 3)
    have h4 : Qk ^ 2 = 1 - ⟪grad v (R.ρ 2), grad v (R.ρ 3)⟫ ^ 2 /
        (‖grad v (R.ρ 2)‖ ^ 2 * ‖grad v (R.ρ 3)‖ ^ 2) := by
      rw [h1, Real.sin_sq, h2, div_pow, neg_sq, mul_pow]
    rcases hkl23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hgk, hgl]
      exact h4
    · rw [hgk, hgl, real_inner_comm, mul_comm (‖grad v (R.ρ 3)‖ ^ 2)]
      exact h4
  -- the skew of the two edges
  have hT0 : 0 < y ^ 2 + t ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h => ?_
    have h5 := (add_eq_zero_iff_of_nonneg (sq_nonneg y) (sq_nonneg t)).mp h.symm
    have h6 : y = 0 := pow_eq_zero_iff two_ne_zero |>.mp h5.1
    have h7 : t = 0 := pow_eq_zero_iff two_ne_zero |>.mp h5.2
    have hkk : ‖gk‖ ^ 2 = (-(N / 2) + α) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hwk, hin, h6, h7]
      ring
    have hll : ‖gl‖ ^ 2 = (-(N / 2) - α) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hwl, hin, h6, h7]
      ring
    have hkl : ⟪gk, gl⟫ = (-(N / 2) + α) * (-(N / 2) - α) := by
      rw [hwk, hwl, hin, h6, h7]
      ring
    have h8 : (-(N / 2) + α) * (-(N / 2) - α) ≠ 0 := hkl ▸ hobl
    rw [hkk, hll, hkl, mul_pow, div_self (by rw [← mul_pow]; exact pow_ne_zero 2 h8),
      sub_self] at hQsq
    exact (pow_pos hQ0 2).ne' hQsq
  have hskew : σ ^ 2 * (y ^ 2 + t ^ 2) = t ^ 2 := by
    have hroot : √(y ^ 2 + t ^ 2) ^ 2 = y ^ 2 + t ^ 2 := Real.sq_sqrt hT0.le
    have hroot0 : √(y ^ 2 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hT0).ne'
    let τ : Point := E.symm !₂[0, 0, 1]
    let f : Point := w 0 (-t / √(y ^ 2 + t ^ 2)) (y / √(y ^ 2 + t ^ 2))
    have hτw : τ = w 0 0 1 := by
      apply E.injective
      rw [hEw, E.apply_symm_apply]
      ext i
      fin_cases i <;> simp [azimuthParts]
    have hτn : ‖τ‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hτw, hin]
      ring
    have hfn : ‖f‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hin]
      field_simp
      rw [hroot]
      ring
    have h0 : ⟪gi, τ⟫ = 0 := by
      rw [← E.inner_map_map, hEi, E.apply_symm_apply, h3]
      simp
    have h1 : ⟪gj, τ⟫ = 0 := by
      rw [← E.inner_map_map, hEj, E.apply_symm_apply, h3]
      simp
    have h2 : ⟪gk, f⟫ = 0 := by
      rw [hwk, hin]
      ring
    have h4 : ⟪gl, f⟫ = 0 := by
      rw [hwl, hin]
      ring
    have h24 : ⟪grad v (R.ρ 2), f⟫ = 0 ∧ ⟪grad v (R.ρ 3), f⟫ = 0 := by
      rw [hgk] at h2
      rw [hgl] at h4
      rcases hkl23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h2, h4⟩
      · exact ⟨h4, h2⟩
    have h5 := row_skew_sq R hτn hfn (hgi ▸ h0) (hgj ▸ h1) h24.1 h24.2
    have h6 : ⟪τ, f⟫ = y / √(y ^ 2 + t ^ 2) := by
      rw [hτw, hin]
      ring
    rw [h6, ← hσk, div_pow, hroot] at h5
    rw [h5]
    field_simp
    ring
  have hCL : ‖unfoldedChord v k l A‖ = L := by
    rw [unfoldedChord, ← dist_eq_norm, dist_comm, T.size]
  have hchord : unfoldedChord v k l A =
      (2 * (κ * (‖gk‖ ^ 2 + ⟪gk, gl⟫)) / ‖gk‖ ^ 2) • gk -
        (2 * (κ * (‖gl‖ ^ 2 + ⟪gk, gl⟫)) / ‖gl‖ ^ 2) • gl := by
    rw [unfoldedChord_eq, T.A_k_eq, T.A_l_eq, ← hgk, ← hgl]
  rw [hgk] at hwk hgk0 hobl hQsq hchord
  rw [hgl] at hwl hgl0 hobl hQsq hchord
  obtain ⟨a, c, haσ, hcσ, hLk, hLl, hturn, hperpk, hperpl⟩ :=
    mirror_face_coords v k l hin hcombo hwk hwl hgk0 hgl0 hobl hQ0 hQsq hN0 hσ0
      hskew hT0 T.scale hchord hCL
  obtain ⟨b, hb⟩ : ∃ z, z = Qk * σ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ z, z = √(1 - a ^ 2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ z, z = a * c / σ := ⟨_, rfl⟩
  have hb0 : 0 < b := hb ▸ mul_pos hQ0 hσ0
  have hd2 : 1 - a ^ 2 = Qk ^ 2 + m ^ 2 := by
    have h3 : (m * σ) ^ 2 = a ^ 2 * c ^ 2 := by
      rw [hm, div_mul_cancel₀ _ hσ0.ne', mul_pow]
    refine mul_right_cancel₀ (pow_ne_zero 2 hσ0.ne') ?_
    linear_combination (-1 : ℝ) * h3 - a ^ 2 * hcσ - haσ
  have hd0 : 0 < 1 - a ^ 2 := by
    rw [hd2]
    positivity
  have hdpos : 0 < d := hd ▸ Real.sqrt_pos.mpr hd0
  have hdsq : d ^ 2 = 1 - a ^ 2 := hd ▸ Real.sq_sqrt hd0.le
  have hsplit : d ^ 2 = b ^ 2 + c ^ 2 := by
    rw [hdsq, haσ, hb, hcσ]
    ring
  have hconst : MirrorConstants a b c d := ⟨hb0, hdpos, hsplit, by rw [hdsq]; ring⟩
  -- the sign of the running term
  obtain ⟨η, hη, hηc⟩ : ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ η * R.row.key.c₀ = m / Qk := by
    have hc0 : R.row.key.c₀ = |m| / Qk := by
      rw [Key.c₀, ← hQk, ← hσk]
      congr 1
      rw [← Real.sqrt_sq_eq_abs]
      congr 1
      have h1 : m ^ 2 = (1 - Qk ^ 2) - a ^ 2 := by linear_combination (-1 : ℝ) * hd2
      rw [h1, haσ]
      ring
    rcases le_or_gt 0 m with h | h
    · exact ⟨1, Or.inl rfl, by rw [hc0, abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [hc0, abs_of_neg h]; ring⟩
  have h0 : a * c / b = η * R.row.key.c₀ := by
    rw [hηc, hm, hb]
    field_simp
  have h1 : (1 - c ^ 2) / b = R.row.key.c₁ := by
    rw [hcσ, hb, Key.c₁, ← hQk, ← hσk]
    field_simp
    ring
  obtain ⟨θ, hθ⟩ : ∃ z, z = Real.arctan (η * R.row.key.c₀) := ⟨_, rfl⟩
  have hsqrt : √(1 + (η * R.row.key.c₀) ^ 2) = d / Qk := by
    have h2 : 1 + (η * R.row.key.c₀) ^ 2 = (d / Qk) ^ 2 := by
      rw [hηc, div_pow, div_pow, hdsq, hd2]
      field_simp
    rw [h2, Real.sqrt_sq (div_pos hdpos hQ0).le]
  have hct : Real.cos θ = Qk / d := by
    rw [hθ, Real.cos_arctan, hsqrt, one_div_div]
  have hst : Real.sin θ = a * c / σ / d := by
    rw [hθ, Real.sin_arctan, hsqrt, hηc, ← hm]
    field_simp
  rw [← hm] at hLk hLl
  have hin0 : mirrorSideIn v k l A L = w (-Qk) m a := by
    rw [mirrorSideIn, hLl, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  have hout0 : mirrorSideOut v k l A L = w Qk m a := by
    rw [mirrorSideOut, hLk, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  -- the motion of the closed path
  obtain ⟨M, hM⟩ : ∃ z, z = mirrorMotion v k l := ⟨_, rfl⟩
  have hMl (z : Point) :
      M.linearIsometryEquiv z = faceTurn v k (faceTurn v l z) := by
    rw [hM]
    rfl
  have hinv (n' : Face) (z : Point) : faceTurn v n' (faceTurn v n' z) = z :=
    Submodule.reflection_reflection _ z
  have hperp (n' : Face) (z : Point) (h : ⟪grad v n', z⟫ = 0) : faceTurn v n' z = z := by
    rw [faceTurn_apply, h, mul_zero, zero_div, zero_smul, sub_zero]
  have hMin : M.linearIsometryEquiv (w (-Qk) m a) = w Qk m a := by
    have h2 : w (-Qk) m a = L⁻¹ • faceTurn v l (unfoldedChord v k l A) := by
      rw [hLl, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
    rw [hMl, h2, map_smul, map_smul, hinv, hLk, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  have hMA : M A = A + L • w Qk m a := by
    obtain ⟨C, hC⟩ : ∃ z, z = unfoldedChord v k l A := ⟨_, rfl⟩
    rw [← hC] at hLk
    have h2 : M A = faceMirror v k (faceMirror v l A) := by
      rw [hM]
      rfl
    have h4 : faceMirror v l A = C + faceMirror v k A := by
      rw [faceMirror_apply, faceMirror_apply, hC, unfoldedChord, sub_add_cancel]
    have h5 : faceMirror v k (faceMirror v k A) = A := by
      rw [faceMirror_apply, faceMirror_apply]
      conv_lhs => rw [reflectFace]
      rw [bary_reflectFace_self T.independent, reflectFace, mul_neg, neg_div, neg_smul,
        sub_neg_eq_add, sub_add_cancel]
    have h6 := (faceMirror v k).map_vadd (faceMirror v k A) C
    rw [vadd_eq_add, vadd_eq_add, faceMirror_linear, h5, hLk] at h6
    rw [h2, h4, h6, add_comm]
  have hM2 : M.linearIsometryEquiv (w 0 (-σ) c) = w 0 (-σ) c := by
    rw [hMl, hperp _ _ hperpl, hperp _ _ hperpk]
  have hM1 : M.linearIsometryEquiv (w (-(a / σ)) (-(Qk * c)) (-(σ * Qk))) =
      w (-(a / σ)) (Qk * c) (σ * Qk) := by
    rw [hMl, hturn, hinv]
  refine ⟨η, a, b, c, d, hη, hconst, by rw [← hQk, ← hσk]; exact hb, h0, h1, fun X => ?_⟩
  rw [← hδ, ← hM, ← hθ]
  have hMp : M (A - X • w (-Qk) m a) = A + (L - X) • w Qk m a := by
    have h2 := M.map_vadd A (-(X • w (-Qk) m a))
    rw [vadd_eq_add, vadd_eq_add, map_neg, map_smul, hMin, hMA] at h2
    rw [sub_eq_neg_add, h2]
    module
  have hbase : e (A - X • w (-Qk) m a) =
      azimuthParts δ (X * Qk) (-(X * (a * c / σ))) (-(X * a)) := by
    rw [he.apply, ← hE, ← hm, sub_sub_cancel_left, map_neg, map_smul, hEw]
    ext i
    fin_cases i <;> simp [azimuthParts] <;> ring
  have himage : e (M (A - X • w (-Qk) m a)) =
      azimuthParts δ ((L - X) * Qk) ((L - X) * (a * c / σ)) ((L - X) * a) := by
    rw [hMp, he.apply, ← hE, ← hm, add_sub_cancel_left, map_smul, hEw]
    ext i
    fin_cases i <;> simp [azimuthParts] <;> ring
  rw [hm] at hMin hin0 hout0 hMp
  rw [hm] at hbase himage
  obtain ⟨o, hframe, ho0⟩ := mirrorFrame_of_coords e M hconst hQ0 hσ0 hb haσ hcσ hct hst (hE ▸ hEw)
    hbase himage hMin hM1 hM2
  exact ⟨o, _, hframe, by rw [hin0], by rw [hout0]; exact hMp, by rw [ho0, hin0],
    by rw [ho0, hMin, hout0]⟩

/-- **The azimuths of the two sides are inside the opening.** -/
theorem row_mirror_azimuths {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ}
    {hL : 0 < L} (R : PhysicalRow v hv L hL) (hC : R.row.owner = .c3) {A B P Q : Point} {κ : ℝ}
    (T : MirrorTriangle v (R.ρ 0) (R.ρ 1) (R.ρ 2) (R.ρ 3) A B P Q κ L) {η : ℝ}
    (hη : η = 1 ∨ η = -1) :
    areaFrozenAngle v L hL R.ρ R.row.key + Real.arctan (η * R.row.key.c₀) ∈
        Ioo 0 R.row.key.angle ∧
      areaFrozenAngle v L hL R.ρ R.row.key - Real.arctan (η * R.row.key.c₀) ∈
        Ioo 0 R.row.key.angle := by
  have h1 := arctan_c₀_lt_frozen R hC T
  have h2 := R.frozen_le_half
  have h00 : 0 ≤ Real.arctan R.row.key.c₀ :=
    Real.arctan_nonneg.mpr (div_nonneg (Real.sqrt_nonneg _) R.row.key.Qpos.le)
  have hβ := R.row.key.anglePos
  rcases hη with rfl | rfl
  · rw [one_mul]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rw [neg_one_mul, Real.arctan_neg]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end HearingTetrahedra.Wave.RowEvaluation
