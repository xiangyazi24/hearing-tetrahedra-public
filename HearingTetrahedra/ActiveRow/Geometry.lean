import HearingTetrahedra.AreaNormals.OpenFeet
import HearingTetrahedra.ActiveRow.Weights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Physical keys of first-active rows
The key, the skew, the angle and the signed azimuth of the marked pair. The tetrahedron vertex
data are in common clock units. The final clock input is the length of a developed reflection
chord, not a spectral key.
-/

noncomputable section
namespace HearingTetrahedra.ActiveRow.Geometry
open Matrix Real TetraGram AreaNormals WithLp

/-- Barycentric outward normal of a tetrahedron in the given length units. -/
def baryNormal (v : Face → Point) (i : Face) : Vec :=
  (3 * volume v)⁻¹ • outwardAreaVector v i

/-- The sine of the unsigned skew of two opposite edges. -/
def edgeSkew (A B C D : Vec) : ℝ :=
  len ((A ⨯₃ B) ⨯₃ (C ⨯₃ D)) / (len (A ⨯₃ B) * len (C ⨯₃ D))

/-- Nonnegative real lengths are determined by their squares. -/
private theorem sameSq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2=y^2) :
    x=y := by
  calc x = sqrt (x^2) := (sqrt_sq hx).symm
       _ = sqrt (y^2) := congrArg sqrt h
       _ = y := sqrt_sq hy

/-- Length is absolutely homogeneous. -/
theorem lenScale (t : ℝ) (X : Vec) : len (t • X) = |t| * len X := by
  apply sameSq (len_nonneg _) (mul_nonneg (abs_nonneg _) (len_nonneg _))
  rw [len_sq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_pow, sq_abs, len_sq]
  ring

/-- The barycentric outward vectors balance in any face order. -/
theorem bary_balance (v : Face → Point) (e : Equiv.Perm Face) :
    baryNormal v (e 0) + baryNormal v (e 1) +
      baryNormal v (e 2) + baryNormal v (e 3) = 0 := by
  simp only [baryNormal, ← smul_add, outward_balance v e, smul_zero]

/-- Two equal scalar factors pull out of a three-dimensional cross product. -/
private theorem cross_scale (c : ℝ) (X Y : Vec) :
    (c • X) ⨯₃ (c • Y) = c ^ 2 • (X ⨯₃ Y) := by
  rw [LinearMap.map_smul₂, map_smul, smul_smul]
  congr 1
  ring

/-- The orientation of the area vectors does not change the absolute value of the triple product. -/
theorem outward_det_abs (w : Face → Point) {i j k : Face}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    |outwardAreaVector w i ⬝ᵥ (outwardAreaVector w j ⨯₃ outwardAreaVector w k)|
      = 9 * volume w ^ 2 / 2 := by
  by_cases hp : 0 < signedContent w
  · simpa [outwardAreaVector, if_pos hp] using areaVector_det w hij hik hjk
  · simpa [outwardAreaVector, if_neg hp] using areaVector_det w hij hik hjk

/-- The positive square root of D in the units of the input tetrahedron. -/
theorem bary_abs_det (w : Face → Point) (hw : AffineIndependent ℝ w) {i j k : Face}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    |baryNormal w i ⬝ᵥ (baryNormal w j ⨯₃ baryNormal w k)| = 1 / (6 * volume w) := by
  have hv := volume_pos w hw
  let c := (3 * volume w)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  change |(c • outwardAreaVector w i) ⬝ᵥ
    ((c • outwardAreaVector w j) ⨯₃ (c • outwardAreaVector w k))| = _
  rw [cross_scale]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, abs_mul,
    abs_of_pos hc, abs_of_pos (pow_pos hc 2)]
  rw [outward_det_abs w hij hik hjk]
  dsimp [c]
  field_simp [hv.ne']
  ring

/-- Every displacement from one edge line to the opposite line changes the
barycentric mirror-pair level by one, with no open-feet requirement. -/
theorem foot_level (w : Face → Point) (hw : AffineIndependent ℝ w)
    (e : Equiv.Perm Face) (s t : ℝ) :
    footDisplacement w e s t ⬝ᵥ (baryNormal w (e 2) + baryNormal w (e 3)) = 1 := by
  obtain ⟨_, _, hc, hd⟩ := footDisplacement_products w e s t
  have hn := abs_pos.mpr (signedContent_ne_zero w hw)
  simp only [baryNormal, dotProduct_add, dotProduct_smul, smul_eq_mul, hc, hd, volume]
  field_simp [hn.ne']
  ring

/-- The scalar sign of an interior dihedral's cosine. -/
theorem dot_cos (A B : Vec) (hA : 0 < len A) (hB : 0 < len B) :
    (len A * len B) * cos (opening A B) = -(A ⬝ᵥ B) := by
  rw [mul_comm (len A * len B), cos_opening,
    div_mul_cancel₀ _ (mul_ne_zero hA.ne' hB.ne')]

/-- Sine times the two lengths is the cross-product length. -/
theorem cross_open (A B : Vec) (hA : 0 < len A) (hB : 0 < len B) :
    len (A ⨯₃ B) = len A * len B * sin (opening A B) := by
  have hs' : 0 ≤ sin (opening A B) :=
    sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
  apply sameSq (len_nonneg _) (mul_nonneg (mul_nonneg hA.le hB.le) hs')
  calc
    len (A ⨯₃ B)^2 = len A^2 * len B^2 - (A ⬝ᵥ B)^2 := by
      rw [len_sq, cross_dot_cross, dotProduct_comm B A, ← len_sq A, ← len_sq B]
      ring
    _ = (len A*len B)^2 - ((len A*len B)*cos (opening A B))^2 := by
      rw [dot_cos A B hA hB]
      ring
    _ = (len A*len B)^2 * (1 - cos (opening A B)^2) := by ring
    _ = (len A*len B*sin (opening A B))^2 := by
      rw [show 1-cos (opening A B)^2 = sin (opening A B)^2 by
        linarith only [sin_sq_add_cos_sq (opening A B)]]
      ring

/-- Difference of the two reflected images of a point relative to the mirror axis. -/
def mirrorChord (u v X : Vec) : Vec :=
  (2 * (X ⬝ᵥ v)) • v - (2 * (X ⬝ᵥ u)) • u

/-- Squared length of the unfolded chord when the radial vector lies in the
normal plane. The coefficients of the two unit normals are not constrained in sign. -/
theorem mirrorChord_sq (u v : Vec) (r s : ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    len (mirrorChord u v (r • u + s • v))^2 =
      4 * (1 - (u ⬝ᵥ v)^2) * len (r • u + s • v)^2 := by
  simp only [len_sq, mirrorChord, sub_dotProduct, dotProduct_sub, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hu, hv,
    dotProduct_comm v u]
  ring

/-- A chord of length two at the common foot sets the magnitude of the
mirror resultant. The displacement is in unit-period coordinates, so the
two barycentric levels are one unit apart. -/
theorem clock_chord {r Q γ : ℝ} (hr : 0 < r) (hs : 0 ≤ sin γ)
    (hfoot : r * Q = 1) (hchord : 2^2 = 4 * (1-cos γ^2) * r^2) :
    Q = sin γ := by
  have hs₂ : 1-cos γ^2=sin γ^2 := by linarith only [sin_sq_add_cos_sq γ]
  rw [hs₂] at hchord
  have h : (sin γ*r)^2=1 := by
    rw [mul_pow]
    linarith only [hchord]
  have h₁ : sin γ*r=1 := sameSq (mul_nonneg hs hr.le) zero_le_one (by simpa using h)
  apply mul_right_cancel₀ hr.ne'
  rw [mul_comm Q r, hfoot, h₁]

/-- The skew identity before imposing the period. -/
theorem raw_det_key {A B C D : Vec} (bal : A+B+C+D=0)
    (hA : 0<len A) (hB : 0<len B) (hC : 0<len C) (hD : 0<len D)
    (hu : len (A ⨯₃ B) ≠ 0) (hv : len (C ⨯₃ D) ≠ 0) :
    (len A*len B*len C*len D) * sin (opening A B) * sin (opening C D) *
      edgeSkew A B C D = |A ⬝ᵥ (B ⨯₃ C)| * len (A+B) := by
  have h : len (A ⨯₃ B) * len (C ⨯₃ D) * edgeSkew A B C D =
      |A ⬝ᵥ (B ⨯₃ C)| * len (A+B) := by
    rw [mul_comm (len (A ⨯₃ B)*len (C ⨯₃ D)), edgeSkew,
      div_mul_cancel₀ _ (mul_ne_zero hu hv), opposite_cross bal, lenScale]
  rw [← h, cross_open A B hA hB, cross_open C D hC hD]
  ring

/-- Physical key projection including nonopen boundary feet. -/
theorem sigma_sin_active {A B C D : Vec} (bal : A+B+C+D=0)
    (hA : 0<len A) (hB : 0<len B) (hC : 0<len C) (hD : 0<len D)
    (hu : len (A ⨯₃ B) ≠ 0) (hv : len (C ⨯₃ D) ≠ 0)
    (hg : 0 < sin (opening C D)) (clock : len (C+D)=sin (opening C D)) :
    edgeSkew A B C D * sin (opening A B) =
      |A ⬝ᵥ (B ⨯₃ C)| / (len A*len B*len C*len D) := by
  have hbal : A+B = -(C+D) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [← add_assoc] using bal
  have hlen : len (A+B) = len (C+D) := by
    rw [hbal, len, len, neg_dotProduct_neg]
  have h := raw_det_key bal hA hB hC hD hu hv
  rw [hlen,clock] at h
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hA.ne' hB.ne') hC.ne') hD.ne')).mpr
  apply mul_right_cancel₀ hg.ne'
  calc
    _ = (len A*len B*len C*len D) *sin (opening A B)*sin (opening C D)*edgeSkew A B C D := by ring
    _ = _ := h

/-- Conversion of lengths of outward normals to face areas in barycentric units. -/
theorem len_bary (w : Face → Point) (hw : AffineIndependent ℝ w) (i : Face) :
    len (baryNormal w i)=faceArea w i / (3*volume w) := by
  have hv := volume_pos w hw
  have h : len (outwardAreaVector w i) = len (areaVector w i) := by
    by_cases hp : 0 < signedContent w
    · rw [outwardAreaVector, if_pos hp, len, len, neg_dotProduct_neg]
    · rw [outwardAreaVector, if_neg hp]
  rw [baryNormal,lenScale,h,areaVector,lenScale,len_eq_norm,faceArea,normal,
    abs_of_pos (inv_pos.mpr (show (0:ℝ)<3*volume w by positivity)),
    abs_of_pos (by norm_num : 0<(2:ℝ)⁻¹)]
  ring

/-- Unit vector along a nonzero normal. -/
def unitVec (T : Vec) : Vec := (len T)⁻¹ • T

/-- The normalized normal is a unit vector. -/
theorem unit_len_sq (T : Vec) (hT : 0<len T) : unitVec T ⬝ᵥ unitVec T=1 := by
  rw [unitVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←len_sq]
  field_simp [hT.ne']

/-- Derive the mirror clock from a length-two reflected chord at a radial
common foot. All inputs are pre-key
position or length measurements. -/
theorem clock_at_foot (C D V : Vec) (hc : 0<len C) (hd : 0<len D)
    (signedGap : V ⬝ᵥ (C+D)=1)
    (radial : ∃ μ : ℝ, V=μ • (C+D))
    (measured : len (mirrorChord (unitVec C) (unitVec D) V)=2) :
    len (C+D)=sin (opening C D) := by
  obtain ⟨μ,hμ⟩ := radial
  have hgap := signedGap
  rw [hμ,smul_dotProduct,smul_eq_mul,←len_sq] at hgap
  have hμp : 0<μ := by
    by_contra h
    have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (sq_nonneg (len (C+D)))
    linarith only [hh,hgap]
  have hv : 0<len V := by
    apply len_pos
    intro hz
    rw [hz,zero_dotProduct] at signedGap
    norm_num at signedGap
  have hprod : len V*len (C+D)=1 := by
    rw [hμ,lenScale,abs_of_pos hμp]
    calc _ = μ*len (C+D)^2 := by ring
         _ = 1 := hgap
  have hrad : (μ*len C) • unitVec C + (μ*len D) • unitVec D = V := by
    rw [hμ,unitVec,unitVec,smul_smul,smul_smul,smul_add]
    rw [mul_assoc,mul_inv_cancel₀ hc.ne',mul_one,mul_assoc,mul_inv_cancel₀ hd.ne',mul_one]
  have hcos : unitVec C ⬝ᵥ unitVec D= -cos (opening C D) := by
    rw [unitVec,unitVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,cos_opening]
    field_simp [hc.ne',hd.ne']
  have hs := mirrorChord_sq (unitVec C) (unitVec D) (μ*len C) (μ*len D)
    (unit_len_sq C hc) (unit_len_sq D hd)
  rw [hrad,measured,hcos,neg_sq] at hs
  exact clock_chord hv (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)) hprod hs

/-- Physical key of the tetrahedral face permutation, for a radial
marked foot and a developed chord of the measured length two. Neither
open-foot assumptions nor the desired key equations are arguments. -/
theorem tetrahedron_key (w : Face → Point) (hw : AffineIndependent ℝ w)
    (e : Equiv.Perm Face) (s t : ℝ)
    (radial : ∃ μ : ℝ, footDisplacement w e s t =
      μ • (baryNormal w (e 2)+baryNormal w (e 3)))
    (measured : len (mirrorChord (unitVec (baryNormal w (e 2))) (unitVec (baryNormal w (e 3)))
       (footDisplacement w e s t))=2) :
    let a := baryNormal w
    len (a (e 2)+a (e 3)) = sin (opening (a (e 2)) (a (e 3))) ∧
    edgeSkew (a (e 0)) (a (e 1)) (a (e 2)) (a (e 3)) * sin (opening (a (e 0)) (a (e 1))) =
      (1/(6*volume w))/(len (a (e 0))*len (a (e 1))*len (a (e 2))*len (a (e 3))) := by
  dsimp only
  have pos (i : Face) : 0 < len (baryNormal w (e i)) := by
    rw [len_bary w hw]
    exact div_pos (faceArea_pos w hw _) (mul_pos (by norm_num) (volume_pos w hw))
  have cnz (i j k : Face) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
      0 < len (baryNormal w (e j) ⨯₃ baryNormal w (e k)) := by
    apply len_pos
    intro hz
    have h := bary_abs_det w hw (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk)
    rw [hz,dotProduct_zero,abs_zero] at h
    have hp : 0<1/(6*volume w) := div_pos one_pos (mul_pos (by norm_num) (volume_pos w hw))
    linarith only [hp,h]
  have hu := cnz 2 0 1 (by decide) (by decide) (by decide)
  have hv := cnz 0 2 3 (by decide) (by decide) (by decide)
  have hc := clock_at_foot _ _ _ (pos 2) (pos 3) (foot_level w hw e s t) radial measured
  have hp := hv
  rw [cross_open _ _ (pos 2) (pos 3)] at hp
  have hg := pos_of_mul_pos_right hp (mul_nonneg (pos 2).le (pos 3).le)
  refine ⟨hc,?_⟩
  have h := sigma_sin_active (bary_balance w e) (pos 0) (pos 1) (pos 2) (pos 3) hu.ne' hv.ne' hg hc
  rw [bary_abs_det w hw (e.injective.ne (by decide : (0:Face)≠1))
    (e.injective.ne (by decide : (0:Face)≠2)) (e.injective.ne (by decide : (1:Face)≠2))] at h
  exact h

/-- Unsigned line skew cannot exceed one; no incidence or angle bound assumed. -/
theorem skew_le_one (A B C D : Vec) : edgeSkew A B C D ≤ 1 := by
  by_cases hz : len (A ⨯₃ B)=0
  · simp [edgeSkew,hz]
  by_cases hw : len (C ⨯₃ D)=0
  · simp [edgeSkew,hw]
  have hu := lt_of_le_of_ne (len_nonneg _) (Ne.symm hz)
  have hv := lt_of_le_of_ne (len_nonneg _) (Ne.symm hw)
  rw [edgeSkew,cross_open _ _ hu hv]
  exact (div_le_iff₀ (mul_pos hu hv)).2 (by
    rw [one_mul]
    exact mul_le_of_le_one_right (mul_nonneg hu.le hv.le) (sin_le_one _))

/-- Fill the finite-row statement from normal vectors and the length-two mark; its only
angular eligibility test is nonimage activity. -/
def keyOfMark (w : Face → Point) (hw : AffineIndependent ℝ w) (e : Equiv.Perm Face)
    (s t : ℝ)
    (radial : ∃ μ : ℝ, footDisplacement w e s t =
      μ • (baryNormal w (e 2)+baryNormal w (e 3)))
    (measured : len (mirrorChord (unitVec (baryNormal w (e 2))) (unitVec (baryNormal w (e 3)))
       (footDisplacement w e s t))=2)
    (active : ∀ z : ℤ, π / opening (baryNormal w (e 0)) (baryNormal w (e 1)) ≠ (z:ℝ)) :
    ActiveRow.Key := by
  let a := fun i : Face => baryNormal w (e i)
  let β := opening (a 0) (a 1)
  let sig := edgeSkew (a 0) (a 1) (a 2) (a 3)
  have h := tetrahedron_key w hw e s t radial measured
  have hq : 0<len (a 2+a 3) := by
    apply len_pos
    intro hz
    have hg := foot_level w hw e s t
    change footDisplacement w e s t ⬝ᵥ (a 2+a 3)=1 at hg
    rw [hz,dotProduct_zero] at hg
    norm_num at hg
  have ha (i : Face) : 0<len (a i) := by
    dsimp [a]
    rw [len_bary w hw]
    exact div_pos (faceArea_pos w hw _) (mul_pos (by norm_num) (volume_pos w hw))
  have hp : 0 < sig*sin β := by
    rw [show sig*sin β = _ from h.2]
    exact div_pos (div_pos one_pos (mul_pos (by norm_num) (volume_pos w hw)))
      (mul_pos (mul_pos (mul_pos (ha 0) (ha 1)) (ha 2)) (ha 3))
  have hsn : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
  have hsig : 0 < sig := pos_of_mul_pos_left hp hsn
  have hβs : 0 < sin β := pos_of_mul_pos_right hp hsig.le
  have hβ₀ : 0 < β := lt_of_le_of_ne (arccos_nonneg _) (by
    intro heq
    rw [←heq,sin_zero] at hβs
    exact lt_irrefl _ hβs)
  have hβπ : β<π := lt_of_le_of_ne (arccos_le_pi _) (by
    intro heq
    rw [heq,sin_pi] at hβs
    exact lt_irrefl _ hβs)
  exact { Q := len (a 2+a 3), skew := sig, angle := β, Qpos := hq,
          Qle := h.1.trans_le (sin_le_one _), skewPos := hsig,
          skewLe := skew_le_one _ _ _ _, anglePos := hβ₀, angleLt := hβπ, active := active }

/-- Common matched skew/angle and volume force equal positive area products;
the common measured heat product then forces equal heat multiplicities. -/
theorem common_heat_count {v P₁ P₂ q₁ q₂ σ β : ℝ}
    (hv : 0<v) (h₁ : 0<P₁) (h₂ : 0<P₂)
    (hkey₁ : σ*sin β=(1/(6*v))/P₁) (hkey₂ : σ*sin β=(1/(6*v))/P₂)
    (hheat : (3*v)^8 * q₁ * P₁^2 = (3*v)^8 * q₂ * P₂^2) :
    P₁=P₂ ∧ q₁=q₂ := by
  have hp := hkey₁.symm.trans hkey₂
  have hh := (div_eq_div_iff h₁.ne' h₂.ne').1 hp
  have hn : 1/(6*v) ≠ 0 := (div_pos one_pos (mul_pos (by norm_num) hv)).ne'
  have heq : P₁=P₂ := (mul_left_cancel₀ hn hh).symm
  refine ⟨heq,?_⟩
  rw [←heq] at hheat
  have H := mul_right_cancel₀ (pow_ne_zero 2 h₁.ne') hheat
  exact mul_left_cancel₀ (pow_ne_zero 8 (mul_ne_zero (by norm_num) hv.ne')) H

end HearingTetrahedra.ActiveRow.Geometry
