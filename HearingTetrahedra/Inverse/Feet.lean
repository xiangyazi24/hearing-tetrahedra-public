import HearingTetrahedra.AreaNormals.OpenFeet
import HearingTetrahedra.ActiveRow.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Opposite-edge feet and axial projections

Feet lemma and the first-active row table.  The area vectors are divided by their common
barycentric scale.  With this normalization the four barycentric coordinates at the common
perpendicular are exactly the axial projections divided by the squared resultant.
-/

noncomputable section

namespace HearingTetrahedra.Inverse

open Matrix WithLp TetraGram AreaNormals ActiveRow
open scoped RealInnerProductSpace

/-- The common positive scale relating outward area vectors to barycentric
gradients. -/
def normalScale (w : Face → Point) : ℝ := |signedContent w| / 2

/-- Outward area normals in the common barycentric scale. -/
def barycentricNormal (w : Face → Point) (i : Face) : Vec :=
  (normalScale w)⁻¹ • outwardAreaVector w i

/-- The resultant of the active pair in an ordered opposite-edge partition. -/
def activeAxis (w : Face → Point) (σ : Equiv.Perm Face) : Vec :=
  barycentricNormal w (σ 0) + barycentricNormal w (σ 1)

/-- The resultant of the mirror pair in an ordered opposite-edge partition. -/
def mirrorAxis (w : Face → Point) (σ : Equiv.Perm Face) : Vec :=
  barycentricNormal w (σ 2) + barycentricNormal w (σ 3)

/-- Squared length of the active resultant. -/
def resultantSq (w : Face → Point) (σ : Equiv.Perm Face) : ℝ :=
  activeAxis w σ ⬝ᵥ activeAxis w σ

/-- The four axial projections, active pair first and mirror pair second. -/
def axialProjections (w : Face → Point) (σ : Equiv.Perm Face) : Face → ℝ :=
  ![barycentricNormal w (σ 0) ⬝ᵥ activeAxis w σ / resultantSq w σ,
    barycentricNormal w (σ 1) ⬝ᵥ activeAxis w σ / resultantSq w σ,
    barycentricNormal w (σ 2) ⬝ᵥ mirrorAxis w σ / resultantSq w σ,
    barycentricNormal w (σ 3) ⬝ᵥ mirrorAxis w σ / resultantSq w σ]

/-- Two open feet and the two orthogonality equations defining their common
perpendicular. -/
structure OpenOppositeFeet (w : Face → Point) (σ : Equiv.Perm Face) where
  /-- Barycentric parameter on the mirror edge. -/
  s : ℝ
  /-- Barycentric parameter on the active edge. -/
  t : ℝ
  /-- The mirror foot lies in the open edge. -/
  s_mem : s ∈ Set.Ioo 0 1
  /-- The active foot lies in the open edge. -/
  t_mem : t ∈ Set.Ioo 0 1
  /-- The displacement is perpendicular to the mirror edge. -/
  mirror_perp : footDisplacement w σ s t ⬝ᵥ ofLp (w (σ 3) - w (σ 2)) = 0
  /-- The displacement is perpendicular to the active edge. -/
  active_perp : footDisplacement w σ s t ⬝ᵥ ofLp (w (σ 1) - w (σ 0)) = 0

/-- The barycentric scale is positive on a nondegenerate tetrahedron. -/
theorem normalScale_pos (w : Face → Point) (hw : AffineIndependent ℝ w) :
    0 < normalScale w :=
  div_pos (abs_pos.mpr (signedContent_ne_zero w hw)) two_pos

/-- The scaled area normals balance in every face ordering. -/
theorem barycentric_balance (w : Face → Point) (σ : Equiv.Perm Face) :
    barycentricNormal w (σ 0) + barycentricNormal w (σ 1) +
      barycentricNormal w (σ 2) + barycentricNormal w (σ 3) = 0 := by
  simp only [barycentricNormal, ← smul_add, outward_balance, smul_zero]

/-- The two normalizations of outward area normals coincide. -/
theorem barycentricNormal_eq_baryNormal (w : Face → Point) (i : Face) :
    barycentricNormal w i = Geometry.baryNormal w i := by
  unfold barycentricNormal Geometry.baryNormal normalScale volume
  congr 1
  ring

/-- The two pair resultants are opposite vectors. -/
theorem mirror_axis_eq_neg (w : Face → Point) (σ : Equiv.Perm Face) :
    mirrorAxis w σ = -activeAxis w σ := by
  have h := barycentric_balance w σ
  calc
    mirrorAxis w σ =
        (barycentricNormal w (σ 0) + barycentricNormal w (σ 1) +
          barycentricNormal w (σ 2) + barycentricNormal w (σ 3)) - activeAxis w σ := by
      dsimp [mirrorAxis, activeAxis]
      abel
    _ = -activeAxis w σ := by rw [h, zero_sub]

/-- The common perpendicular is the negative normalized active resultant.
Its length is the reciprocal resultant length. -/
theorem displacement_of_openFeet (w : Face → Point) (hw : AffineIndependent ℝ w)
    (σ : Equiv.Perm Face) (f : OpenOppositeFeet w σ) :
    footDisplacement w σ f.s f.t =
      -((resultantSq w σ)⁻¹ • activeAxis w σ) := by
  let V := footDisplacement w σ f.s f.t
  let A := outwardAreaVector w (σ 0)
  let B := outwardAreaVector w (σ 1)
  let C := outwardAreaVector w (σ 2)
  let D := outwardAreaVector w (σ 3)
  let d := normalScale w
  have hd : 0 < d := normalScale_pos w hw
  obtain ⟨hA, hB, hC, hD⟩ := footDisplacement_products w σ f.s f.t
  obtain ⟨hunit, -, -, -, -, hdir, -, -⟩ :=
    open_feet_signed_tilt w hw σ f.s_mem f.t_mem f.mirror_perp f.active_perp
  have hVne : V ≠ 0 := by
    intro hV
    dsimp [V] at hV
    rw [hV, zero_dotProduct] at hA
    have hp : -(1 - f.t) * d < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr f.t_mem.2)) hd
    dsimp [d, normalScale] at hp
    linarith
  have hlenV : 0 < len V := len_pos hVne
  have hVdir : V = len V • footDirection w σ f.s f.t := by
    dsimp [footDirection]
    rw [smul_smul, mul_inv_cancel₀ hlenV.ne', one_smul]
  have hWne : A + B ≠ 0 := by
    intro hW
    have hz : footDirection w σ f.s f.t = 0 := by rw [hdir, hW]; simp
    rw [hz, zero_dotProduct] at hunit
    norm_num at hunit
  have hlenW : 0 < len (A + B) := len_pos hWne
  have hVrepr : V = -((len V * (len (A + B))⁻¹) • (A + B)) := by
    calc
      V = len V • footDirection w σ f.s f.t := hVdir
      _ = -((len V * (len (A + B))⁻¹) • (A + B)) := by
        rw [hdir, smul_smul, ← neg_smul]
        congr 1
        ring
  have hVsum : V ⬝ᵥ (A + B) = -d := by
    rw [dotProduct_add, hA, hB]
    dsimp [d, normalScale]
    ring
  have hlen : len V * len (A + B) = d := by
    rw [hVrepr, neg_dotProduct, smul_dotProduct, smul_eq_mul, ← len_sq] at hVsum
    have he : -((len V * (len (A + B))⁻¹) * len (A + B) ^ 2) =
        -(len V * len (A + B)) := by
      field_simp [hlenW.ne']
    rw [he] at hVsum
    linarith
  have haxis : activeAxis w σ = d⁻¹ • (A + B) := by
    dsimp [activeAxis, barycentricNormal, A, B, d]
    rw [smul_add]
  change V = -(((activeAxis w σ ⬝ᵥ activeAxis w σ)⁻¹) • activeAxis w σ)
  rw [haxis]
  rw [hVrepr, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← len_sq]
  simp only [smul_smul, ← neg_smul]
  congr 1
  field_simp [hd.ne', hlenW.ne']
  nlinarith [hlen]

/-- The squared active resultant is positive at open opposite-edge feet. -/
theorem resultantSq_pos_of_openFeet (w : Face → Point) (hw : AffineIndependent ℝ w)
    (σ : Equiv.Perm Face) (f : OpenOppositeFeet w σ) : 0 < resultantSq w σ := by
  have hd : 0 < normalScale w := normalScale_pos w hw
  obtain ⟨hA, -⟩ := footDisplacement_products w σ f.s f.t
  have hUne : activeAxis w σ ≠ 0 := by
    intro hU
    have hV := displacement_of_openFeet w hw σ f
    rw [hU] at hV
    simp only [smul_zero, neg_zero] at hV
    rw [hV, zero_dotProduct] at hA
    have hp : -(1 - f.t) * normalScale w < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr f.t_mem.2)) hd
    dsimp [normalScale] at hp
    linarith
  have hs : 0 ≤ activeAxis w σ ⬝ᵥ activeAxis w σ :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (activeAxis w σ i)
  exact lt_of_le_of_ne hs (Ne.symm (mt dotProduct_self_eq_zero.mp hUne))

/-- Feet lemma: the active barycentric coordinates are the active axial
projections, and the mirror coordinates are the mirror axial projections. -/
theorem feet_coordinates (w : Face → Point) (hw : AffineIndependent ℝ w)
    (σ : Equiv.Perm Face) (f : OpenOppositeFeet w σ) :
    1 - f.t = barycentricNormal w (σ 0) ⬝ᵥ activeAxis w σ / resultantSq w σ ∧
    f.t = barycentricNormal w (σ 1) ⬝ᵥ activeAxis w σ / resultantSq w σ ∧
    1 - f.s = barycentricNormal w (σ 2) ⬝ᵥ mirrorAxis w σ / resultantSq w σ ∧
    f.s = barycentricNormal w (σ 3) ⬝ᵥ mirrorAxis w σ / resultantSq w σ := by
  let V := footDisplacement w σ f.s f.t
  let d := normalScale w
  let U := activeAxis w σ
  have habs : |signedContent w| ≠ 0 := abs_ne_zero.mpr (signedContent_ne_zero w hw)
  have hQ : 0 < resultantSq w σ := resultantSq_pos_of_openFeet w hw σ f
  have hsep := displacement_of_openFeet w hw σ f
  obtain ⟨hA0, hB0, hC0, hD0⟩ := footDisplacement_products w σ f.s f.t
  have hA : V ⬝ᵥ barycentricNormal w (σ 0) = -(1 - f.t) := by
    rw [barycentricNormal, dotProduct_smul, smul_eq_mul, hA0]
    dsimp [d, normalScale]
    field_simp [habs]
  have hB : V ⬝ᵥ barycentricNormal w (σ 1) = -f.t := by
    rw [barycentricNormal, dotProduct_smul, smul_eq_mul, hB0]
    dsimp [d, normalScale]
    field_simp [habs]
  have hC : V ⬝ᵥ barycentricNormal w (σ 2) = 1 - f.s := by
    rw [barycentricNormal, dotProduct_smul, smul_eq_mul, hC0]
    dsimp [d, normalScale]
    field_simp [habs]
  have hD : V ⬝ᵥ barycentricNormal w (σ 3) = f.s := by
    rw [barycentricNormal, dotProduct_smul, smul_eq_mul, hD0]
    dsimp [d, normalScale]
    field_simp [habs]
  have hM := mirror_axis_eq_neg w σ
  have active_coord (N : Vec) (x : ℝ) (h : V ⬝ᵥ N = -x) :
      x = N ⬝ᵥ U / resultantSq w σ := by
    dsimp [V, U] at h ⊢
    rw [hsep, neg_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm U N] at h
    field_simp [hQ.ne'] at h
    apply (eq_div_iff hQ.ne').2
    linear_combination h
  have mirror_coord (N : Vec) (x : ℝ) (h : V ⬝ᵥ N = x) :
      x = N ⬝ᵥ mirrorAxis w σ / resultantSq w σ := by
    dsimp [V, U] at h ⊢
    rw [hsep, neg_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm U N] at h
    field_simp [hQ.ne'] at h
    apply (eq_div_iff hQ.ne').2
    rw [hM, dotProduct_neg]
    linear_combination -h
  exact ⟨active_coord _ _ hA, active_coord _ _ hB,
    mirror_coord _ _ hC, mirror_coord _ _ hD⟩

/-- In barycentric coordinates the two feet are the normalized axial
projections. -/
theorem axialProjections_eq_feet (w : Face → Point) (hw : AffineIndependent ℝ w)
    (σ : Equiv.Perm Face) (f : OpenOppositeFeet w σ) :
    axialProjections w σ = ![1 - f.t, f.t, 1 - f.s, f.s] := by
  obtain ⟨h0, h1, h2, h3⟩ := feet_coordinates w hw σ f
  funext i
  fin_cases i
  · simpa [axialProjections] using h0.symm
  · simpa [axialProjections] using h1.symm
  · simpa [axialProjections] using h2.symm
  · simpa [axialProjections] using h3.symm

/-- Open common-perpendicular feet make all four axial projections strictly
positive. -/
theorem axialProjections_pos_of_openFeet (w : Face → Point)
    (hw : AffineIndependent ℝ w) (σ : Equiv.Perm Face) (f : OpenOppositeFeet w σ) :
    ∀ i, 0 < axialProjections w σ i := by
  rw [axialProjections_eq_feet w hw σ f]
  intro i
  fin_cases i
  · exact sub_pos.mpr f.t_mem.2
  · exact f.t_mem.1
  · exact sub_pos.mpr f.s_mem.2
  · exact f.s_mem.1

/-- The kinds of rows for which the two feet are interior points of their edges. -/
def OpenRowSlot : Slot → Prop
  | .c3 | .ordinaryHA | .tieI | .tieK => True
  | _ => False

end HearingTetrahedra.Inverse
