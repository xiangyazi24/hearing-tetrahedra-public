import HearingTetrahedra.PairedAreas.PairedGram
import HearingTetrahedra.HeatPairs.GermData
import HearingTetrahedra.HeatPairs.HullGram
import HearingTetrahedra.HeatPairs.OrthogonalSingleton
import HearingTetrahedra.HeatPairs.TypeData
import HearingTetrahedra.AreaNormals.TwoContactGram
import HearingTetrahedra.AreaNormals.CrelleRelation
import Mathlib.Tactic.LinearCombination

/-!
# Gram identities of an insertion on the sphere

Two face vectors `k`, `l` are retained and the other two, `c`, `d`, are inserted at one contact.
The circle through `0`, `k`, `k + l` has its centre in the plane of `k` and `l`, and the
insertion of `c` also lies on the sphere.  These facts give the circumradius identity and the
contact identity `(c·d) |k×l|² = (k·l) (c×d)·(k×l)`.  The labellings of the types `triangle false` and `single false` have this form.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open TetraGram CumulativeOrders ContactTypes Matrix WithLp
open scoped RealInnerProductSpace BigOperators

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Circumradius and contact identities for a sphere centred in the retained plane. -/
theorem contact_gram {k l c d O : E} {r α β : ℝ} (hbal : k + l + c + d = 0)
    (hO : O = α • k + β • (k + l)) (h₀ : ‖O‖ = r) (h₁ : ‖k - O‖ = r)
    (h₂ : ‖k + l - O‖ = r) (h₃ : ‖-c - O‖ = r) :
    4 * r ^ 2 * (‖k‖ ^ 2 * ‖l‖ ^ 2 - ⟪k, l⟫ ^ 2) = ‖k‖ ^ 2 * ‖l‖ ^ 2 * ‖k + l‖ ^ 2 ∧
      ⟪c, d⟫ * (‖k‖ ^ 2 * ‖l‖ ^ 2 - ⟪k, l⟫ ^ 2) =
        ⟪k, l⟫ * (⟪k, c⟫ * ⟪l, d⟫ - ⟪l, c⟫ * ⟪k, d⟫) := by
  have hd : d = -(k + l + c) := eq_neg_of_add_eq_zero_right hbal
  have e₁ := norm_sub_sq_real k O
  have e₂ := norm_sub_sq_real (k + l) O
  have e₃ := norm_sub_sq_real (-c) O
  have e₀ : ‖O‖ ^ 2 = ⟪O, O⟫ := (real_inner_self_eq_norm_sq O).symm
  rw [h₁, h₀] at e₁
  rw [h₂, h₀] at e₂
  rw [h₃, h₀, norm_neg] at e₃
  rw [h₀] at e₀
  have hz : ‖k + l‖ ^ 2 = ‖k‖ ^ 2 + 2 * ⟪k, l⟫ + ‖l‖ ^ 2 := norm_add_sq_real k l
  rw [hz] at e₂ ⊢
  rw [hO] at e₀ e₁ e₂ e₃
  rw [hd]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq, real_inner_comm k l,
    real_inner_comm k c, real_inner_comm l c] at e₀ e₁ e₂ e₃ ⊢
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hz] at e₀
  generalize ‖k‖ ^ 2 = A at *
  generalize ‖l‖ ^ 2 = B at *
  generalize ‖c‖ ^ 2 = C at *
  generalize ⟪k, l⟫ = j at *
  generalize ⟪k, c⟫ = e at *
  generalize ⟪l, c⟫ = f at *
  have f₁ : 2 * (α * A + β * (A + j)) = A := by linarith
  have f₂ : 2 * (α * (A + j) + β * (A + 2 * j + B)) = A + 2 * j + B := by linarith
  have f₃ : C + 2 * (α * e + β * (e + f)) = 0 := by linarith
  have ha : 2 * α * (A * B - j ^ 2) = -j * (A + 2 * j + B) := by
    linear_combination (A + 2 * j + B) * f₁ - (A + j) * f₂
  have hb : 2 * β * (A * B - j ^ 2) = A * (j + B) := by
    linear_combination A * f₂ - (A + j) * f₁
  have hr : 2 * r ^ 2 = α * A + β * (A + 2 * j + B) := by
    linear_combination 2 * e₀ + α * f₁ + β * f₂
  constructor
  · linear_combination 2 * (A * B - j ^ 2) * hr + A * ha + (A + 2 * j + B) * hb
  · linear_combination -(A * B - j ^ 2) * f₃ + e * ha + (e + f) * hb

end Abstract

/-- The inner product of the two retained area vectors. -/
def retainedInner (v : Face → Point) (σ : Equiv.Perm Face) : ℝ :=
  ⟪steps v (σ 0), steps v (σ 1)⟫
/-- The inner product of the two merged area vectors. -/
def mergedInner (v : Face → Point) (σ : Equiv.Perm Face) : ℝ :=
  ⟪steps v (σ 2), steps v (σ 3)⟫
/-- The Gram minor of the two retained area vectors. -/
def retainedMinor (v : Face → Point) (σ : Equiv.Perm Face) : ℝ :=
  faceArea v (σ 0) ^ 2 * faceArea v (σ 1) ^ 2 - retainedInner v σ ^ 2
/-- The Gram minor of the two merged area vectors. -/
def mergedMinor (v : Face → Point) (σ : Equiv.Perm Face) : ℝ :=
  faceArea v (σ 2) ^ 2 * faceArea v (σ 3) ^ 2 - mergedInner v σ ^ 2
/-- The squared length of the common resultant of the two pairs. -/
def axisSq (v : Face → Point) (σ : Equiv.Perm Face) : ℝ :=
  faceArea v (σ 0) ^ 2 + 2 * retainedInner v σ + faceArea v (σ 1) ^ 2
/-- The mixed Gram minor of the two pairs. -/
def mixedMinor (v : Face → Point) (σ : Equiv.Perm Face) : ℝ :=
  ⟪steps v (σ 0), steps v (σ 2)⟫ * ⟪steps v (σ 1), steps v (σ 3)⟫ -
    ⟪steps v (σ 1), steps v (σ 2)⟫ * ⟪steps v (σ 0), steps v (σ 3)⟫
/-- The Gram determinant of three area vectors, a function of the volume. -/
def volumeMinor (v : Face → Point) : ℝ := (9 * volume v ^ 2 / 2) ^ 2

/-- The common resultant is also the resultant of the merged pair. -/
theorem axisSq_eq_merged (v : Face → Point) (σ : Equiv.Perm Face) :
    axisSq v σ = faceArea v (σ 2) ^ 2 + 2 * mergedInner v σ + faceArea v (σ 3) ^ 2 := by
  have hb := relabel_balance v σ
  have h : steps v (σ 0) + steps v (σ 1) = -(steps v (σ 2) + steps v (σ 3)) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hb]
    abel
  have hn := congrArg (fun x : Point => ‖x‖ ^ 2) h
  simp only [norm_neg, norm_add_sq_real] at hn
  rw [axisSq, retainedInner, mergedInner, ← StrictTie.Outward.outward_norm v (σ 0),
    ← StrictTie.Outward.outward_norm v (σ 1), ← StrictTie.Outward.outward_norm v (σ 2),
    ← StrictTie.Outward.outward_norm v (σ 3)]
  exact hn

/-- The transverse identity of the two pairs: the mixed minor and the volume
minor split the product of the two pair minors. -/
theorem mixedMinor_sq (v : Face → Point) (σ : Equiv.Perm Face) :
    mixedMinor v σ ^ 2 + axisSq v σ * volumeMinor v = mergedMinor v σ * retainedMinor v σ := by
  have hdet := AreaNormals.CrelleRelation.physical_det v σ
  dsimp only at hdet
  rw [← AreaNormals.CrelleRelation.minors_dot] at hdet
  have hi (x y : Fin 3 → ℝ) : x ⬝ᵥ y = ⟪toLp 2 x, toLp 2 y⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toLp, ofLp_toLp,
      dotProduct_comm]
  rw [hi, hi, hi, hi, hi, hi] at hdet
  simp only [toLp_add, toLp_neg] at hdet
  have hd : steps v (σ 3) = -(steps v (σ 0) + steps v (σ 1) + steps v (σ 2)) :=
    eq_neg_of_add_eq_zero_right (relabel_balance v σ)
  have hn := congrArg (fun x : Point => ⟪x, x⟫) hd
  change AreaNormals.CrelleRelation.minors ⟪steps v (σ 0), steps v (σ 0)⟫
    ⟪steps v (σ 0) + steps v (σ 1), steps v (σ 0) + steps v (σ 1)⟫
    ⟪-steps v (σ 2), -steps v (σ 2)⟫ ⟪steps v (σ 0), steps v (σ 0) + steps v (σ 1)⟫
    ⟪steps v (σ 0), -steps v (σ 2)⟫ ⟪steps v (σ 0) + steps v (σ 1), -steps v (σ 2)⟫ = _ at hdet
  rw [volumeMinor, ← hdet]
  simp only [mixedMinor, axisSq, mergedMinor, retainedMinor, retainedInner, mergedInner,
    ← StrictTie.Outward.outward_norm v]
  change _ = (‖steps v (σ 2)‖ ^ 2 * ‖steps v (σ 3)‖ ^ 2 - _) * _
  simp only [← real_inner_self_eq_norm_sq] at hn ⊢
  rw [hn, hd]
  change _ + (⟪steps v (σ 0), steps v (σ 0)⟫ + _ + ⟪steps v (σ 1), steps v (σ 1)⟫) * _ = _ *
    (⟪steps v (σ 0), steps v (σ 0)⟫ * ⟪steps v (σ 1), steps v (σ 1)⟫ - _)
  simp only [AreaNormals.CrelleRelation.minors, inner_add_left, inner_add_right, inner_neg_left,
    inner_neg_right, real_inner_comm (steps v (σ 0)) (steps v (σ 1)),
    real_inner_comm (steps v (σ 0)) (steps v (σ 2)),
    real_inner_comm (steps v (σ 1)) (steps v (σ 2))]
  ring

/-- The Gram minor of two area vectors is a positive square. -/
theorem area_minor_pos {v : Face → Point} (hv : AffineIndependent ℝ v) {i j : Face}
    (hij : i ≠ j) :
    0 < faceArea v i ^ 2 * faceArea v j ^ 2 - ⟪steps v i, steps v j⟫ ^ 2 := by
  have hi : ⟪steps v i, steps v j⟫ = (areaGram v hv).gram i j := StrictTie.Outward.outward_inner v _ _
  rw [hi, areaGram_entry v hv, normalGram_eq_neg_cos v hv]
  have hp := mul_pos (mul_pos (faceArea_pos v hv i) (faceArea_pos v hv j))
    (sin_dihedral_pos v hv i j hij)
  apply (pow_pos hp 2).trans_eq
  linear_combination faceArea v i ^ 2 * faceArea v j ^ 2 *
    Real.sin_sq_add_cos_sq (dihedral v i j)

/-- The retained pair minor of a nondegenerate tetrahedron is positive. -/
theorem retainedMinor_pos {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) : 0 < retainedMinor v σ :=
  area_minor_pos hv (σ.injective.ne (by decide : (0 : Face) ≠ 1))

/-- The merged pair minor of a nondegenerate tetrahedron is positive. -/
theorem mergedMinor_pos {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) : 0 < mergedMinor v σ :=
  area_minor_pos hv (σ.injective.ne (by decide : (2 : Face) ≠ 3))

/-- The volume minor of a nondegenerate tetrahedron is positive. -/
theorem volumeMinor_pos {v : Face → Point} (hv : AffineIndependent ℝ v) : 0 < volumeMinor v := by
  have := volume_pos v hv
  unfold volumeMinor
  positivity

/-- The resultant of the two pairs is nonzero. -/
theorem axisSq_pos {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) : 0 < axisSq v σ := by
  have hG := retainedMinor_pos hv σ
  have ha := faceArea_pos v hv (σ 0)
  have hb := faceArea_pos v hv (σ 1)
  have hab := mul_pos ha hb
  have h : -(faceArea v (σ 0) * faceArea v (σ 1)) < retainedInner v σ := by
    unfold retainedMinor at hG
    nlinarith
  unfold axisSq
  nlinarith [sq_nonneg (faceArea v (σ 0) - faceArea v (σ 1))]

/-- The Gram facts of an insertion on the sphere, in terms of the common raw radius. -/
structure InsertionGeometry (v : Face → Point) (σ : Equiv.Perm Face) : Prop where
  /-- The retained dihedral angle is acute. -/
  retained_neg : retainedInner v σ < 0
  /-- The merged dihedral angle is obtuse. -/
  merged_pos : 0 < mergedInner v σ
  /-- The retained chord has the common circumradius. -/
  circumradius : 4 * rawMaximum v ^ 2 * retainedMinor v σ =
    faceArea v (σ 0) ^ 2 * faceArea v (σ 1) ^ 2 * axisSq v σ
  /-- The inserted point is on the sphere. -/
  contact : mergedInner v σ * retainedMinor v σ = retainedInner v σ * mixedMinor v σ ∨
    mergedInner v σ * retainedMinor v σ = -(retainedInner v σ * mixedMinor v σ)

/-- The contact identity with the mixed minor eliminated. -/
theorem InsertionGeometry.contact_sq {v : Face → Point} {σ : Equiv.Perm Face}
    (h : InsertionGeometry v σ) :
    mergedInner v σ ^ 2 * retainedMinor v σ ^ 2 = retainedInner v σ ^ 2 *
      (mergedMinor v σ * retainedMinor v σ - axisSq v σ * volumeMinor v) := by
  have hm := mixedMinor_sq v σ
  have hc : (mergedInner v σ * retainedMinor v σ) ^ 2 =
      (retainedInner v σ * mixedMinor v σ) ^ 2 := by
    rcases h.contact with e | e <;> rw [e]
    ring
  linear_combination hc + retainedInner v σ ^ 2 * hm

/-- The Gram facts from a centre in the retained plane, with either insertion on the sphere. -/
theorem insertionGeometry_of_center {v : Face → Point} {σ : Equiv.Perm Face} {O : Point}
    {α β : ℝ} (hj : retainedInner v σ < 0) (hq : 0 < mergedInner v σ)
    (hO : O = α • steps v (σ 0) + β • (steps v (σ 0) + steps v (σ 1)))
    (h₀ : ‖O‖ = rawMaximum v) (h₁ : ‖steps v (σ 0) - O‖ = rawMaximum v)
    (h₂ : ‖steps v (σ 0) + steps v (σ 1) - O‖ = rawMaximum v)
    (h₃ : ‖-steps v (σ 2) - O‖ = rawMaximum v ∨ ‖-steps v (σ 3) - O‖ = rawMaximum v) :
    InsertionGeometry v σ := by
  have hb := relabel_balance v σ
  have hz : ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2 = axisSq v σ := by
    rw [norm_add_sq_real, axisSq, retainedInner, ← StrictTie.Outward.outward_norm v (σ 0),
      ← StrictTie.Outward.outward_norm v (σ 1)]
    rfl
  have hn (i : Face) : ‖steps v i‖ = faceArea v i := StrictTie.Outward.outward_norm v i
  rcases h₃ with h₃ | h₃
  · obtain ⟨hc, hk⟩ := contact_gram hb hO h₀ h₁ h₂ h₃
    rw [hz, hn, hn] at hc
    rw [hn, hn] at hk
    exact ⟨hj, hq, hc, Or.inl hk⟩
  · have hb' : steps v (σ 0) + steps v (σ 1) + steps v (σ 3) + steps v (σ 2) = 0 := by
      rw [← hb]
      abel
    obtain ⟨hc, hk⟩ := contact_gram hb' hO h₀ h₁ h₂ h₃
    rw [hz, hn, hn] at hc
    rw [hn, hn, real_inner_comm] at hk
    refine ⟨hj, hq, hc, Or.inr ?_⟩
    change ⟪steps v (σ 2), steps v (σ 3)⟫ * _ = _
    rw [retainedMinor, retainedInner, mixedMinor]
    linear_combination hk

/-- The Gram facts of either contact summand of a C labelling. -/
theorem insertionGeometry_of_acuteSingleton {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (h : AcuteSingletonLabelling v σ) :
    InsertionGeometry v σ ∧ InsertionGeometry v ((Equiv.swap 1 2).trans σ) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hb := relabel_balance v σ
  have hr : rawMaximum v = ‖steps v (σ 0)‖ / 2 := by
    refine cumulativeRadius_of_singleton hv σ fun i => ?_
    fin_cases i
    · exact h₁.le
    · exact h₂.le
    · exact h₃.le
  have hbal (x y z w : Point) (hs : x + y + z + w = 0) (hy : ‖y‖ ^ 2 + ⟪x, y⟫ = 0) :
      ⟪y, z⟫ + ⟪y, w⟫ = 0 := by
    have e := congrArg (fun p : Point => ⟪y, p⟫) hs
    simp only [inner_add_right, inner_zero_right, real_inner_self_eq_norm_sq] at e
    rw [real_inner_comm] at hy
    linarith
  have hbc := hbal _ _ _ _ hb h₁
  have hcb := hbal _ _ _ _ (show steps v (σ 0) + steps v (σ 2) + steps v (σ 1) +
    steps v (σ 3) = 0 by rw [← hb]; abel) h₂
  have hk : 0 < ⟪steps v (σ 1), steps v (σ 3)⟫ :=
    AreaNormals.TwoContactGram.positive_of_negative_slack hb hbc hcb (by linarith)
  have hk' : 0 < ⟪steps v (σ 2), steps v (σ 3)⟫ := by
    rw [real_inner_comm] at hcb
    linarith
  have hneg (i : Face) (hi : ‖steps v (σ i)‖ ^ 2 + ⟪steps v (σ 0), steps v (σ i)⟫ = 0) :
      ⟪steps v (σ 0), steps v (σ i)⟫ < 0 := by
    have hp : 0 < ‖steps v (σ i)‖ := by
      rw [steps, StrictTie.Outward.outward_norm]
      exact faceArea_pos v hv _
    nlinarith
  have hO (x : Point) : (1 / 2 : ℝ) • steps v (σ 0) =
      (1 / 2 : ℝ) • steps v (σ 0) + (0 : ℝ) • (steps v (σ 0) + x) := by
    rw [zero_smul, add_zero]
  have hhalf : ‖(1 / 2 : ℝ) • steps v (σ 0)‖ = rawMaximum v := by
    rw [norm_smul, hr]
    norm_num
    ring
  have hhalf' : ‖steps v (σ 0) - (1 / 2 : ℝ) • steps v (σ 0)‖ = rawMaximum v := by
    rw [show steps v (σ 0) - (1 / 2 : ℝ) • steps v (σ 0) =
      (1 / 2 : ℝ) • steps v (σ 0) by module, hhalf]
  have htouch (i : Face) (hi : ‖steps v (σ i)‖ ^ 2 + ⟪steps v (σ 0), steps v (σ i)⟫ = 0) :
      ‖steps v (σ 0) + steps v (σ i) - (1 / 2 : ℝ) • steps v (σ 0)‖ = rawMaximum v := by
    rw [show steps v (σ 0) + steps v (σ i) - (1 / 2 : ℝ) • steps v (σ 0) =
      (1 / 2 : ℝ) • steps v (σ 0) + steps v (σ i) by module, ← hhalf]
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [norm_add_sq_real, real_inner_smul_left]
    linarith
  have htouch' (i : Face) (hi : ‖steps v (σ i)‖ ^ 2 + ⟪steps v (σ 0), steps v (σ i)⟫ = 0) :
      ‖-steps v (σ i) - (1 / 2 : ℝ) • steps v (σ 0)‖ = rawMaximum v := by
    rw [← htouch i hi, ← norm_neg]
    congr 1
    module
  constructor
  · exact insertionGeometry_of_center (hneg 1 h₁) hk' (hO _) hhalf hhalf' (htouch 1 h₁)
      (Or.inl (htouch' 2 h₂))
  · exact insertionGeometry_of_center (σ := (Equiv.swap 1 2).trans σ) (hneg 2 h₂) hk (hO _)
      hhalf hhalf' (htouch 2 h₂) (Or.inl (htouch' 1 h₁))

/-- A sphere centred at a positive combination of `0`, `x`, `x + y` has an
acute angle at the middle point. -/
theorem retained_inner_neg {x y O : Point} {r : ℝ}
    (B : PositiveBall (![0, x, x + y] : Fin 3 → Point) O r)
    (hG : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) :
    ⟪x, y⟫ < 0 ∧ ∃ α β : ℝ, O = α • x + β • (x + y) := by
  obtain ⟨hs, w, hw, hsum, hO⟩ := B
  have hO' : O = w 1 • x + w 2 • (x + y) := by
    rw [← hO]
    simp [Fin.sum_univ_three]
  refine ⟨?_, w 1, w 2, hO'⟩
  have h₀ : ‖O‖ = r := by simpa using hs 0
  have h₁ : ‖x - O‖ = r := by simpa using hs 1
  have h₂ : ‖x + y - O‖ = r := by simpa using hs 2
  have e₁ := norm_sub_sq_real x O
  have e₂ := norm_sub_sq_real (x + y) O
  rw [h₁, h₀] at e₁
  rw [h₂, h₀, norm_add_sq_real] at e₂
  rw [hO'] at e₁ e₂
  simp only [inner_add_left, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm x y] at e₁ e₂
  have hz : 0 < ‖x‖ ^ 2 + 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
    have hp : 0 ≤ ‖x‖ * ‖y‖ := by positivity
    have : -(‖x‖ * ‖y‖) < ⟪x, y⟫ := by nlinarith
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have ha : 2 * w 1 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) =
      -⟪x, y⟫ * (‖x‖ ^ 2 + 2 * ⟪x, y⟫ + ‖y‖ ^ 2) := by
    linear_combination (‖x‖ ^ 2 + 2 * ⟪x, y⟫ + ‖y‖ ^ 2) * e₁ - (‖x‖ ^ 2 + ⟪x, y⟫) * e₂
  have hpos := mul_pos (mul_pos two_pos (hw 1)) hG
  rw [ha] at hpos
  have := pos_of_mul_pos_left hpos hz.le
  linarith

/-- A row family bounded by an attained radius identifies the raw cumulative radius. -/
theorem rawMaximum_of_rows {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ σ) k))
    {R : ℝ} (hle : ∀ k, (g k).radius ≤ R) (hex : ∃ k, (g k).radius = R) : rawMaximum v = R := by
  classical
  obtain ⟨π, H⟩ := chart_fields v hv σ g
  have hr (k : Fin 3) : (g k).radius = (certificate v (π k)).radius := (H k).choose_spec.1
  have hcert (j : Fin 3) : (certificate v j).radius ≤ R := by
    have e := hr (π.symm j)
    rw [Equiv.apply_symm_apply] at e
    rw [← e]
    exact hle _
  have hmax (j : Fin 3) : (certificate v j).radius ≤ rawMaximum v := by
    unfold rawMaximum
    fin_cases j
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  apply le_antisymm
  · unfold rawMaximum
    exact max_le (hcert 0) (max_le (hcert 1) (hcert 2))
  · obtain ⟨k, hk⟩ := hex
    rw [← hk, hr k]
    exact hmax _

/-- The radius of the retained triangle is the raw cumulative radius. -/
theorem triangle_rawMaximum {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) {O : Point} {r : ℝ}
    (B : PositiveBall (![0, steps v (σ 0), steps v (σ 0) + steps v (σ 1)] : Fin 3 → Point) O r)
    (h₁ : ‖-steps v (σ 2) - O‖ ≤ r)
    (h₂ : ‖(steps v (σ 0) + steps v (σ 1) - -steps v (σ 2)) - O‖ ≤ r) : rawMaximum v = r := by
  let X := steps v (σ 0)
  let Z := X + steps v (σ 1)
  let Y := -steps v (σ 2)
  let g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ σ) k) :=
    fun k => Classical.choice (row_exists _)
  have hI : AffineIndependent ℝ (![0, X, Z, Y] : Face → Point) := by
    simpa only [supportChart, X, Z, Y] using areaChart_independent v hv σ
  have hmin (k : Fin 3) : MinimumRadius (cumulativeOrders Z X Y k) (g k).radius := by
    simpa only [cumulativeOrdersOfSteps, Function.comp_apply, X, Z, Y] using (g k).minimum
  have hgap := triangle_pair_gap PlanarComparison.triangle_comparison hI B h₁ h₂
    (fun k => (g k).radius) hmin
  refine rawMaximum_of_rows hv σ g (fun k => ?_) ⟨0, hgap.1⟩
  fin_cases k
  · exact hgap.1.le
  · exact hgap.2.1.le
  · exact hgap.2.2.le

/-- The Gram relations of a labelling of the type `triangle false`. -/
theorem insertionGeometry_of_singleInsertion {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (h : SingleInsertionLabelling v σ) : InsertionGeometry v σ := by
  obtain ⟨O, r, B, h₁, h₂, h₃, h₄⟩ := h
  have hb := relabel_balance v σ
  have hn (i : Face) : ‖steps v i‖ = faceArea v i := StrictTie.Outward.outward_norm v i
  have hG : 0 < ‖steps v (σ 0)‖ ^ 2 * ‖steps v (σ 1)‖ ^ 2 -
      ⟪steps v (σ 0), steps v (σ 1)⟫ ^ 2 := by
    rw [hn, hn]
    exact retainedMinor_pos hv σ
  have hZY : steps v (σ 0) + steps v (σ 1) - -steps v (σ 2) = -steps v (σ 3) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hb]
    abel
  obtain ⟨hj, α, β, hO⟩ := retained_inner_neg B hG
  have hr : rawMaximum v = r := triangle_rawMaximum hv σ B h₁ h₂
  have t₀ : ‖O‖ = r := by simpa using B.1 0
  have t₁ : ‖steps v (σ 0) - O‖ = r := by simpa using B.1 1
  have t₂ : ‖steps v (σ 0) + steps v (σ 1) - O‖ = r := by simpa using B.1 2
  rw [hZY] at h₂ h₃ h₄
  have hq : 0 < mergedInner v σ := by
    have hsq (i : Face) : ‖-steps v (σ i) - O‖ ^ 2 =
        ‖steps v (σ i)‖ ^ 2 + 2 * ⟪steps v (σ i), O⟫ + r ^ 2 := by
      rw [norm_sub_sq_real, norm_neg, inner_neg_left, t₀]
      ring
    have hz := norm_sub_sq_real (steps v (σ 0) + steps v (σ 1)) O
    have hZ : steps v (σ 0) + steps v (σ 1) = -(steps v (σ 2) + steps v (σ 3)) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← hb]
      abel
    rw [t₂, t₀, hZ, norm_neg, norm_add_sq_real, inner_neg_left, inner_add_left] at hz
    have hsum : ‖-steps v (σ 2) - O‖ ^ 2 + ‖-steps v (σ 3) - O‖ ^ 2 < r ^ 2 + r ^ 2 := by
      have p₂ := norm_nonneg (-steps v (σ 2) - O)
      have p₃ := norm_nonneg (-steps v (σ 3) - O)
      rcases h₃ with e | e
      · have hlt := lt_of_le_of_ne h₂ fun h => h₄ ⟨e, h⟩
        rw [e]
        nlinarith
      · have hlt := lt_of_le_of_ne h₁ fun h => h₄ ⟨h, e⟩
        rw [e]
        nlinarith
    rw [hsq, hsq] at hsum
    change 0 < ⟪steps v (σ 2), steps v (σ 3)⟫
    linarith
  rw [← hr] at t₀ t₁ t₂ h₃
  exact insertionGeometry_of_center hj hq hO t₀ t₁ t₂ h₃

end HearingTetrahedra.HeatPairs
