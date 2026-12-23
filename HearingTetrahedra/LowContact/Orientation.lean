import HearingTetrahedra.PairedAreas.PairedGram
import HearingTetrahedra.AreaNormals.PairedGram
import HearingTetrahedra.StrictTie.OutwardGram
import HearingTetrahedra.ContactTypes.FaceDiameters
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Two face pairs, their bisectors, and the last transverse sign

The common resultant, the opening, and the bisector constant of a pair of area vectors determine
the two lengths up to exchange.  Once the two pairs have the same lengths and the same dot
product inside the pairs, the volume fixes the magnitude of the remaining transverse cosine and
the edge heat coefficient fixes its sign.  The sign comparison holds for all axial projections,
so it covers both the positive and the signed case.
-/

noncomputable section

namespace HearingTetrahedra.LowContact

open TetraGram CumulativeOrders ContactTypes WithLp InnerProductGeometry
open scoped RealInnerProductSpace

/-- Two ordered pairs of reals agree up to exchange. -/
def SamePair (a b c d : ℝ) : Prop := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Matched lengths inside two complementary face pairs, a matched dot product
inside one pair, and the common volume and edge heat coefficient give an
ambient isometry.  No sign condition on the axial projections is needed. -/
theorem congruent_of_pairs {v w : Face → Point}
    (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (hV : volume v = volume w) (hE : heatEdge v = heatEdge w) (σ τ : Equiv.Perm Face)
    (h₁ : SamePair ‖steps v (σ 0)‖ ‖steps v (σ 1)‖ ‖steps w (τ 0)‖ ‖steps w (τ 1)‖)
    (h₂ : SamePair ‖steps v (σ 2)‖ ‖steps v (σ 3)‖ ‖steps w (τ 2)‖ ‖steps w (τ 3)‖)
    (hg : ⟪steps v (σ 0), steps v (σ 1)⟫ = ⟪steps w (τ 0), steps w (τ 1)⟫) :
    ∃ e : Point ≃ᵢ Point, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w) := by
  have harea (z : Face → Point) (i : Face) : ‖steps z i‖ = faceArea z i :=
    StrictTie.Outward.outward_norm z i
  have hentry {z : Face → Point} (hz : AffineIndependent ℝ z) (i j : Face) :
      (areaGram z hz).gram i j = ⟪steps z i, steps z j⟫ :=
    (StrictTie.Outward.outward_inner z i j).symm
  simp only [SamePair, harea] at h₁ h₂
  obtain ⟨κ, hκ, hd⟩ : ∃ κ : Equiv.Perm Face,
      (∀ i, faceArea v (σ i) = faceArea w (τ (κ i))) ∧
        ⟪steps w (τ (κ 0)), steps w (τ (κ 1))⟫ = ⟪steps w (τ 0), steps w (τ 1)⟫ := by
    rcases h₁ with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rcases h₂ with ⟨e2, e3⟩ | ⟨e2, e3⟩
    · refine ⟨Equiv.refl _, fun i => ?_, rfl⟩
      fin_cases i <;> simp [e0, e1, e2, e3]
    · refine ⟨Equiv.swap 2 3, fun i => ?_, by simp [Equiv.swap_apply_def]⟩
      fin_cases i <;> simp [Equiv.swap_apply_def, e0, e1, e2, e3]
    · refine ⟨Equiv.swap 0 1, fun i => ?_, by simp [real_inner_comm]⟩
      fin_cases i <;> simp [Equiv.swap_apply_def, e0, e1, e2, e3]
    · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3), fun i => ?_,
        by simp [Equiv.swap_apply_def, real_inner_comm]⟩
      fin_cases i <;> simp [Equiv.swap_apply_def, e0, e1, e2, e3]
  apply PairedAreas.congruent_of_paired_areas hv hw hV hE σ (κ.trans τ) hκ
  rw [hentry, hentry, hg]
  exact hd.symm

/-- The sum of the lengths of two vectors, their angle cosine, and the length
of their resultant determine the two lengths up to exchange. -/
theorem samePair_of_sum {x y x' y' c : ℝ} (hc : c < 1) (hs : x + y = x' + y')
    (hr : x ^ 2 + y ^ 2 + 2 * (x * y * c) = x' ^ 2 + y' ^ 2 + 2 * (x' * y' * c)) :
    SamePair x y x' y' := by
  apply AreaNormals.PairedGram.same_sum_product _ _ _ _ hs
  have h : (1 - c) * (x * y - x' * y') = 0 := by
    linear_combination (x + y + x' + y') / 2 * hs - hr / 2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_pos.mpr hc).ne')

section Bisector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reciprocal opening `π/θ` of the wedge with outward area vectors `a, b`. -/
def reciprocalOpening (a b : E) : ℝ := Real.pi / (Real.pi - angle a b)

/-- The value `H(π + 2φ₀)` of the two-face kernel at the bisector.  The azimuth
`φ₀` of the resultant from the first wall is `π/2 - ∠(a, a + b)`. -/
def bisectorConstant (a b : E) : ℝ :=
  reciprocalOpening a b * Real.sin (Real.pi * reciprocalOpening a b) /
    (Real.cos (reciprocalOpening a b * (Real.pi - 2 * angle a (a + b))) -
      Real.cos (Real.pi * reciprocalOpening a b))

/-- Equal reciprocal openings give equal angles below `π`. -/
theorem angle_eq_of_reciprocalOpening {a b c d : E} (h₁ : angle a b < Real.pi)
    (h₂ : angle c d < Real.pi) (h : reciprocalOpening a b = reciprocalOpening c d) :
    angle a b = angle c d := by
  unfold reciprocalOpening at h
  have h₁' := sub_pos.mpr h₁
  have h₂' := sub_pos.mpr h₂
  rw [div_eq_div_iff h₁'.ne' h₂'.ne'] at h
  have := mul_left_cancel₀ Real.pi_pos.ne' h
  linarith

/-- The two projections onto the resultant: the sine law in a pair. -/
theorem sine_law {a b : E} (hb : b ≠ 0) :
    ‖a + b‖ * Real.sin (angle b (a + b)) = ‖a‖ * Real.sin (angle a b) := by
  have h1 := sin_angle_mul_norm_mul_norm b (a + b)
  have h2 := sin_angle_mul_norm_mul_norm a b
  have he : ⟪b, b⟫ * ⟪a + b, a + b⟫ - ⟪b, a + b⟫ * ⟪b, a + b⟫ =
      ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ * ⟪a, b⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_comm a b]
    ring
  rw [he, ← h2] at h1
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hb)
  linarith

/-- A positive dot product gives an acute angle. -/
theorem angle_lt_of_inner_pos {a b : E} (hab : 0 < ⟪a, b⟫) : angle a b < Real.pi / 2 := by
  have ha : a ≠ 0 := fun h => by simp [h] at hab
  have hb : b ≠ 0 := fun h => by simp [h] at hab
  exact Real.arccos_lt_pi_div_two.mpr
    (div_pos hab (mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)))

/-- The angle to the resultant is acute when the pair has a positive dot. -/
theorem angle_resultant_lt {a b : E} (hab : 0 < ⟪a, b⟫) : angle a (a + b) < Real.pi / 2 := by
  apply angle_lt_of_inner_pos
  rw [inner_add_right]
  exact add_pos_of_nonneg_of_pos real_inner_self_nonneg hab

/-- The resultant, the reciprocal opening, and the bisector constant determine
the two lengths of a nonparallel pair with positive dot, up to exchange. -/
theorem samePair_of_bisector {a b a' b' : E}
    (hab : 0 < ⟪a, b⟫) (hab' : 0 < ⟪a', b'⟫) (hpos : 0 < angle a b)
    (hA : ‖a + b‖ = ‖a' + b'‖) (hν : reciprocalOpening a b = reciprocalOpening a' b')
    (hC : bisectorConstant a b = bisectorConstant a' b') :
    SamePair ‖a‖ ‖b‖ ‖a'‖ ‖b'‖ := by
  have hb : b ≠ 0 := fun h => by simp [h] at hab
  have ha : a ≠ 0 := fun h => by simp [h] at hab
  have hb' : b' ≠ 0 := fun h => by simp [h] at hab'
  have ha' : a' ≠ 0 := fun h => by simp [h] at hab'
  have hlt : angle a b < Real.pi / 2 := angle_lt_of_inner_pos hab
  have hlt' : angle a' b' < Real.pi / 2 := angle_lt_of_inner_pos hab'
  have hπ := Real.pi_pos
  have hθ : angle a b = angle a' b' :=
    angle_eq_of_reciprocalOpening (by linarith) (by linarith) hν
  have hs : angle a b = angle a (a + b) + angle b (a + b) := angle_eq_angle_add_add_angle_add a hb
  have hs' : angle a' b' = angle a' (a' + b') + angle b' (a' + b') :=
    angle_eq_angle_add_add_angle_add a' hb'
  have hα := angle_resultant_lt hab
  have hα' := angle_resultant_lt hab'
  have hα0 := angle_nonneg a (a + b)
  have hα0' := angle_nonneg a' (a' + b')
  have hsin : 0 < Real.sin (angle a b) := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith)
  -- The lengths follow from the two sine laws.
  have la := sine_law (a := a) hb
  have la' := sine_law (a := a') hb'
  have lb := sine_law (a := b) ha
  have lb' := sine_law (a := b') ha'
  rw [add_comm b a, angle_comm b a] at lb
  rw [add_comm b' a', angle_comm b' a'] at lb'
  rw [← hA, ← hθ] at la' lb'
  set ν := reciprocalOpening a b with hνdef
  have hθ0 : 0 < Real.pi - angle a b := by linarith
  have hνθ : ν * (Real.pi - angle a b) = Real.pi := div_mul_cancel₀ _ hθ0.ne'
  have hν1 : 1 < ν := (one_lt_div hθ0).mpr (by linarith)
  have hν2 : ν < 2 := (div_lt_iff₀ hθ0).mpr (by linarith)
  have hsν : Real.sin (Real.pi * ν) ≠ 0 := by
    have h : Real.sin (Real.pi * ν) = -Real.sin (Real.pi * ν - Real.pi) := by
      rw [Real.sin_sub_pi, neg_neg]
    rw [h]
    exact (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith))).ne
  have hcos : Real.cos (ν * (Real.pi - 2 * angle a (a + b))) =
      Real.cos (ν * (Real.pi - 2 * angle a' (a' + b'))) := by
    unfold bisectorConstant at hC
    rw [← hν, ← hνdef] at hC
    rw [div_eq_mul_inv, div_eq_mul_inv] at hC
    exact sub_left_inj.mp
      (inv_inj.mp (mul_left_cancel₀ (mul_ne_zero (by linarith : ν ≠ 0) hsν) hC))
  -- Both arguments lie in `(0, 2π)`, symmetric about `π`.
  have hrange : ∀ x : ℝ, 0 ≤ x → x < Real.pi / 2 →
      |ν * (Real.pi - 2 * x) - Real.pi| ∈ Set.Icc 0 Real.pi := by
    intro x hx0 hx
    refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩
    · nlinarith [mul_pos (by linarith : (0 : ℝ) < ν) (by linarith : 0 < Real.pi - 2 * x)]
    · nlinarith [mul_le_mul_of_nonneg_left (by linarith : Real.pi - 2 * x ≤ Real.pi)
        (by linarith : (0 : ℝ) ≤ ν)]
  have habs : |ν * (Real.pi - 2 * angle a (a + b)) - Real.pi| =
      |ν * (Real.pi - 2 * angle a' (a' + b')) - Real.pi| := by
    apply Real.injOn_cos (hrange _ hα0 hα) (hrange _ hα0' hα')
    rw [Real.cos_abs, Real.cos_abs, Real.cos_sub_pi, Real.cos_sub_pi, hcos]
  have hν0 : ν ≠ 0 := by linarith
  rcases abs_eq_abs.mp habs with h | h
  · have he : angle a (a + b) = angle a' (a' + b') := by
      have := mul_left_cancel₀ hν0 (sub_left_inj.mp h)
      linarith
    have hf : angle b (a + b) = angle b' (a' + b') := by linarith
    left
    constructor
    · exact mul_right_cancel₀ hsin.ne' (by rw [← la, ← la', hf])
    · exact mul_right_cancel₀ hsin.ne' (by rw [← lb, ← lb', he])
  · have he : angle a (a + b) + angle a' (a' + b') = angle a b := by
      have h' : ν * (angle a (a + b) + angle a' (a' + b')) = ν * angle a b := by
        linarith
      exact mul_left_cancel₀ hν0 h'
    have h1 : angle b (a + b) = angle a' (a' + b') := by linarith
    have h2 : angle b' (a' + b') = angle a (a + b) := by linarith
    right
    constructor
    · exact mul_right_cancel₀ hsin.ne' (by rw [← la, ← lb', h1])
    · exact mul_right_cancel₀ hsin.ne' (by rw [← lb, ← la', h2])

end Bisector

/-- Two distinct outward area vectors make an angle strictly between `0` and `π`. -/
theorem steps_angle_mem {v : Face → Point} (hv : AffineIndependent ℝ v) {i j : Face}
    (hij : i ≠ j) : angle (steps v i) (steps v j) ∈ Set.Ioo 0 Real.pi := by
  have hd := dihedral_mem_Ioo v hv i j hij
  have harea (i : Face) : ‖steps v i‖ = faceArea v i := StrictTie.Outward.outward_norm v i
  have hin : ⟪steps v i, steps v j⟫ = (areaGram v hv).gram i j := StrictTie.Outward.outward_inner v i j
  have hp := (mul_pos (faceArea_pos v hv i) (faceArea_pos v hv j)).ne'
  have he : angle (steps v i) (steps v j) = Real.pi - dihedral v i j := by
    unfold InnerProductGeometry.angle
    rw [harea, harea, hin, areaGram_entry v hv, normalGram_eq_neg_cos v hv,
      mul_div_cancel_left₀ _ hp, Real.arccos_neg, Real.arccos_cos hd.1.le hd.2.le]
  rw [he]
  exact ⟨by linarith [hd.2], by linarith [hd.1]⟩

/-- The sum of the lengths of the area vectors in any labelling is the surface area. -/
theorem steps_norm_sum (v : Face → Point) (σ : Equiv.Perm Face) :
    ‖steps v (σ 0)‖ + ‖steps v (σ 1)‖ + ‖steps v (σ 2)‖ + ‖steps v (σ 3)‖ = surfaceArea v := by
  have harea (i : Face) : ‖steps v i‖ = faceArea v i := StrictTie.Outward.outward_norm v i
  rw [harea, harea, harea, harea]
  simpa only [surfaceArea, Fin.sum_univ_four] using Equiv.sum_comp σ (faceArea v)

/-- The two complementary pairs have opposite resultants. -/
theorem resultant_eq_neg (v : Face → Point) (σ : Equiv.Perm Face) :
    steps v (σ 2) + steps v (σ 3) = -(steps v (σ 0) + steps v (σ 1)) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← relabel_balance v σ]
  abel

/-- The two complementary pairs have resultants of the same length. -/
theorem resultant_norm (v : Face → Point) (σ : Equiv.Perm Face) :
    ‖steps v (σ 2) + steps v (σ 3)‖ = ‖steps v (σ 0) + steps v (σ 1)‖ := by
  rw [resultant_eq_neg, norm_neg]

/-- A pair of area vectors with a common resultant length, length sum, and
angle has the same two lengths up to exchange. -/
theorem samePair_of_sum_angle {v w : Face → Point} (hv : AffineIndependent ℝ v)
    {i j k l : Face} (hij : i ≠ j)
    (hθ : angle (steps v i) (steps v j) = angle (steps w k) (steps w l))
    (hs : ‖steps v i‖ + ‖steps v j‖ = ‖steps w k‖ + ‖steps w l‖)
    (hA : ‖steps v i + steps v j‖ = ‖steps w k + steps w l‖) :
    SamePair ‖steps v i‖ ‖steps v j‖ ‖steps w k‖ ‖steps w l‖ := by
  have hm := steps_angle_mem hv hij
  have hc : Real.cos (angle (steps v i) (steps v j)) < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hm.1.le, hm.2.le⟩ hm.1
    rwa [Real.cos_zero] at h
  apply samePair_of_sum hc hs
  have h := congrArg (fun x : ℝ => x ^ 2) hA
  simp only [norm_add_sq_real] at h
  have h1 := cos_angle_mul_norm_mul_norm (steps v i) (steps v j)
  have h2 := cos_angle_mul_norm_mul_norm (steps w k) (steps w l)
  rw [← hθ] at h2
  linarith

end HearingTetrahedra.LowContact
