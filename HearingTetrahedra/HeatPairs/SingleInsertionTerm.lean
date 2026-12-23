import HearingTetrahedra.HeatPairs.NonzeroPair
import HearingTetrahedra.HeatPairs.SingleInsertionGram
import HearingTetrahedra.AreaNormals.CyclicCofactors

/-!
# The pole, residue, and growth of an insertion summand

For a labelling with the Gram facts of an insertion on the sphere, the angular constants satisfy
the centring conditions, and the growth rate, the squared pole, and the residue are rational in
the Gram entries: the residue is the product of the squared face areas up to a function of the
volume and the radius.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open TetraGram CumulativeOrders ContactTypes Matrix WithLp Real InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

/-- The dihedral angle in terms of the outward area vectors. -/
theorem dihedral_eq_steps (v : Face → Point) (i j : Face) :
    dihedral v i j = π - angle (steps v i) (steps v j) := by
  have hi : ⟪steps v i, steps v j⟫ = ⟪normal v i, normal v j⟫ / 4 :=
    StrictTie.Outward.outward_inner v i j
  have hn (i : Face) : ‖steps v i‖ = ‖normal v i‖ / 2 := StrictTie.Outward.outward_norm v i
  have h : ⟪steps v i, steps v j⟫ / (‖steps v i‖ * ‖steps v j‖) =
      ⟪normal v i, normal v j⟫ / (‖normal v i‖ * ‖normal v j‖) := by
    rw [hi, hn, hn, show ‖normal v i‖ / 2 * (‖normal v j‖ / 2) =
      ‖normal v i‖ * ‖normal v j‖ / 4 by ring, div_div_div_cancel_right₀ (by norm_num)]
  rw [dihedral, angle, angle, h]

/-- The cosine of a dihedral angle times the two areas. -/
theorem cos_dihedral_mul (v : Face → Point) (i j : Face) :
    cos (dihedral v i j) * (faceArea v i * faceArea v j) = -⟪steps v i, steps v j⟫ := by
  have hn (i : Face) : ‖steps v i‖ = faceArea v i := StrictTie.Outward.outward_norm v i
  rw [dihedral_eq_steps, cos_pi_sub, neg_mul, ← hn, ← hn, cos_angle_mul_norm_mul_norm]

/-- The squared sine of a dihedral angle times the two squared areas is the Gram minor. -/
theorem sin_dihedral_sq_mul (v : Face → Point) (i j : Face) :
    sin (dihedral v i j) ^ 2 * (faceArea v i ^ 2 * faceArea v j ^ 2) =
      faceArea v i ^ 2 * faceArea v j ^ 2 - ⟪steps v i, steps v j⟫ ^ 2 := by
  have h := cos_dihedral_mul v i j
  have hs := sin_sq_add_cos_sq (dihedral v i j)
  have hsq : cos (dihedral v i j) ^ 2 * (faceArea v i ^ 2 * faceArea v j ^ 2) =
      ⟪steps v i, steps v j⟫ ^ 2 := by
    rw [← neg_sq ⟪steps v i, steps v j⟫, ← h]
    ring
  linear_combination (faceArea v i ^ 2 * faceArea v j ^ 2) * hs - hsq

/-- A vector orthogonal to two vectors is parallel to their cross product. -/
theorem cross_parallel {c d e : Fin 3 → ℝ} (hc : c ⬝ᵥ e = 0) (hd : d ⬝ᵥ e = 0) :
    ((c ⨯₃ d) ⬝ᵥ (c ⨯₃ d)) • e = ((c ⨯₃ d) ⬝ᵥ e) • (c ⨯₃ d) := by
  have h : ((c ⨯₃ d) ⬝ᵥ (c ⨯₃ d)) • e - ((c ⨯₃ d) ⬝ᵥ e) • (c ⨯₃ d) =
      (c ⨯₃ d) ⨯₃ ((d ⬝ᵥ e) • c - (c ⬝ᵥ e) • d) := by
    funext i
    fin_cases i <;>
      simp [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_two] <;> ring
  rw [hc, hd, zero_smul, zero_smul, sub_zero, map_zero] at h
  exact sub_eq_zero.mp h

/-- The angle between two common edges, from the area vectors of the faces that meet there. -/
theorem edge_inner_sq {k l c d e f : Fin 3 → ℝ} (hc : c ⬝ᵥ e = 0) (hd : d ⬝ᵥ e = 0)
    (hk : k ⬝ᵥ f = 0) (hl : l ⬝ᵥ f = 0) {P G : ℝ} (hP : (c ⨯₃ d) ⬝ᵥ (c ⨯₃ d) = P)
    (hG : (k ⨯₃ l) ⬝ᵥ (k ⨯₃ l) = G) (hP0 : P ≠ 0) (hG0 : G ≠ 0) :
    P * G * (e ⬝ᵥ f) ^ 2 = (e ⬝ᵥ e) * (f ⬝ᵥ f) * ((c ⨯₃ d) ⬝ᵥ (k ⨯₃ l)) ^ 2 := by
  have h₁ := cross_parallel hc hd
  have h₂ := cross_parallel hk hl
  rw [hP] at h₁
  rw [hG] at h₂
  have e₁ := congrArg (fun x => x ⬝ᵥ e) h₁
  have e₂ := congrArg (fun x => x ⬝ᵥ f) h₂
  have e₃ := congrArg₂ (fun x y => x ⬝ᵥ y) h₁ h₂
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at e₁ e₂ e₃
  apply mul_left_cancel₀ (mul_ne_zero hP0 hG0)
  linear_combination (P * G * (e ⬝ᵥ f) +
      ((c ⨯₃ d) ⬝ᵥ e) * (((k ⨯₃ l) ⬝ᵥ f) * ((c ⨯₃ d) ⬝ᵥ (k ⨯₃ l)))) * e₃ -
    ((c ⨯₃ d) ⬝ᵥ (k ⨯₃ l)) ^ 2 * (((k ⨯₃ l) ⬝ᵥ f) ^ 2 * e₁ + P * (e ⬝ᵥ e) * e₂)

/-- The squared sine of the angle between the two opposite edges. -/
theorem sin_edge_angle_sq {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) :
    sin (angle (v (σ 0) - v (σ 1)) (v (σ 2) - v (σ 3))) ^ 2 *
      (mergedMinor v σ * retainedMinor v σ) = axisSq v σ * volumeMinor v := by
  let e : Point := v (σ 0) - v (σ 1)
  let f : Point := v (σ 2) - v (σ 3)
  have hdot (x y : Point) : ofLp x ⬝ᵥ ofLp y = ⟪x, y⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have horth (i a b : Face) (ha : i ≠ a) (hb : i ≠ b) :
      ofLp (steps v (σ i)) ⬝ᵥ ofLp (v (σ a) - v (σ b)) = 0 := by
    rw [hdot, steps_inner_sub, if_neg (σ.injective.ne ha), if_neg (σ.injective.ne hb)]
    ring
  have hn (i : Face) : ‖steps v i‖ = faceArea v i := StrictTie.Outward.outward_norm v i
  have hcross (i j : Face) : (ofLp (steps v (σ i)) ⨯₃ ofLp (steps v (σ j))) ⬝ᵥ
      (ofLp (steps v (σ i)) ⨯₃ ofLp (steps v (σ j))) =
        faceArea v (σ i) ^ 2 * faceArea v (σ j) ^ 2 - ⟪steps v (σ i), steps v (σ j)⟫ ^ 2 := by
    rw [AreaNormals.Cofactor.lagrange4, hdot, hdot, hdot, hdot, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hn, hn, real_inner_comm (steps v (σ i)) (steps v (σ j))]
    ring
  have hmix : ((ofLp (steps v (σ 2)) ⨯₃ ofLp (steps v (σ 3))) ⬝ᵥ
      (ofLp (steps v (σ 0)) ⨯₃ ofLp (steps v (σ 1)))) = mixedMinor v σ := by
    rw [AreaNormals.Cofactor.lagrange4, hdot, hdot, hdot, hdot, mixedMinor,
      real_inner_comm (steps v (σ 0)) (steps v (σ 2)),
      real_inner_comm (steps v (σ 1)) (steps v (σ 3)),
      real_inner_comm (steps v (σ 1)) (steps v (σ 2)),
      real_inner_comm (steps v (σ 0)) (steps v (σ 3))]
  have h := edge_inner_sq (horth 2 0 1 (by decide) (by decide)) (horth 3 0 1 (by decide) (by decide))
    (horth 0 2 3 (by decide) (by decide)) (horth 1 2 3 (by decide) (by decide))
    (hcross 2 3) (hcross 0 1) (mergedMinor_pos hv σ).ne' (retainedMinor_pos hv σ).ne'
  rw [hmix, hdot, hdot, hdot, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  change mergedMinor v σ * retainedMinor v σ * ⟪e, f⟫ ^ 2 =
    ‖e‖ ^ 2 * ‖f‖ ^ 2 * mixedMinor v σ ^ 2 at h
  have he : 0 < ‖e‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (hv.injective.ne (σ.injective.ne (by decide))))
  have hf : 0 < ‖f‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (hv.injective.ne (σ.injective.ne (by decide))))
  have hcos := cos_angle_mul_norm_mul_norm e f
  rw [← hcos] at h
  have hc : mergedMinor v σ * retainedMinor v σ * cos (angle e f) ^ 2 = mixedMinor v σ ^ 2 := by
    have hne : ‖e‖ ^ 2 * ‖f‖ ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    linear_combination h
  have hm := mixedMinor_sq v σ
  have hs := sin_sq_add_cos_sq (angle e f)
  change sin (angle e f) ^ 2 * _ = _
  linear_combination (mergedMinor v σ * retainedMinor v σ) * hs - hc - hm

/-- The common external constant `4πR/(3V)`. -/
def germScale (v : Face → Point) : ℝ := 4 * π * Rigidity.cumulativeRadius v / (3 * volume v)

/-- The cumulative radius of an insertion geometry is positive. -/
theorem InsertionGeometry.rawMaximum_pos {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (h : InsertionGeometry v σ) : 0 < rawMaximum v := by
  have hG := retainedMinor_pos hv σ
  have hz := axisSq_pos hv σ
  have ha := faceArea_pos v hv (σ 0)
  have hb := faceArea_pos v hv (σ 1)
  have hp : 0 < 4 * rawMaximum v ^ 2 * retainedMinor v σ := by
    rw [h.circumradius]
    positivity
  have hne : rawMaximum v ≠ 0 := by
    intro h0
    rw [h0] at hp
    simp at hp
  have h0 : 0 ≤ rawMaximum v := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < (certificate v 0).weight i := by
      by_contra! hn
      have hs := (certificate v 0).simplex.2
      have : ∑ i, (certificate v 0).weight i ≤ 0 := Finset.sum_nonpos fun i _ => hn i
      linarith
    have hr := (certificate v 0).touches i hi
    exact (hr ▸ norm_nonneg _ : 0 ≤ (certificate v 0).radius).trans (le_max_left _ _)
  exact lt_of_le_of_ne h0 hne.symm

/-- The normalized cumulative radius of an insertion geometry is positive. -/
theorem InsertionGeometry.radius_pos {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (h : InsertionGeometry v σ) : 0 < Rigidity.cumulativeRadius v := by
  have hr := h.rawMaximum_pos hv
  rw [← three_volume_mul_cumulativeRadius hv] at hr
  exact pos_of_mul_pos_right hr (mul_pos (by norm_num) (volume_pos v hv)).le

/-- The external constant is positive. -/
theorem InsertionGeometry.germScale_pos {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (h : InsertionGeometry v σ) : 0 < germScale v := by
  have h₁ := h.radius_pos hv
  have h₂ := volume_pos v hv
  unfold germScale
  positivity

/-- The rational values of an insertion summand. -/
structure InsertionValues (v : Face → Point) (weight : ℝ) (σ : Equiv.Perm Face) : Prop where
  /-- The summand satisfies the range and centring conditions. -/
  centered : (insertionTerm v weight σ).Centered
  /-- The offset is the ratio of the merged inner product to the root of its minor. -/
  offset_sq : (insertionTerm v weight σ).offset ^ 2 * mergedMinor v σ = mergedInner v σ ^ 2
  /-- The squared slope. -/
  slope_sq : (insertionTerm v weight σ).slope ^ 2 * (mergedMinor v σ * retainedMinor v σ) =
    4 * rawMaximum v ^ 2 * volumeMinor v
  /-- The growth rate. -/
  growth : (insertionTerm v weight σ).scale * (insertionTerm v weight σ).slope *
    retainedMinor v σ = weight * germScale v * (faceArea v (σ 0) ^ 2 * faceArea v (σ 1) ^ 2)
  /-- The squared position of the positive pole. -/
  pole_sq : (insertionTerm v weight σ).pole ^ 2 * (rawMaximum v ^ 2 * volumeMinor v) =
    mergedInner v σ ^ 2 * retainedMinor v σ
  /-- The residue is the product of the squared areas. -/
  residue : (insertionTerm v weight σ).residue * (4 * rawMaximum v ^ 2 * volumeMinor v) =
    weight * germScale v * faceAreaProduct v ^ 2

/-- The merged dihedral angle is obtuse. -/
theorem InsertionGeometry.dihedral_gt {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (h : InsertionGeometry v σ) : π / 2 < dihedral v (σ 2) (σ 3) := by
  have hθ := dihedral_mem_Ioo v hv (σ 2) (σ 3) (σ.injective.ne (by decide))
  have hc := cos_dihedral_mul v (σ 2) (σ 3)
  have hp := mul_pos (faceArea_pos v hv (σ 2)) (faceArea_pos v hv (σ 3))
  have hq : 0 < ⟪steps v (σ 2), steps v (σ 3)⟫ := h.merged_pos
  by_contra! hle
  have := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hθ.1, pi_pos]) hle
  nlinarith

/-- An insertion geometry gives all the rational values of its summand. -/
theorem InsertionGeometry.values {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (h : InsertionGeometry v σ) {weight : ℝ} (hw : 0 < weight) :
    InsertionValues v weight σ := by
  have hθ := dihedral_mem_Ioo v hv (σ 2) (σ 3) (σ.injective.ne (by decide))
  have hgt := h.dihedral_gt hv
  have hπ := pi_pos
  have hP := mergedMinor_pos hv σ
  have hG := retainedMinor_pos hv σ
  have hz := axisSq_pos hv σ
  have hD := volumeMinor_pos hv
  have hK := h.germScale_pos hv
  have hr := h.rawMaximum_pos hv
  have hq := h.merged_pos
  have hA := faceArea_pos v hv (σ 0)
  have hB := faceArea_pos v hv (σ 1)
  have hC := faceArea_pos v hv (σ 2)
  have hE := faceArea_pos v hv (σ 3)
  have hx := sin_edge_angle_sq hv σ
  have hx0 := sin_angle_nonneg (v (σ 0) - v (σ 1)) (v (σ 2) - v (σ 3))
  have hy := sin_dihedral_sq_mul v (σ 0) (σ 1)
  have hy0 := sin_dihedral_pos v hv (σ 0) (σ 1) (σ.injective.ne (by decide))
  have hs := sin_dihedral_sq_mul v (σ 2) (σ 3)
  have hs0 := sin_dihedral_pos v hv (σ 2) (σ 3) (σ.injective.ne (by decide))
  have hc := cos_dihedral_mul v (σ 2) (σ 3)
  have hcirc := h.circumradius
  have hprod : faceAreaProduct v ^ 2 = faceArea v (σ 0) ^ 2 * faceArea v (σ 1) ^ 2 *
      (mergedMinor v σ + mergedInner v σ ^ 2) := by
    rw [← relabelled_area_product v σ, mergedMinor]
    ring
  have ho : (insertionTerm v weight σ).offset = -cot (dihedral v (σ 2) (σ 3)) := rfl
  have hsl : (insertionTerm v weight σ).slope =
    sin (angle (v (σ 0) - v (σ 1)) (v (σ 2) - v (σ 3))) / sin (dihedral v (σ 0) (σ 1)) := rfl
  have hsc : (insertionTerm v weight σ).scale = weight * (4 * π * Rigidity.cumulativeRadius v /
    (3 * volume v * (sin (angle (v (σ 0) - v (σ 1)) (v (σ 2) - v (σ 3))) *
      sin (dihedral v (σ 0) (σ 1))))) := rfl
  have hop : (insertionTerm v weight σ).opening = π / dihedral v (σ 2) (σ 3) := rfl
  rw [← div_div, ← germScale] at hsc
  have hos : (insertionTerm v weight σ).offset =
      mergedInner v σ / (sin (dihedral v (σ 2) (σ 3)) *
        (faceArea v (σ 2) * faceArea v (σ 3))) := by
    rw [ho, cot_eq_cos_div_sin, mergedInner, ← neg_eq_iff_eq_neg.mpr hc]
    field_simp
  change sin (dihedral v (σ 2) (σ 3)) ^ 2 * _ = mergedMinor v σ at hs
  change sin (dihedral v (σ 0) (σ 1)) ^ 2 * _ = retainedMinor v σ at hy
  generalize sin (angle (v (σ 0) - v (σ 1)) (v (σ 2) - v (σ 3))) = x at *
  generalize sin (dihedral v (σ 0) (σ 1)) = y at *
  have hxp : 0 < x := by
    have hpos : 0 < x ^ 2 * (mergedMinor v σ * retainedMinor v σ) := by
      rw [hx]
      positivity
    have := pos_of_mul_pos_left hpos (mul_pos hP hG).le
    exact lt_of_le_of_ne hx0 fun h0 => by simp [← h0] at this
  have hosq : (insertionTerm v weight σ).offset ^ 2 * mergedMinor v σ = mergedInner v σ ^ 2 := by
    rw [hos, ← hs]
    field_simp
  have hcen : (insertionTerm v weight σ).Centered := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsc]
      positivity
    · rw [hsl]
      positivity
    · rw [hos]
      positivity
    · rw [hop, one_lt_div hθ.1]
      exact hθ.2
    · rw [hop, div_lt_iff₀ hθ.1]
      linarith
    · rw [ho, hop, div_div_cancel₀ hπ.ne']
  refine ⟨hcen, hosq, ?_, ?_, ?_, ?_⟩
  · rw [hsl, div_pow, div_mul_eq_mul_div, hx, div_eq_iff (by positivity)]
    have hne : faceArea v (σ 0) ^ 2 * faceArea v (σ 1) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    linear_combination -volumeMinor v * hcirc - 4 * rawMaximum v ^ 2 * volumeMinor v * hy
  · rw [hsc, hsl, ← hy]
    field_simp
  · rw [InsertionTerm.pole, hsl]
    generalize (insertionTerm v weight σ).offset = o at *
    have hkey : 4 * o ^ 2 * y ^ 2 * (rawMaximum v ^ 2 * volumeMinor v) =
        mergedInner v σ ^ 2 * retainedMinor v σ * x ^ 2 := by
      apply mul_left_cancel₀ (mul_pos hP hG).ne'
      linear_combination 4 * y ^ 2 * rawMaximum v ^ 2 * volumeMinor v * retainedMinor v σ * hosq +
        mergedInner v σ ^ 2 * y ^ 2 * volumeMinor v * hcirc +
        mergedInner v σ ^ 2 * axisSq v σ * volumeMinor v * hy -
        mergedInner v σ ^ 2 * retainedMinor v σ * hx
    rw [div_div_eq_mul_div, div_pow, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    linear_combination hkey
  · rw [InsertionTerm.residue, hsl, hsc, hprod]
    generalize (insertionTerm v weight σ).offset = o at *
    have hkey : (1 + o ^ 2) * (4 * rawMaximum v ^ 2 * volumeMinor v) =
        faceArea v (σ 0) ^ 2 * faceArea v (σ 1) ^ 2 *
          (mergedMinor v σ + mergedInner v σ ^ 2) * x ^ 2 := by
      apply mul_left_cancel₀ (mul_pos hP hG).ne'
      linear_combination 4 * rawMaximum v ^ 2 * volumeMinor v * retainedMinor v σ * hosq +
        (mergedMinor v σ + mergedInner v σ ^ 2) * volumeMinor v * hcirc -
        faceArea v (σ 0) ^ 2 * faceArea v (σ 1) ^ 2 *
          (mergedMinor v σ + mergedInner v σ ^ 2) * hx
    field_simp
    linear_combination hkey

end HearingTetrahedra.HeatPairs
