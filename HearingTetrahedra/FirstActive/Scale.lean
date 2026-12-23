import HearingTetrahedra.FirstActive.Relabel

/-!
# Homogeneous scaling and the first-active clock

Positive scaling transports barycentric coordinates, physical normals, active contacts, and
first active time.  Hence the least altitude can be normalized to one.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram CumulativeOrders
open InnerProductGeometry WithLp
open scoped RealInnerProductSpace BigOperators

/-- Positive scaling preserves affine independence. -/
theorem affineIndependent_smul (v : Face → Point) (hv : AffineIndependent ℝ v)
    {c : ℝ} (hc : 0 < c) : AffineIndependent ℝ (c • v) := by
  let F : Point →ₗ[ℝ] Point := c⁻¹ • LinearMap.id
  apply AffineIndependent.of_comp F.toAffineMap
  rw [show F.toAffineMap ∘ (c • v) = v from by
    funext i
    simp [F, smul_smul, hc.ne']]
  exact hv

/-- Barycentric coordinates scale covariantly with the vertices. -/
theorem bary_smul (v : Face → Point) (hv : AffineIndependent ℝ v)
    {c : ℝ} (hc : 0 < c) (i : Face) (x : Point) :
    bary (c • v) i x = bary v i (c⁻¹ • x) := by
  have hv' := affineIndependent_smul v hv hc
  let w : Face → ℝ := fun j => bary v j (c⁻¹ • x)
  have hsum : ∑ j, w j = 1 := bary_sum v (c⁻¹ • x)
  have hrec := bary_reconstruct hv (c⁻¹ • x)
  have hx : Finset.univ.affineCombination ℝ (c • v) w = x := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hrec
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
    calc
      ∑ i, w i • (c • v) i = c • ∑ i, w i • v i := by
        calc
          ∑ i, w i • (c • v) i = ∑ i, c • (w i • v i) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Pi.smul_apply]
            module
          _ = c • ∑ i, w i • v i := by rw [Finset.smul_sum]
      _ = c • (c⁻¹ • x) := by rw [hrec]
      _ = x := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have heval := bary_eval_combination (c • v) hv' i hsum
  rw [hx] at heval
  exact heval

/-- Barycentric gradients scale by the inverse factor. -/
theorem grad_smul (v : Face → Point) (hv : AffineIndependent ℝ v)
    {c : ℝ} (hc : 0 < c) (i : Face) : grad (c • v) i = c⁻¹ • grad v i := by
  apply ext_inner_right ℝ
  intro x
  have h := bary_sub (c • v) i x 0
  rw [bary_smul v hv hc, bary_smul v hv hc, smul_zero, bary_sub, sub_zero,
    real_inner_smul_right] at h
  simpa only [smul_zero, sub_zero, real_inner_smul_left, real_inner_smul_right] using h.symm

/-- Interior dihedral angles are invariant under positive scaling. -/
theorem dihedral_smul (v : Face → Point) (hv : AffineIndependent ℝ v)
    {c : ℝ} (hc : 0 < c) (i j : Face) :
    dihedral (c • v) i j = dihedral v i j := by
  have hv' := affineIndependent_smul v hv hc
  rw [dihedral_eq_pi_sub_angle_grad hv', dihedral_eq_pi_sub_angle_grad hv,
    grad_smul v hv hc, grad_smul v hv hc,
    angle_smul_smul (inv_ne_zero hc.ne')]

/-- Altitudes scale by the same positive factor. -/
theorem altitude_smul (v : Face → Point) (hv : AffineIndependent ℝ v)
    {c : ℝ} (hc : 0 < c) (i : Face) : altitude (c • v) i = c * altitude v i := by
  rw [altitude, altitude, grad_smul v hv hc, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hc), mul_inv, inv_inv]

/-- Opposite-edge widths scale by the same positive factor. -/
theorem pairWidth_smul (v : Face → Point) (hv : AffineIndependent ℝ v)
    {c : ℝ} (hc : 0 < c) (i j : Face) :
    pairWidth (c • v) i j = c * pairWidth v i j := by
  rw [pairWidth, pairWidth, grad_smul v hv hc, grad_smul v hv hc, ← smul_add,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), mul_inv, inv_inv]

/-- The least opposite-edge width scales by the same positive factor. -/
theorem width_smul (v : Face → Point) (hv : AffineIndependent ℝ v)
    {c : ℝ} (hc : 0 < c) : width (c • v) = c * width v := by
  apply le_antisymm
  · obtain ⟨a, b, hab, hmin⟩ := exists_pair_eq_width v
    rw [hmin]
    exact (width_le_pair (c • v) a b hab).trans_eq (pairWidth_smul v hv hc a b)
  · obtain ⟨a, b, hab, hmin⟩ := exists_pair_eq_width (c • v)
    rw [hmin, pairWidth_smul v hv hc]
    exact mul_le_mul_of_nonneg_left (width_le_pair v a b hab) hc.le

/-- Closed-face membership is invariant under simultaneous scaling. -/
theorem faces_smul (v : Face → Point) (hv : AffineIndependent ℝ v)
    {c : ℝ} (hc : 0 < c) (i : Face) (x : Point) :
    i ∈ faces (c • v) (c • x) ↔ i ∈ faces v x := by
  rw [mem_faces, mem_faces, bary_smul v hv hc, smul_smul,
    inv_mul_cancel₀ hc.ne', one_smul]

/-- The closed solid is invariant under simultaneous scaling. -/
theorem inside_smul (v : Face → Point) (hv : AffineIndependent ℝ v)
    {c : ℝ} (hc : 0 < c) (x : Point) : Inside (c • v) (c • x) ↔ Inside v x := by
  constructor
  · intro h i
    have hi := h i
    rw [bary_smul v hv hc, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hi
    exact hi
  · intro h i
    rw [bary_smul v hv hc, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    exact h i

/-- Active contacts are invariant under simultaneous scaling. -/
theorem activeContact_smul (v : Face → Point) (hv : AffineIndependent ℝ v)
    {c : ℝ} (hc : 0 < c) (x : Point) :
    ActiveContact (c • v) (c • x) ↔ ActiveContact v x := by
  constructor
  · rintro ⟨i, j, hact, hi, hj⟩
    refine ⟨i, j, ?_, (faces_smul v hv hc i x).mp hi, (faces_smul v hv hc j x).mp hj⟩
    simpa only [ActiveEdge, dihedral_smul v hv hc] using hact
  · rintro ⟨i, j, hact, hi, hj⟩
    refine ⟨i, j, ?_, (faces_smul v hv hc i x).mpr hi, (faces_smul v hv hc j x).mpr hj⟩
    simpa only [ActiveEdge, dihedral_smul v hv hc] using hact

/-- Simultaneous scaling preserves admissible active triangles. -/
theorem feasibleTriangle_smul (v : Face → Point) (hv : AffineIndependent ℝ v)
    {c : ℝ} (hc : 0 < c) (t : Triple) :
    FeasibleTriangle (c • v) (c • t) ↔ FeasibleTriangle v t := by
  rcases t with ⟨X, Y, Z⟩
  constructor
  · rintro ⟨hx, hy, hz, hact, hall⟩
    refine ⟨(inside_smul v hv hc X).mp hx, (inside_smul v hv hc Y).mp hy,
      (inside_smul v hv hc Z).mp hz, (activeContact_smul v hv hc X).mp hact, ?_⟩
    intro i
    rcases hall i with hi | hi | hi
    · exact Or.inl ((faces_smul v hv hc i X).mp hi)
    · exact Or.inr (Or.inl ((faces_smul v hv hc i Y).mp hi))
    · exact Or.inr (Or.inr ((faces_smul v hv hc i Z).mp hi))
  · rintro ⟨hx, hy, hz, hact, hall⟩
    refine ⟨(inside_smul v hv hc X).mpr hx, (inside_smul v hv hc Y).mpr hy,
      (inside_smul v hv hc Z).mpr hz, (activeContact_smul v hv hc X).mpr hact, ?_⟩
    intro i
    rcases hall i with hi | hi | hi
    · exact Or.inl ((faces_smul v hv hc i X).mpr hi)
    · exact Or.inr (Or.inl ((faces_smul v hv hc i Y).mpr hi))
    · exact Or.inr (Or.inr ((faces_smul v hv hc i Z).mpr hi))

/-- Triangle perimeter is homogeneous under simultaneous scaling. -/
theorem trianglePerimeter_smul (t : Triple) {c : ℝ} (hc : 0 < c) :
    trianglePerimeter (c • t) = c * trianglePerimeter t := by
  rcases t with ⟨X, Y, Z⟩
  simp only [trianglePerimeter, Prod.smul_fst, Prod.smul_snd, dist_smul₀,
    Real.norm_eq_abs, abs_of_pos hc, mul_add]

/-- Positive scaling multiplies the first active minimum by the same factor. -/
theorem firstActive_smul (v : Face → Point) (hv : AffineIndependent ℝ v)
    {c : ℝ} (hc : 0 < c) (hne : {t | FeasibleTriangle v t}.Nonempty) :
    firstActive (c • v) = (c : WithTop ℝ) * firstActive v := by
  have hv' := affineIndependent_smul v hv hc
  have hne' : {t | FeasibleTriangle (c • v) t}.Nonempty := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨c • t, (feasibleTriangle_smul v hv hc t).mpr ht⟩
  obtain ⟨m, hm, he, hmin⟩ := exists_firstActive_minimizer hv hne
  obtain ⟨m', hm', he', hmin'⟩ := exists_firstActive_minimizer hv' hne'
  apply le_antisymm
  · rw [he]
    apply firstActive_le_of_feasibleTriangle hv'
      ((feasibleTriangle_smul v hv hc m).mpr hm) (c * trianglePerimeter m)
    rw [trianglePerimeter_smul m hc]
  · rw [he, he']
    have hmu : FeasibleTriangle v (c⁻¹ • m') := by
      have hscaled : FeasibleTriangle (c • v) (c • (c⁻¹ • m')) := by
        simpa only [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] using hm'
      exact (feasibleTriangle_smul v hv hc (c⁻¹ • m')).mp hscaled
    have hle := hmin (c⁻¹ • m') hmu
    rw [trianglePerimeter_smul m' (inv_pos.mpr hc)] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hc.le
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
    exact WithTop.coe_le_coe.mpr hmul

/-- Nondiametral shape data is invariant under positive scaling. -/
theorem nonDiametral_smul (v : Face → Point) (hv : AffineIndependent ℝ v)
    {c : ℝ} (hc : 0 < c) : NonDiametral (c • v) ↔ NonDiametral v := by
  constructor
  · intro h σ
    have hs := (h σ).smul_pos hc
    let A : Face → Point := fun i => toLp 2 (outwardGradient v (σ i))
    have he : (fun k j => c • cumulativeOrdersOfSteps
        (fun i => c⁻¹ • A i) k j) = cumulativeOrdersOfSteps A := by
      funext k j
      fin_cases k <;> fin_cases j <;>
        simp [cumulativeOrdersOfSteps, cumulativeOrders, A, smul_add, smul_neg,
          smul_smul, mul_inv_cancel₀ hc.ne']
    change RadiusStrict (cumulativeOrdersOfSteps A)
    rw [← he]
    simpa only [A, outwardGradient, grad_smul v hv hc, ← smul_neg, ofLp_neg,
      ofLp_smul, toLp_smul] using hs
  · intro h σ
    have hs := (h σ).smul_pos (inv_pos.mpr hc)
    let A : Face → Point := fun i => toLp 2 (outwardGradient v (σ i))
    have he : (fun k j => c⁻¹ • cumulativeOrdersOfSteps A k j) =
        cumulativeOrdersOfSteps (fun i => c⁻¹ • A i) := by
      funext k j
      fin_cases k <;> fin_cases j <;>
        simp [cumulativeOrdersOfSteps, cumulativeOrders, smul_add, smul_neg]
    rw [he] at hs
    simpa only [A, outwardGradient, grad_smul v hv hc, ← smul_neg, ofLp_neg,
      ofLp_smul, toLp_smul] using hs

end HearingTetrahedra.FirstActive
