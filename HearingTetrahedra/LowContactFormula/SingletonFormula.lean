import HearingTetrahedra.LowContactFormula.SingletonAssembly

/-!
# The coefficient formula for a singleton diameter

The even coefficients of the bridge moments of a tetrahedron whose largest cumulative ball has one
step as diameter are the Gaussian moments of the circle mean of the symmetric density of the other
three steps.  The density is analytic between the walls and has the explicit simple pole at every
nearest wall.
-/

noncomputable section

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

open TetraGram CumulativeOrders ContactTypes LowContact LowContactGerm BridgeLaw BridgeGerm
  GermFormula.BlockAmplitude InsertionGerm HeatPairs

/-! ### Common dilations -/

section Scale

variable {s : ℝ} (A B C D : Point)

/-- The square root of a fourth power times a number. -/
private theorem sqrt_scale (hs : 0 < s) (m : ℝ) : √(s ^ 4 * m) = s ^ 2 * √m := by
  rw [Real.sqrt_mul (by positivity), show s ^ 4 = (s ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- The excess is homogeneous of degree two. -/
theorem excess_smul : excess (s • A) (s • B) = s ^ 2 * excess A B := by
  simp only [excess, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- The wall distance is invariant under scaling. -/
theorem singletonWall_smul (hs : 0 < s) : singletonWall (s • A) (s • B) = singletonWall A B := by
  have h : minor (s • A) (s • B) = s ^ 4 * minor A B := gramMinor_smul s A B
  rw [singletonWall, singletonWall, excess_smul, h, sqrt_scale hs, ← mul_neg,
    mul_div_mul_left _ _ (by positivity)]

/-- The axial slope is invariant under scaling. -/
theorem axialSlope_smul (hs : 0 < s) : axialSlope (s • A) (s • B) = axialSlope A B := by
  have h : minor (s • A) (s • B) = s ^ 4 * minor A B := gramMinor_smul s A B
  rw [axialSlope, axialSlope, h, sqrt_scale hs, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← pow_two, ← mul_neg, mul_div_mul_left _ _ (by positivity)]

/-- The square of the cosine of the skew angle is invariant under scaling. -/
theorem skewCosSq_smul (hs : 0 < s) :
    skewCosSq (s • A) (s • B) (s • C) (s • D) = skewCosSq A B C D := by
  have h (A B C D : Point) : skewCosSq A B C D =
    crossMinor A B C D ^ 2 / (gramMinor A B * gramMinor C D) := rfl
  rw [h, h, crossMinor_smul, gramMinor_smul, gramMinor_smul,
    show (s ^ 4 * crossMinor A B C D) ^ 2 = s ^ 8 * crossMinor A B C D ^ 2 by ring,
    show s ^ 4 * gramMinor A B * (s ^ 4 * gramMinor C D) =
      s ^ 8 * (gramMinor A B * gramMinor C D) by ring, mul_div_mul_left _ _ (by positivity)]

end Scale

variable {v : Face → Point} {σ : Equiv.Perm Face}

/-- For the steps of a tetrahedron, the wall distances of the three labels are the wall distances of
the charts. -/
theorem tripleWall_labelledStep (hv : AffineIndependent ℝ v) (σ : Equiv.Perm Face) (i : Fin 3) :
    tripleWall (labelledStep v σ) i = wallDistance v σ i := by
  have hV := volume_pos v hv
  have h : tripleWall (labelledStep v σ) i =
    singletonWall (labelledStep v σ 0) (labelledStep v σ i.succ) := rfl
  rw [h, labelledStep_eq, labelledStep_eq, singletonWall_smul _ _ (by positivity)]
  rfl

/-- A change of the active label of the steps is a change of the chart. -/
theorem activated_labelledStep (v : Face → Point) (σ : Equiv.Perm Face) (i : Fin 3) (l : Fin 4) :
    activated (labelledStep v σ) i l = labelledStep v (wallChart σ i) l := rfl

/-- **The numerator in terms of the steps.** -/
theorem numerator_eq (hv : AffineIndependent ℝ v) (τ : Equiv.Perm Face) (ε t : ℝ) :
    ‖labelledStep v τ 1‖ ^ 2 * √(gramMinor (labelledStep v τ 2) (labelledStep v τ 3)) /
        √(gramMinor (labelledStep v τ 0) (labelledStep v τ 1)) *
      pairDensity (labelledStep v τ 2) (labelledStep v τ 3)
        (√(keyOffset (labelledStep v τ 0) (labelledStep v τ 1) (labelledStep v τ 2)
          (labelledStep v τ 3)) + ε * √(keySlope (labelledStep v τ 0) (labelledStep v τ 1)
            (labelledStep v τ 2) (labelledStep v τ 3)) * t) =
      ((3 * TetraGram.volume v)⁻¹) ^ 2 * wallNumerator v τ ε t := by
  have hV := volume_pos v hv
  have hs : 0 < (3 * TetraGram.volume v)⁻¹ := by positivity
  simp only [labelledStep_eq, keyOffset, keySlope]
  generalize (3 * TetraGram.volume v)⁻¹ = s at hs ⊢
  rw [axialSlope_smul _ _ hs, singletonWall_smul _ _ hs, skewCosSq_smul _ _ _ _ hs,
    pairDensity_smul _ _ hs, gramMinor_smul, gramMinor_smul, sqrt_scale hs, sqrt_scale hs,
    norm_smul, Real.norm_of_nonneg hs.le]
  have h1 : wallNumerator v τ ε t = ‖steps v (τ 1)‖ ^ 2 *
      √(gramMinor (steps v (τ 2)) (steps v (τ 3))) /
        √(gramMinor (steps v (τ 0)) (steps v (τ 1))) *
      pairDensity (steps v (τ 2)) (steps v (τ 3))
        (√(axialSlope (steps v (τ 0)) (steps v (τ 1)) ^ 2 *
          skewCosSq (steps v (τ 0)) (steps v (τ 1)) (steps v (τ 2)) (steps v (τ 3))) +
          ε * √((1 - skewCosSq (steps v (τ 0)) (steps v (τ 1)) (steps v (τ 2)) (steps v (τ 3))) *
            (1 + axialSlope (steps v (τ 0)) (steps v (τ 1)) ^ 2) /
              (1 + singletonWall (steps v (τ 0)) (steps v (τ 1)) ^ 2)) * t) := rfl
  rw [h1]
  have h2 : (s * ‖steps v (τ 1)‖) ^ 2 *
      (s ^ 2 * √(gramMinor (steps v (τ 2)) (steps v (τ 3)))) /
        (s ^ 2 * √(gramMinor (steps v (τ 0)) (steps v (τ 1)))) =
      s ^ 2 * (‖steps v (τ 1)‖ ^ 2 * √(gramMinor (steps v (τ 2)) (steps v (τ 3))) /
        √(gramMinor (steps v (τ 0)) (steps v (τ 1)))) := by
    rw [show (s * ‖steps v (τ 1)‖) ^ 2 *
      (s ^ 2 * √(gramMinor (steps v (τ 2)) (steps v (τ 3)))) = s ^ 2 *
        (s ^ 2 * (‖steps v (τ 1)‖ ^ 2 * √(gramMinor (steps v (τ 2)) (steps v (τ 3))))) by ring,
      mul_div_mul_left _ _ (by positivity), mul_div_assoc]
  rw [h2, mul_assoc]

/-- **Coefficient formula for a singleton diameter**, from the two limits of the planar
crossing. -/
theorem singletonPoleFormula_of_limits (hr : PlanarRecordLimit) (hk : PlanarKernelLimit) :
    SingletonPoleFormula := by
  intro v c σ hv _ hc P
  have hV := volume_pos v hv
  set s := (3 * TetraGram.volume v)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  set a := labelledStep v σ with ha'
  have hstep (i : Fin 4) : a i = s • steps v (σ i) := labelledStep_eq v σ i
  have ha : ∑ i, a i = 0 := sum_labelledStep hv σ
  have ha0 : ∀ i, a i ≠ 0 := labelledStep_ne_zero hv σ
  have hb := linearIndependent_labelledStep hv σ
  have hgram {τ : Equiv.Perm Face} {i j : Fin 4} (hij : i ≠ j) :
      0 < gramMinor (labelledStep v τ i) (labelledStep v τ j) := by
    rw [labelledStep_eq, labelledStep_eq, gramMinor_smul]
    exact mul_pos (by positivity) (minor_pos hv (τ.injective.ne hij))
  have hm (i : Fin 3) : 0 < gramMinor (a 0) (triple a i) := hgram (Fin.succ_ne_zero i).symm
  have hE (i : Fin 3) : tripleExcess a i < 0 := by
    have h : tripleExcess a i = excess (a 0) (a i.succ) := rfl
    rw [h, hstep, hstep, excess_smul]
    exact mul_neg_of_pos_of_neg (by positivity) (P i)
  have hw (i : Fin 3) : tripleWall a i = wallDistance v σ i := tripleWall_labelledStep hv σ i
  have hd (i : Fin 3) : 0 < tripleWall a i :=
    div_pos (neg_pos.mpr (hE i)) (Real.sqrt_pos.mpr (hm i))
  obtain ⟨e, α, F⟩ := exists_tripleFrame hm
  have hsin (i j : Fin 3) (hij : i ≠ j) : Real.sin (α i - α j) ≠ 0 :=
    F.sin_ne_zero (ha0 0) ha hb hm hij
  set κ := (4 * s ^ 2)⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  -- the poles
  have hpole (i : Fin 3) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ((∀ j, wallDistance v σ i ≤ wallDistance v σ j) → ∃ g : ℂ × ℂ → ℂ,
        AnalyticAt ℂ g ((wallDistance v σ i * Real.cos (α i) : ℝ),
          (wallDistance v σ i * Real.sin (α i) : ℝ)) ∧
        ∀ᶠ z : ℝ × ℝ in
          𝓝 (wallDistance v σ i * Real.cos (α i), wallDistance v σ i * Real.sin (α i)),
          z.1 * Real.cos (α i) + z.2 * Real.sin (α i) < wallDistance v σ i →
            symmetricDensity a e κ (z.1, z.2) =
              ((wallNumerator v (wallChart σ i) ε (z.2 * Real.cos (α i) - z.1 * Real.sin (α i)) /
                (wallDistance v σ i - (z.1 * Real.cos (α i) + z.2 * Real.sin (α i))) : ℝ) : ℂ) +
              g (z.1, z.2)) := by
    by_cases hmin : ∀ j, wallDistance v σ i ≤ wallDistance v σ j
    · obtain ⟨ε, hε, g, hg, h⟩ := symmetricDensity_pole hr hk F (ha0 0) ha ha0 hm hsin i
        (hgram (τ := wallChart σ i) (by decide)) (hd i) (fun j => by rw [hw, hw]; exact hmin j) κ
      refine ⟨ε, hε, fun _ => ⟨g, by rwa [← hw], ?_⟩⟩
      rw [← hw]
      filter_upwards [h] with z hz hlt
      rw [hz hlt]
      have h1 : κ * (4 * (s ^ 2 * wallNumerator v (wallChart σ i) ε
          (z.2 * Real.cos (α i) - z.1 * Real.sin (α i)))) = wallNumerator v (wallChart σ i) ε
            (z.2 * Real.cos (α i) - z.1 * Real.sin (α i)) := by
        rw [hκ]
        field_simp
      simp only [ha', activated_labelledStep]
      rw [numerator_eq hv, ← hs, h1]
    · exact ⟨1, Or.inl rfl, fun h => absurd h hmin⟩
  choose ε hε hpole using hpole
  refine ⟨symmetricDensity a e κ, α, ε, ⟨hε, hsin, fun x y => symmetricDensity_neg _ _ _ _ _,
    fun x y h => ?_, hpole⟩, ?_⟩
  · exact (symmetricDensity_analytic F ha ha0 hm κ (z := (x, y)) fun i => by
      rw [hw]
      exact h i).1
  · have hR : Rigidity.cumulativeRadius v = ‖a 0‖ / 2 := by
      have h1 := rawMaximum_of_singleton hv σ fun i => (P i).le
      have h2 : Rigidity.cumulativeRadius v = rawMaximum v / (3 * TetraGram.volume v) := rfl
      rw [hstep, norm_smul, Real.norm_of_nonneg hs0.le, ← h1, h2, hs]
      ring
    rw [hR]
    refine single_coefficients F ha ha0 hb hm hE hκ0 fun J => ?_
    rw [← hR]
    refine expandsThrough_of_reading ?_
    simp only [ha', labelledStep, normalizedMoment_relabel]
    rw [funext (normalizedMoment_faceStep v hv), ← funext (HeatTrace.heat_readings hv).2.2]
    exact hc J

end HearingTetrahedra.LowContactFormula
