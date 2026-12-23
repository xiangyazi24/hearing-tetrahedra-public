import HearingTetrahedra.GermFormula.BlockPlanarCrossing

/-!
# Deterministic cutoff limit for the tilted crossing cells

After dividing both endpoints by the duration, the optical cutoff tends to
the indicator that the cell fraction lies strictly between one quarter and
three quarters. The two endpoints are handled jointly; this argument does
not assume a stochastic path limit.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open InnerProductGeometry Real Set Filter
open scoped Topology InnerProductSpace

/-- Positive scaling preserves all signs and arguments in the cutoff. -/
theorem crossingCut_scaled_iff (D : PlanarBlock) (U : OpticalWindows D)
    {N : ℕ} (hN : 0<N) (x y : BlockPlane) :
    crossingCut D U N ((N:ℝ) • x) ((N:ℝ) • y) ↔ crossingCut D U 1 x y := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hz (a : ℝ) : 0 < (N:ℝ)*a ↔ 0<a := by
    exact mul_pos_iff_of_pos_left hn
  unfold crossingCut
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hn,real_inner_smul_right,
    angle_smul_right_of_pos _ _ hn,Nat.cast_one,mul_one]
  rw [show ‖D.q‖*N/4=(N:ℝ)*(‖D.q‖/4) by ring,
      show 3*‖D.q‖*N/4=(N:ℝ)*(3*‖D.q‖/4) by ring]
  simp only [mul_lt_mul_iff_right₀ hn,hz]

/-- The angle of a fixed nonzero wall ray is continuous along an endpoint
sequence converging to a nonzero vector. -/
theorem wall_angle_tendsto {x : ℕ → BlockPlane} {wall v : BlockPlane}
    (hw : wall ≠ 0) (hv : v ≠ 0) (hx : Tendsto x atTop (𝓝 v)) :
    Tendsto (fun n => angle wall (x n)) atTop (𝓝 (angle wall v)) := by
  have h := continuousAt_angle (x:=(wall,v)) hw hv
  have h' : Tendsto (fun n => (wall, x n)) atTop (𝓝 (wall, v)) :=
    tendsto_const_nhds.prodMk_nhds hx
  have := h.tendsto.comp h'
  simpa only [Function.comp_def] using this

/-- The four inward component guards for the two limiting rays. -/
theorem planar_inward_components (D : PlanarBlock) :
    0 < ⟪D.a,D.q⟫_ℝ ∧ 0 < ⟪D.b,D.q⟫_ℝ ∧
    0 < ⟪D.a,D.h⟫_ℝ ∧ 0 < ⟪D.b,D.h⟫_ℝ := by
  rw [real_inner_comm D.q D.a,real_inner_comm D.q D.b,
    real_inner_comm D.h D.a,real_inner_comm D.h D.b]
  exact ⟨(mul_nonneg D.lam_pos.le (sq_nonneg _)).trans_lt D.qa,
    (mul_nonneg D.lam_pos.le (sq_nonneg _)).trans_lt D.qb,
    (mul_nonneg D.lam_pos.le (sq_nonneg _)).trans_lt D.ha,
    (mul_nonneg D.lam_pos.le (sq_nonneg _)).trans_lt D.hb⟩

/-- Interior cell fractions eventually satisfy all scaled cutoff conditions.
The signs and angles follow from the physical planar block, not from a
separate assumption on the two paths. -/
theorem scaled_cutoff_inside (D : PlanarBlock) (U : OpticalWindows D)
    {τ : ℝ} (hτ : 1/4<τ ∧ τ<3/4) {x y : ℕ → BlockPlane}
    (hx : Tendsto x atTop (𝓝 (τ • D.q)))
    (hy : Tendsto y atTop (𝓝 ((1-τ) • D.h))) :
    ∀ᶠ n in atTop, crossingCut D U 1 (x n) (y n) := by
  have hτ₀ : 0<τ := by linarith [hτ.1]
  have hτ₁ : 0<1-τ := by linarith [hτ.2]
  have hc := D.speed_pos
  have hnq : D.q ≠ 0 := norm_pos_iff.mp hc
  have hnh : D.h ≠ 0 := norm_pos_iff.mp (D.equal_speed ▸ hc)
  have hwall : D.wall ≠ 0 := by
    intro h
    have hu := D.wall_unit
    rw [h,norm_zero] at hu
    norm_num at hu
  have hnx : Tendsto (fun n => ‖x n‖) atTop (𝓝 (τ*‖D.q‖)) := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hτ₀] using hx.norm
  have hny : Tendsto (fun n => ‖y n‖) atTop (𝓝 ((1-τ)*‖D.q‖)) := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hτ₁,← D.equal_speed] using hy.norm
  have hxlo : ‖D.q‖/4 < τ*‖D.q‖ := by nlinarith [mul_lt_mul_of_pos_right hτ.1 hc]
  have hxhi : τ*‖D.q‖ < 3*‖D.q‖/4 := by nlinarith [mul_lt_mul_of_pos_right hτ.2 hc]
  have hylo : ‖D.q‖/4 < (1-τ)*‖D.q‖ := by nlinarith [mul_lt_mul_of_pos_right hτ.2 hc]
  have hyhi : (1-τ)*‖D.q‖ < 3*‖D.q‖/4 := by nlinarith [mul_lt_mul_of_pos_right hτ.1 hc]
  have hin (a : BlockPlane) {v : BlockPlane} {z : ℕ → BlockPlane}
      (hz : Tendsto z atTop (𝓝 v)) :
      Tendsto (fun n => ⟪a,z n⟫_ℝ) atTop (𝓝 ⟪a,v⟫_ℝ) := by
    have hcont : Continuous (fun w : BlockPlane => ⟪a,w⟫_ℝ) := by fun_prop
    exact hcont.continuousAt.tendsto.comp hz
  obtain ⟨haq,hbq,hah,hbh⟩ := planar_inward_components D
  have hxa : 0 < ⟪D.a,τ • D.q⟫_ℝ := by rw [real_inner_smul_right]; positivity
  have hxb : 0 < ⟪D.b,τ • D.q⟫_ℝ := by rw [real_inner_smul_right]; positivity
  have hya : 0 < ⟪D.a,(1-τ) • D.h⟫_ℝ := by rw [real_inner_smul_right]; positivity
  have hyb : 0 < ⟪D.b,(1-τ) • D.h⟫_ℝ := by rw [real_inner_smul_right]; positivity
  have hax : Tendsto (fun n => angle D.wall (x n)) atTop (𝓝 D.phi) := by
    simpa only [angle_smul_right_of_pos D.wall D.q hτ₀,PlanarBlock.phi] using
      wall_angle_tendsto hwall (smul_ne_zero hτ₀.ne' hnq) hx
  have hay : Tendsto (fun n => angle D.wall (y n)) atTop (𝓝 D.psi) := by
    simpa only [angle_smul_right_of_pos D.wall D.h hτ₁,PlanarBlock.psi] using
      wall_angle_tendsto hwall (smul_ne_zero hτ₁.ne' hnh) hy
  filter_upwards [hnx.eventually (Ioo_mem_nhds hxlo hxhi),
    hny.eventually (Ioo_mem_nhds hylo hyhi),
    (hin D.a hx).eventually (lt_mem_nhds hxa),
    (hin D.b hx).eventually (lt_mem_nhds hxb),
    (hin D.a hy).eventually (lt_mem_nhds hya),
    (hin D.b hy).eventually (lt_mem_nhds hyb),
    Metric.tendsto_nhds.mp hax _ U.phi_pos,Metric.tendsto_nhds.mp hay _ U.psi_pos]
      with n hxn hyn xa xb ya yb φ ψ
  unfold crossingCut
  simp only [Nat.cast_one,mul_one]
  exact ⟨hxn.1,hxn.2,hyn.1,hyn.2,xa,xb,ya,yb,
    by simpa only [Real.dist_eq] using φ,by simpa only [Real.dist_eq] using ψ⟩

/-- Outside the interior cell interval the radial cutoff eventually fails.
No condition on the limiting argument of a zero endpoint is needed. -/
theorem scaled_cutoff_outside (D : PlanarBlock) (U : OpticalWindows D)
    {τ : ℝ} (hτ : 0<τ) (hout : τ<1/4 ∨ 3/4<τ) {x y : ℕ → BlockPlane}
    (hx : Tendsto x atTop (𝓝 (τ • D.q))) :
    ∀ᶠ n in atTop, ¬crossingCut D U 1 (x n) (y n) := by
  have hnx : Tendsto (fun n => ‖x n‖) atTop (𝓝 (τ*‖D.q‖)) := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hτ] using hx.norm
  rcases hout with hlo|hhi
  · have ht : τ*‖D.q‖ < ‖D.q‖/4 := by nlinarith [mul_lt_mul_of_pos_right hlo D.speed_pos]
    filter_upwards [hnx.eventually (gt_mem_nhds ht)] with n hn hh
    have h := hh.1
    simp only [Nat.cast_one,mul_one] at h
    linarith
  · have ht : 3*‖D.q‖/4 < τ*‖D.q‖ := by nlinarith [mul_lt_mul_of_pos_right hhi D.speed_pos]
    filter_upwards [hnx.eventually (lt_mem_nhds ht)] with n hn hh
    have h := hh.2.1
    simp only [Nat.cast_one,mul_one] at h
    linarith

/-- The deterministic window limit for the unscaled endpoints at the
growing integer horizon. The two exceptional fractions correspond to
boundaries of a Lebesgue interval. -/
theorem cutoff_limit (D : PlanarBlock) (U : OpticalWindows D)
    {τ : ℝ} (hτ : 0<τ) (_hτ1 : τ<1) (h₁ : τ≠1/4) (h₂ : τ≠3/4)
    {N : ℕ → ℕ} (hN : ∀ᶠ n in atTop, 0<N n) {x y : ℕ → BlockPlane}
    (hx : Tendsto (fun n => ((N n:ℝ)⁻¹) • x n) atTop (𝓝 (τ • D.q)))
    (hy : Tendsto (fun n => ((N n:ℝ)⁻¹) • y n) atTop (𝓝 ((1-τ) • D.h))) :
    ∀ᶠ n in atTop, crossingCut D U (N n) (x n) (y n) ↔ τ∈Ioo (1/4) (3/4) := by
  have hscale : ∀ᶠ n in atTop, crossingCut D U (N n) (x n) (y n) ↔
      crossingCut D U 1 (((N n:ℝ)⁻¹) • x n) (((N n:ℝ)⁻¹) • y n) := by
    filter_upwards [hN] with n hn
    have hn' : (0:ℝ)<N n := by exact_mod_cast hn
    simpa only [smul_smul,mul_inv_cancel₀ hn'.ne',one_smul] using
      crossingCut_scaled_iff D U hn (((N n:ℝ)⁻¹) • x n) (((N n:ℝ)⁻¹) • y n)
  by_cases ht : τ ∈ Ioo (1/4) (3/4)
  · have hi := scaled_cutoff_inside D U (show 1/4<τ ∧ τ<3/4 from ht) hx hy
    filter_upwards [hscale,hi] with n hn hi
    exact hn.trans ⟨fun _ => ht,fun _ => hi⟩
  · have ho : τ<1/4 ∨ 3/4<τ := by
      rcases lt_or_ge τ (1/4) with h|h
      · exact Or.inl h
      · have hm : 1/4<τ := lt_of_le_of_ne h (Ne.symm h₁)
        have h' : 3/4≤τ := le_of_not_gt (fun hz => ht ⟨hm,hz⟩)
        exact Or.inr (lt_of_le_of_ne h' (Ne.symm h₂))
    have hi := scaled_cutoff_outside D U hτ ho (y := fun n => ((N n:ℝ))⁻¹ • y n) hx
    filter_upwards [hscale,hi] with n hn hi
    exact hn.trans ⟨fun h => False.elim (hi h),fun h => False.elim (ht h)⟩

end HearingTetrahedra.GermFormula.BlockAmplitude
