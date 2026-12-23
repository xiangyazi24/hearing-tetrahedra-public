import HearingTetrahedra.GermFormula.BlockWallFrameSections

/-! # Reweighting the free endpoint by the one-wall survival probability

The factor is zero on the far side of the wall. No use of regular conditional
probabilities is required: identify measures on indicator tests, then integrate
an arbitrary nonnegative Borel observation.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory ProbabilityTheory BridgeLaw
open scoped ENNReal Topology NNReal InnerProductSpace

/-- The probability that a Brownian bridge of duration `T` from `0` to `z` stays below the wall `b`.
The Brownian motion has the variance `2 t` at time `t`. -/
def wallWeight (T b z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1-exp (-(b*(b-z)/T)))

theorem wallWeight_meas (T b : ℝ) : Measurable (wallWeight T b) := by
  unfold wallWeight; fun_prop

private theorem wallWeight_out {T b z : ℝ} (hT : 0<T) (hb : 0≤b) (hz : b≤z) :
    wallWeight T b z=0 := by
  apply ENNReal.ofReal_eq_zero.mpr
  apply sub_nonpos.mpr
  apply Real.one_le_exp_iff.mpr
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr hz)) hT.le)

/-- The scalar image density relative to the free heat endpoint. -/
theorem wallWeight_density {T b z : ℝ} (hT : 0<T) :
    ENNReal.ofReal (gaussKernel T z-gaussKernel T (2*b-z)) =
      gaussDensity T z * wallWeight T b z := by
  have he : gaussKernel T (2*b-z) =
      gaussKernel T z*exp (-(b*(b-z)/T)) := by
    unfold gaussKernel
    simp only [Real.norm_eq_abs,sq_abs,mul_assoc]
    rw [← Real.exp_add]
    congr 2; field_simp; ring
  rw [he,show gaussKernel T z - gaussKernel T z * exp (-(b*(b-z)/T)) =
      gaussKernel T z * (1-exp (-(b*(b-z)/T))) by ring,
    ENNReal.ofReal_mul (gaussKernel_nonneg hT _)]
  rfl

private theorem test_ext {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (H : ∀ f : α→ℝ≥0∞, Measurable f → (∀ a,f a≤1) →
      (∫⁻ a,f a ∂μ)=∫⁻ a,f a ∂ν) : μ=ν := by
  ext s hs
  have h := H (s.indicator fun _ => (1:ℝ≥0∞)) (measurable_const.indicator hs)
    (fun x => by by_cases hx : x∈s <;> simp [hx])
  rwa [lintegral_indicator_const hs,lintegral_indicator_const hs,one_mul,one_mul] at h

private theorem joint_tangent_free (v : Fin 2→BlockPlane) (hv : Orthonormal ℝ v)
    {N : ℕ} (hn : 0<N) (G : ℝ×ℝ→ℝ≥0∞) (hg : Measurable G) :
    (∫⁻ w, G (⟪motion (N:ℝ) w,v 0⟫_ℝ,⟪motion (N:ℝ) w,v 1⟫_ℝ) ∂bridgeProb BlockPlane) =
    ∫⁻ z, ∫⁻ y, G (z,y) ∂gaussMeasure ℝ (N:ℝ) ∂gaussMeasure ℝ (N:ℝ) := by
  let T : ℝ≥0 := N
  have hT : 0<T := Nat.cast_pos.mpr hn
  have := isProbabilityMeasure_gaussMeasure (V:=ℝ) (Nat.cast_pos.mpr hn)
  have : IsProbabilityMeasure (gaussMeasure ℝ (T:ℝ)) := isProbabilityMeasure_gaussMeasure hT
  let P := fun w => ((fun t : ℝ≥0 => ⟪motion (t:ℝ) w,v 0⟫_ℝ),⟪motion (T:ℝ) w,v 1⟫_ℝ)
  let H := fun z : (ℝ≥0→ℝ)×ℝ => G (z.1 T,z.2)
  have hH : Measurable H :=
    hg.comp (((measurable_pi_apply T).comp measurable_fst).prodMk measurable_snd)
  have hP : Measurable P := (measurable_pi_lambda _ (fun _ => by fun_prop)).prodMk (by fun_prop)
  have hM : (bridgeProb BlockPlane).map P =
      ((bridgeProb ℝ).map scalarEndpointPath).prod (gaussMeasure ℝ (T:ℝ)) :=
    normal_path_tangent_law v hv hT
  change (∫⁻ w,H (P w) ∂bridgeProb BlockPlane) = _
  rw [← lintegral_map hH hP,hM,lintegral_prod _ hH.aemeasurable,
    lintegral_map hH.lintegral_prod_right' measurable_scalarEndpointPath]
  let K := fun z : ℝ => ∫⁻ y, G (z,y) ∂gaussMeasure ℝ (N:ℝ)
  change (∫⁻ w,K (motion N w) ∂bridgeProb ℝ)=_
  rw [← lintegral_map hg.lintegral_prod_right' (measurable_motion _),
    scalar_endpoint_heatLaw (Nat.cast_pos.mpr hn)]

open scoped Classical in
/-- The joint section as a reweighting on precisely the original
planar sample, for bounded and unbounded endpoint tests alike. -/
theorem block_axis_reweight (v : Fin 2→BlockPlane) (hv : Orthonormal ℝ v)
    {N : ℕ} (hn : 0<N) {b : ℝ} (hb : 0<b) {G : ℝ×ℝ→ℝ≥0∞} (hg : Measurable G) :
    (∫⁻ w, if wallPathBelow N b (fun s => ⟪motion (s:ℝ) w,v 0⟫_ℝ) then
      G (⟪motion (N:ℝ) w,v 0⟫_ℝ,⟪motion (N:ℝ) w,v 1⟫_ℝ) else 0 ∂bridgeProb BlockPlane) =
    ∫⁻ w, wallWeight (N:ℝ) b ⟪motion (N:ℝ) w,v 0⟫_ℝ *
      G (⟪motion (N:ℝ) w,v 0⟫_ℝ,⟪motion (N:ℝ) w,v 1⟫_ℝ) ∂bridgeProb BlockPlane := by
  classical
  let μ := bridgeProb BlockPlane
  let L := fun w : BridgeSpace BlockPlane => (⟪motion (N:ℝ) w,v 0⟫_ℝ,⟪motion (N:ℝ) w,v 1⟫_ℝ)
  let S := {w : BridgeSpace BlockPlane | wallPathBelow N b (fun s => ⟪motion (s:ℝ) w,v 0⟫_ℝ)}
  let W := fun w : BridgeSpace BlockPlane => wallWeight N b (L w).1
  have hL : Measurable L := by dsimp [L]; fun_prop
  have hW : Measurable W := (wallWeight_meas _ _).comp (measurable_fst.comp hL)
  have hS : MeasurableSet S := by
    simp only [S,wallPathBelow,Set.ofPred_forall]
    exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      measurableSet_lt (by fun_prop) measurable_const
  let μ₁ := (μ.restrict S).map L
  let μ₂ := (μ.withDensity W).map L
  have lhs (f : ℝ×ℝ→ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ z,f z ∂μ₁) = ∫⁻ w, if w∈S then f (L w) else 0 ∂μ := by
    rw [show (∫⁻ z,f z ∂μ₁)=(∫⁻ z,f z ∂(μ.restrict S).map L) from rfl,
      lintegral_map hf hL,← lintegral_indicator hS]; rfl
  have rhs (f : ℝ×ℝ→ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ z,f z ∂μ₂)=∫⁻ w,W w*f (L w) ∂μ := by
    exact (lintegral_map hf hL).trans (lintegral_withDensity_eq_lintegral_mul _ hW (hf.comp hL))
  have hp : 0<(N:ℝ) := Nat.cast_pos.mpr hn
  have := isProbabilityMeasure_gaussMeasure (V:=ℝ) hp
  have eqM : μ₁=μ₂ := by
    apply test_ext
    intro f hf hf1
    rw [lhs f hf,rhs f hf]
    let H := fun z : ℝ×ℝ => wallWeight N b z.1*f z
    have hH : Measurable H := ((wallWeight_meas _ _).comp measurable_fst).mul hf
    have k := normal_tangent_wall_section v hv hn hb hf hf1
    have k' := joint_tangent_free v hv hn H hH
    change (∫⁻ w, if wallPathBelow N b (fun s => ⟪motion (s:ℝ) w,v 0⟫_ℝ) then
      f (L w) else 0 ∂bridgeProb BlockPlane) = ∫⁻ w,H (L w) ∂bridgeProb BlockPlane
    rw [k,k']
    have aux (z : ℝ) : (∫⁻ y,H (z,y) ∂gaussMeasure ℝ (N:ℝ)) =
      wallWeight N b z * ∫⁻ y,f (z,y) ∂gaussMeasure ℝ (N:ℝ) := by
      have hz : Measurable (fun y : ℝ => f (z,y)) :=
        hf.comp (measurable_const.prodMk measurable_id)
      exact lintegral_const_mul (μ:=gaussMeasure ℝ (N:ℝ)) (wallWeight N b z) hz
    simp_rw [aux]
    let A := fun z : ℝ => ∫⁻ y,f (z,y) ∂gaussMeasure ℝ (N:ℝ)
    have hA : Measurable A := hf.lintegral_prod_right'
    have hden : (∫⁻ z, wallWeight N b z*A z ∂gaussMeasure ℝ (N:ℝ)) =
        ∫⁻ z, gaussDensity (N:ℝ) z*(wallWeight N b z*A z) :=
      lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussDensity (V:=ℝ) (N:ℝ))
        ((wallWeight_meas _ _).mul hA)
    change (∫⁻ x in Iic b, ENNReal.ofReal (gaussKernel (N:ℝ) x-gaussKernel (N:ℝ) (2*b-x))*A x) =
      ∫⁻ z, wallWeight N b z*A z ∂gaussMeasure ℝ (N:ℝ)
    rw [hden,← lintegral_indicator measurableSet_Iic]
    apply lintegral_congr
    intro z
    by_cases hz : z∈Iic b
    · simp [hz,wallWeight_density hp,mul_assoc]
    · simp [hz,wallWeight_out hp hb.le (le_of_not_ge hz)]
  change (∫⁻ w, if w∈S then G (L w) else 0 ∂μ) = ∫⁻ w,W w*G (L w) ∂μ
  rw [← lhs G hg,← rhs G hg,eqM]

end HearingTetrahedra.GermFormula.BlockAmplitude
