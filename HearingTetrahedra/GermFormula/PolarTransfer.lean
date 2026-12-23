import HearingTetrahedra.GermFormula.PolarWeight

/-!
# The polar measure is determined by the Cartesian joint-hit law

The sole kernel input here is an identity for the endpoint
law on the two open half-planes. The radius-angle transformation, cutoff,
and full exponential tilt are derived, not included in that input.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real MeasureTheory Set InnerProductGeometry
open CrossMoment
open scoped ENNReal InnerProductSpace

def blockWedge (D : PlanarBlock) : Set BlockPlane :=
  {x | 0 < ⟪D.a,x⟫_ℝ ∧ 0 < ⟪D.b,x⟫_ℝ}

theorem blockWedge_measurable (D : PlanarBlock) : MeasurableSet (blockWedge D) := by
  unfold blockWedge
  have m (v : BlockPlane) : Measurable (fun x : BlockPlane => ⟪v,x⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  exact (measurableSet_lt measurable_const (m D.a)).inter (measurableSet_lt measurable_const (m D.b))

def driftHitDensity (D : PlanarBlock)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) (n : ℕ) (x y : BlockPlane) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (⟪D.h,y-x⟫_ℝ/2-‖D.h‖^2*n/4) *
    K n ‖x‖ ‖y‖ (angle D.wall x) (angle D.wall y))

theorem driftHitDensity_measurable (D : PlanarBlock)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) (n : ℕ)
    (hm : Measurable (fun z : ShellPoint => K n z.1 z.2.1 z.2.2.1 z.2.2.2)) :
    Measurable (fun z : EndpointPair => driftHitDensity D K n z.1 z.2) := by
  have hk := hm.comp (endpointPolar_measurable D)
  unfold driftHitDensity
  unfold endpointPolar at hk
  unfold InnerProductGeometry.angle at hk ⊢
  fun_prop

theorem blockRadiusChart_measurable (D : PlanarBlock) (U : OpticalWindows D) :
    Measurable (fun p : ℝ × ℝ => blockRadiusChart D p.1 p.2) := by
  unfold blockRadiusChart
  exact (blockPlaneChart_preserving D U).measurable.comp (by fun_prop)

/-- Both ordinary planar polar Jacobians on an arbitrary measurable
two-endpoint integrand, prior to any kernel evaluation. -/
theorem block_pair_lintegral (D : PlanarBlock) (U : OpticalWindows D)
    (g : EndpointPair → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in blockWedge D, ∫⁻ y in blockWedge D, g (x,y)) =
      ∫⁻ p in OUPhysicalTransport.strip D.theta,
        ∫⁻ q in OUPhysicalTransport.strip D.theta,
          ENNReal.ofReal p.1 * ENNReal.ofReal q.1 *
            g (blockRadiusChart D p.1 p.2,blockRadiusChart D q.1 q.2) := by
  let h := fun x : BlockPlane => ∫⁻ y in blockWedge D, g (x,y)
  have hh : Measurable h := hg.lintegral_prod_right'
  change (∫⁻ x in blockWedge D,h x) = _
  refine (blockRadius_lintegral D U h hh).trans ?_
  apply lintegral_congr
  intro p
  unfold h
  have hg' : Measurable (fun y : BlockPlane => g (blockRadiusChart D p.1 p.2,y)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  rw [show (∫⁻ y in blockWedge D, g (blockRadiusChart D p.1 p.2,y)) = _ from
    blockRadius_lintegral D U _ hg']
  rw [← lintegral_const_mul _ (by
    exact (measurable_fst.ennreal_ofReal).mul
      (hg'.comp (blockRadiusChart_measurable D U)))]
  apply lintegral_congr
  intro q
  ring

/-- The four unrestricted scalar integrals in their physical shell order. -/
theorem shell_lintegral_order (f : ShellPoint → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p : ℝ × ℝ, ∫⁻ q : ℝ × ℝ, f (p.1,q.1,p.2,q.2)) =
      ∫⁻ z, f z ∂shellMeasure := by
  let g := fun z : (ℝ × ℝ) × (ℝ × ℝ) => f (z.1.1,z.2.1,z.1.2,z.2.2)
  have hg : Measurable g := hf.comp (by fun_prop)
  have hg' : Measurable (fun p : ℝ × ℝ => ∫⁻ q : ℝ × ℝ, g (p,q)) :=
    hg.lintegral_prod_right'
  change (∫⁻ p : ℝ × ℝ, ∫⁻ q : ℝ × ℝ, g (p,q)) = _
  change (∫⁻ p : ℝ × ℝ, (∫⁻ q : ℝ × ℝ, g (p,q)) ∂((volume : Measure ℝ).prod volume)) = _
  rw [lintegral_prod _ hg'.aemeasurable]
  unfold shellMeasure
  rw [lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro r
  have hfr : Measurable (fun z : ℝ × (ℝ × ℝ) => f (r,z)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hfr.aemeasurable]
  have hswap : Measurable (fun z : ℝ × ℝ => ∫⁻ q : ℝ, f (r,z.2,z.1,q)) :=
    Measurable.lintegral_prod_right' (by
      exact hf.comp (by fun_prop) :
      Measurable (fun z : (ℝ × ℝ) × ℝ => f (r,z.1.2,z.1.1,z.2)))
  calc
    _ = ∫⁻ p : ℝ, ∫⁻ s : ℝ, ∫⁻ q : ℝ, f (r,s,p,q) := by
      apply lintegral_congr
      intro p
      change (∫⁻ q : ℝ × ℝ, f (r,q.1,p,q.2)) = _
      exact lintegral_prod (fun q : ℝ × ℝ => f (r,q.1,p,q.2))
        (hf.comp (by fun_prop : Measurable (fun q : ℝ × ℝ => (r,q.1,p,q.2)))).aemeasurable
    _ = ∫⁻ s : ℝ, ∫⁻ p : ℝ, ∫⁻ q : ℝ, f (r,s,p,q) :=
      lintegral_lintegral_swap hswap.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro s
      exact (lintegral_prod (fun y : ℝ × ℝ => f (r,s,y))
        (hf.comp (by fun_prop : Measurable (fun y : ℝ × ℝ => (r,s,y)))).aemeasurable).symm

/-- Zero-extension of a kernel supported on the interior radius-angle set. -/
theorem shell_lintegral_strip (D : PlanarBlock) (f : ShellPoint → ℝ≥0∞)
    (hf : Measurable f)
    (hz : ∀ p q : ℝ × ℝ,
      p ∉ OUPhysicalTransport.strip D.theta ∨ q ∉ OUPhysicalTransport.strip D.theta →
        f (p.1,q.1,p.2,q.2) = 0) :
    (∫⁻ p in OUPhysicalTransport.strip D.theta,
       ∫⁻ q in OUPhysicalTransport.strip D.theta, f (p.1,q.1,p.2,q.2)) =
      ∫⁻ z, f z ∂shellMeasure := by
  let W := OUPhysicalTransport.strip D.theta
  have hW : MeasurableSet W := measurableSet_Ioi.prod measurableSet_Ioo
  rw [← shell_lintegral_order f hf,← lintegral_indicator hW]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ W
  · rw [Set.indicator_of_mem hp,← lintegral_indicator hW]
    apply lintegral_congr
    intro q
    by_cases hq : q ∈ W
    · rw [Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq,hz p q (Or.inr hq)]
  · rw [Set.indicator_of_notMem hp]
    symm
    calc
      (∫⁻ q : ℝ × ℝ, f (p.1,q.1,p.2,q.2)) =
        ∫⁻ _ : ℝ × ℝ, (0 : ℝ≥0∞) :=
          lintegral_congr (fun q => hz p q (Or.inl hp))
      _ = 0 := by simp

end HearingTetrahedra.GermFormula.BlockAmplitude
