import HearingTetrahedra.GermFormula.PlanarEventualPositive

/-!
# The large-time planar kernel readout

An exact polar representation is needed only at sufficiently large positive times. The
four-coordinate saddle transformation, Gaussian domination, and uniform optical asymptotic then
give the exact kernel limit.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The kernel limit under the hypothesis that the polar identity holds for all large times.
The rescaling and uniform estimate are the same at every sufficiently large
time. -/
theorem planarKernelLimit_of_eventual_polar
    (h : ∀ (D : PlanarBlock) (U : OpticalWindows D),
      ∃ K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ,
        (∀ᶠ n in atTop, (crossingMass D U n).toReal =
          D.lam^2*D.area*nestedIntegral (polarDensity D U K n)) ∧
        (∀ n, Measurable (fun z : ShellPoint => K n z.1 z.2.1 z.2.2.1 z.2.2.2)) ∧
        UniformCrossingAsymptotic K ‖D.q‖ D.nu
          (Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi))
          (Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi))) :
    PlanarKernelLimit := by
  intro D U
  obtain ⟨K,hrep,hm,hK⟩ := h D U
  let c := ‖D.q‖
  let J := fun n => ∫ z, shellIntegrand (shellWindow D U)
    (shellLeftScale c) (shellRightScale c) (shellKernel D K) n z ∂shellMeasure
  have hl := shell_kernel_integral_limit D U K hm hK
  have hi := shellKernel_integrable_eventually D U K hm hK
  let a := D.lam^2*D.area*(2/(c*(sqrt π)^3))
  have he : a*(wedgeDensity D.nu D.phi D.psi*(c/2)*(sqrt π)^3) =
      D.lam^2*D.area*wedgeDensity D.nu D.phi D.psi := by
    unfold a
    have hc : c ≠ 0 := D.speed_pos.ne'
    have hπ := (sqrt_pos.2 pi_pos).ne'
    field_simp [hc,hπ]
  have hlim := hl.const_mul a
  change Tendsto (fun n => a * J n) atTop _ at hlim
  rw [he] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hi,hrep] with n hn hint hrepr
  rw [hrepr]
  have hp := nested_polar_rescale D U K hn
  have hs : nestedIntegral (fun l w x y => rescaledPolarDensity D U K n (l,w,x,y)) =
      (2/(c*(sqrt π)^3))*J n := by
    calc
      _ = nestedIntegral (fun l w x y => (2/(c*(sqrt π)^3)) *
          shellIntegrand (shellWindow D U) (shellLeftScale c) (shellRightScale c)
            (shellKernel D K) n (l,w,x,y)) := by
        congr 1
        funext l w x y
        exact rescaledPolarDensity_eq D U K hn _
      _ = (2/(c*(sqrt π)^3))*nestedIntegral
          (fun l w x y => shellIntegrand (shellWindow D U) (shellLeftScale c)
            (shellRightScale c) (shellKernel D K) n (l,w,x,y)) := by
        unfold nestedIntegral
        simp_rw [integral_const_mul]
      _ = _ := by rw [nested_eq_shellIntegral _ hint]
  change a * J n = D.lam^2*D.area*nestedIntegral (polarDensity D U K n)/n
  calc
    _ = D.lam^2*D.area*((2/(c*(sqrt π)^3))*J n) := by unfold a; ring
    _ = D.lam^2*D.area*nestedIntegral
          (fun l w x y => rescaledPolarDensity D U K n (l,w,x,y)) := by rw [hs]
    _ = _ := by rw [← hp]; ring

end HearingTetrahedra.GermFormula.BlockAmplitude
