import HearingTetrahedra.GermFormula.PlanarSaddleWindow

/-!
# Applying the joint saddle to the uniformly normalized crossing kernel

This is the rescaled shell estimate.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real MeasureTheory Set Filter
open scoped Topology

/-- Precisely the dimensionless kernel used in the uniform asymptotic
statement. -/
def normalizedCrossingKernel (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (n : ℕ) (r s p q : ℝ) : ℝ :=
  (4*π*n)*sqrt (π*r*s/n)*exp ((r+s)^2/(4*n))*K n r s p q

/-- The dimensionless kernel evaluated at the four rescaled
coordinates. -/
def shellKernel (D : PlanarBlock) (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (n : ℕ) (z : ShellPoint) : ℝ :=
  normalizedCrossingKernel K n (shellLeftRadius n z) (shellRightRadius ‖D.q‖ n z)
    (shellPhi D n z) (shellPsi D n z)

/-- The strict moving shell is contained in the closed windows of the
uniform density statement. -/
theorem shell_closed_coordinates (D : PlanarBlock) (U : OpticalWindows D) (n : ℕ)
    (z : ShellPoint) (hw : shellWindow D U n z) :
    shellLeftRadius n z ∈ Icc (‖D.q‖*n/4) (3*‖D.q‖*n/4) ∧
    shellRightRadius ‖D.q‖ n z ∈ Icc (‖D.q‖*n/4) (3*‖D.q‖*n/4) ∧
    shellPhi D n z ∈ Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi) ∧
    shellPsi D n z ∈ Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi) := by
  obtain ⟨hn,hl,hr,hφ,hψ⟩ := hw
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h₁ := mul_le_mul_of_nonneg_left hl.1.le hn'
  have h₂ := mul_le_mul_of_nonneg_left hl.2.le hn'
  have h₃ := mul_le_mul_of_nonneg_left hr.1.le hn'
  have h₄ := mul_le_mul_of_nonneg_left hr.2.le hn'
  obtain ⟨h₅,h₆⟩ := abs_lt.mp hφ
  obtain ⟨h₇,h₈⟩ := abs_lt.mp hψ
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · unfold shellLeftRadius; nlinarith
  · unfold shellLeftRadius; nlinarith
  · unfold shellRightRadius; nlinarith
  · unfold shellRightRadius; nlinarith

/-- Uniform kernel asymptotics on the original closed boxes give a
positive uniform bound for the rescaled moving-shell integrand. -/
theorem shellKernel_bound (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hK : UniformCrossingAsymptotic K ‖D.q‖ D.nu
      (Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi))
      (Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ n₀, ∀ n ≥ n₀, ∀ z, shellWindow D U n z →
      |shellKernel D K n z| ≤ M := by
  obtain ⟨M,hM,hD⟩ := optical_density_bound U
  obtain ⟨n₀,hn₀⟩ := hK 1 one_pos
  refine ⟨M+1,by linarith, n₀,fun n hn z hw => ?_⟩
  obtain ⟨hr,hs,hp,hq⟩ := shell_closed_coordinates D U n z hw
  have he := hn₀ n hn _ hr _ hs _ hp _ hq
  change |shellKernel D K n z -
    wedgeDensity D.nu (shellPhi D n z) (shellPsi D n z)| ≤ 1 at he
  calc
    _ = |(shellKernel D K n z -
          wedgeDensity D.nu (shellPhi D n z) (shellPsi D n z)) +
          wedgeDensity D.nu (shellPhi D n z) (shellPsi D n z)| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ M + 1 := by linarith [he,hD _ hp _ hq]

/-- A uniformly small additive difference preserves a real limit. -/
private theorem tendsto_of_uniform_difference {A W : ℕ → ℝ} {w : ℝ}
    (h : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, |A n-W n| ≤ ε)
    (hW : Tendsto W atTop (𝓝 w)) : Tendsto A atTop (𝓝 w) := by
  have he : Tendsto (fun n => A n-W n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h (ε/2) (half_pos hε)] with n hn
    rw [Real.dist_eq,sub_zero]
    linarith
  simpa only [sub_add_cancel,zero_add] using he.add hW

/-- On each fixed interior radial fraction the normalized kernel tends to
the central angular density. -/
theorem shellKernel_limit (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hK : UniformCrossingAsymptotic K ‖D.q‖ D.nu
      (Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi))
      (Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi)))
    (z : ShellPoint) (hl : shellInterval ‖D.q‖ z.1) :
    Tendsto (fun n => shellKernel D K n z) atTop
      (𝓝 (wedgeDensity D.nu D.phi D.psi)) := by
  have hw := shellWindow_eventually D U z hl
  obtain ⟨hφ,hψ⟩ := shell_angles_limit D z hl
  have hD : Tendsto (fun n => wedgeDensity D.nu (shellPhi D n z) (shellPsi D n z))
      atTop (𝓝 (wedgeDensity D.nu D.phi D.psi)) := by
    simpa only [Function.comp_def] using
      (optical_density_center U).tendsto.comp (hφ.prodMk_nhds hψ)
  apply tendsto_of_uniform_difference (A := fun n => shellKernel D K n z)
    (W := fun n => wedgeDensity D.nu (shellPhi D n z) (shellPsi D n z)) ?_ hD
  intro ε hε
  obtain ⟨n₀,hn₀⟩ := hK ε hε
  filter_upwards [hw,eventually_ge_atTop n₀] with n hn hw₀
  obtain ⟨hr,hs,hp,hq⟩ := shell_closed_coordinates D U n z hn
  have hb := hn₀ n hw₀ _ hr _ hs _ hp _ hq
  change |shellKernel D K n z -
    wedgeDensity D.nu (shellPhi D n z) (shellPsi D n z)| ≤ ε at hb
  exact hb

/-- Measurability of the rescaled cutoff integrand follows from
measurability of the four-variable density representative. -/
theorem shellKernel_measurable (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hm : ∀ n, Measurable (fun z : ShellPoint => K n z.1 z.2.1 z.2.2.1 z.2.2.2))
    (n : ℕ) : Measurable (shellIntegrand (shellWindow D U)
      (shellLeftScale ‖D.q‖) (shellRightScale ‖D.q‖) (shellKernel D K) n) := by
  have hr : Measurable (fun z : ShellPoint => shellLeftRadius n z) := by
    unfold shellLeftRadius
    fun_prop
  have hs : Measurable (fun z : ShellPoint => shellRightRadius ‖D.q‖ n z) := by
    unfold shellRightRadius shellRightRatio
    fun_prop
  have hp : Measurable (fun z : ShellPoint => shellPhi D n z) := by
    unfold shellPhi shellLeftScale
    fun_prop
  have hq : Measurable (fun z : ShellPoint => shellPsi D n z) := by
    unfold shellPsi shellRightScale shellRightRadius shellRightRatio
    fun_prop
  have hcoords : Measurable (fun z : ShellPoint =>
      (shellLeftRadius n z, shellRightRadius ‖D.q‖ n z,
        shellPhi D n z, shellPsi D n z)) := hr.prodMk (hs.prodMk (hp.prodMk hq))
  have hK : Measurable (fun z : ShellPoint =>
      K n (shellLeftRadius n z) (shellRightRadius ‖D.q‖ n z)
        (shellPhi D n z) (shellPsi D n z)) := (hm n).comp hcoords
  have hmK : Measurable (shellKernel D K n) := by
    unfold shellKernel normalizedCrossingKernel
    fun_prop (disch := assumption)
  have hratio : Measurable (shellRightRatio ‖D.q‖ n) := by
    unfold shellRightRatio
    fun_prop
  have hw : MeasurableSet {z : ShellPoint | shellWindow D U n z} := by
    unfold shellWindow shellInterval
    simp only [Set.ofPred_and, mem_Ioo]
    repeat' apply MeasurableSet.inter
    all_goals apply measurableSet_lt <;> (try
      simp only [shellRightRatio,shellPhi,shellPsi,shellLeftScale,shellRightScale,
        shellRightRadius,shellLeftRadius]) <;> first | assumption | fun_prop
  unfold shellIntegrand
  apply Measurable.ite hw
  · unfold angularWeight shellLeftScale shellRightScale shellLeftRadius shellRightRadius
      shellRightRatio
    fun_prop
  · exact measurable_const

/-- Uniform joint-hit kernel asymptotics imply the joint rescaled shell
limit with the exact product Gaussian mass. -/
theorem shell_kernel_integral_limit (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hm : ∀ n, Measurable (fun z : ShellPoint => K n z.1 z.2.1 z.2.2.1 z.2.2.2))
    (hK : UniformCrossingAsymptotic K ‖D.q‖ D.nu
      (Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi))
      (Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi))) :
    Tendsto (fun n => ∫ z, shellIntegrand (shellWindow D U)
      (shellLeftScale ‖D.q‖) (shellRightScale ‖D.q‖) (shellKernel D K) n z ∂shellMeasure)
      atTop (𝓝 (wedgeDensity D.nu D.phi D.psi * (‖D.q‖/2)*(sqrt π)^3)) := by
  apply joint_shell_limit ‖D.q‖ _ D.speed_pos (shellWindow D U) _ _ _
    (shellWindow_guard D U) (shellKernel_bound D U K hK) (shellKernel_measurable D U K hm)
  intro z hz
  exact ⟨shellWindow_eventually D U z hz,(shell_scales_limit D.speed_pos z hz).1,
    (shell_scales_limit D.speed_pos z hz).2,shellKernel_limit D U K hK z hz⟩

end HearingTetrahedra.GermFormula.BlockAmplitude
