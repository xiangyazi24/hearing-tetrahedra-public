import HearingTetrahedra.GermFormula.PlanarKernelReading

/-!
# The strict optical kernel needs positivity and absolute integrability
only for large times

The limiting angular factor has a quantitative positive lower bound on the whole closed optical
window. Thus its uniform representative has the same sign eventually, even before using the
finite-time probabilistic interpretation in the kernel calculation.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Uniform strict positivity directly from the two signed denominators.
Their absolute values are at most two. -/
theorem wedgeDensity_lower {D : PlanarBlock} (U : OpticalWindows D)
    {p q : ℝ} (hp : p ∈ Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi))
    (hq : q ∈ Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi)) :
    0 < -D.nu*sin (π*D.nu) ∧
      -D.nu*sin (π*D.nu) ≤ wedgeDensity D.nu p q := by
  obtain ⟨_,_,_,hν,hν'⟩ := optical_opening U
  obtain ⟨h₁,h₂⟩ := optical_denominators U hp hq
  have hν0 : 0<D.nu := by linarith
  have hs : sin (π*D.nu) < 0 := by
    have h : 0<π*(D.nu-1) := mul_pos pi_pos (sub_pos.mpr hν)
    have h' : π*(D.nu-1)<π := by nlinarith [mul_lt_mul_of_pos_left hν' pi_pos]
    have ht := sin_pos_of_pos_of_lt_pi h h'
    rw [show π*(D.nu-1) = π*D.nu-π by ring,sin_sub,sin_pi,cos_pi] at ht
    linarith
  let u := cos (π*D.nu)-cos (D.nu*(p+q))
  let v := cos (D.nu*(p-q))-cos (π*D.nu)
  have hu : 0<u := sub_pos.mpr h₁
  have hv : 0<v := sub_pos.mpr h₂
  have hu2 : u≤2 := by
    unfold u
    linarith [cos_le_one (π*D.nu),neg_one_le_cos (D.nu*(p+q))]
  have hv2 : v≤2 := by
    unfold v
    linarith [cos_le_one (D.nu*(p-q)),neg_one_le_cos (π*D.nu)]
  have hu' : (2:ℝ)⁻¹ ≤ u⁻¹ := (inv_le_inv₀ (by norm_num) hu).mpr hu2
  have hv' : (2:ℝ)⁻¹ ≤ v⁻¹ := (inv_le_inv₀ (by norm_num) hv).mpr hv2
  have hj : 1 ≤ u⁻¹+v⁻¹ := by norm_num at hu' hv'; linarith
  have hpos : 0 < -D.nu*sin (π*D.nu) := by
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hν0) hs
  refine ⟨hpos,?_⟩
  unfold wedgeDensity
  rw [show cos (D.nu*(p+q))-cos (π*D.nu) = -u by unfold u; ring,inv_neg]
  change -D.nu*sin (π*D.nu) ≤ D.nu*sin (π*D.nu)*(-u⁻¹-v⁻¹)
  calc
    _ = (-D.nu*sin (π*D.nu))*1 := by ring
    _ ≤ (-D.nu*sin (π*D.nu))*(u⁻¹+v⁻¹) := mul_le_mul_of_nonneg_left hj hpos.le
    _ = _ := by ring

/-- Uniform convergence implies eventual pointwise positivity on the entire
physical cutoff, without an assumption on exceptional small time values. -/
theorem polarDensity_eventually_nonneg (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hK : UniformCrossingAsymptotic K ‖D.q‖ D.nu
      (Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi))
      (Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi))) :
    ∀ᶠ n in atTop, ∀ z : ShellPoint,
      0 ≤ polarDensity D U K n z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  let η := -D.nu*sin (π*D.nu)
  have hpc : D.phi ∈ Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi) :=
    ⟨by linarith [U.phi_pos],by linarith [U.phi_pos]⟩
  have hqc : D.psi ∈ Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi) :=
    ⟨by linarith [U.psi_pos],by linarith [U.psi_pos]⟩
  have hη : 0<η := (wedgeDensity_lower U hpc hqc).1
  obtain ⟨n₀,h₀⟩ := hK (η/2) (half_pos hη)
  filter_upwards [eventually_ge_atTop n₀,eventually_gt_atTop (0:ℕ)] with n hn hn'
  intro z
  by_cases hc : polarCut D U n z.1 z.2.1 z.2.2.1 z.2.2.2
  · obtain ⟨hr,hs,hp,hq⟩ := hc
    have hnR : (0:ℝ)<n := by exact_mod_cast hn'
    have hp' : z.2.2.1 ∈ Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi) := by
      obtain ⟨ha,hb⟩ := abs_lt.mp hp
      exact ⟨by linarith,by linarith⟩
    have hq' : z.2.2.2 ∈ Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi) := by
      obtain ⟨ha,hb⟩ := abs_lt.mp hq
      exact ⟨by linarith,by linarith⟩
    have he := h₀ n hn _ ⟨hr.1.le,hr.2.le⟩ _ ⟨hs.1.le,hs.2.le⟩ _ hp' _ hq'
    have hl := (wedgeDensity_lower U hp' hq').2
    have hnorm : 0 < (4*π*n)*sqrt (π*z.1*z.2.1/n)*exp ((z.1+z.2.1)^2/(4*n)) := by
      have hR : 0<z.1 := (div_pos (mul_pos D.speed_pos hnR) (by norm_num)).trans hr.1
      have hS : 0<z.2.1 := (div_pos (mul_pos D.speed_pos hnR) (by norm_num)).trans hs.1
      positivity
    have hprod : 0 ≤ (4*π*n)*sqrt (π*z.1*z.2.1/n)*exp ((z.1+z.2.1)^2/(4*n)) *
        K n z.1 z.2.1 z.2.2.1 z.2.2.2 := by
      have he' := (abs_le.mp he).1
      change η ≤ wedgeDensity D.nu z.2.2.1 z.2.2.2 at hl
      linarith
    have hk := nonneg_of_mul_nonneg_right hprod hnorm
    have hR : 0<z.1 := (div_pos (mul_pos D.speed_pos hnR) (by norm_num)).trans hr.1
    have hS : 0<z.2.1 := (div_pos (mul_pos D.speed_pos hnR) (by norm_num)).trans hs.1
    have hc' : polarCut D U n z.1 z.2.1 z.2.2.1 z.2.2.2 := ⟨hr,hs,hp,hq⟩
    rw [polarDensity,if_pos hc']
    positivity
  · simp [polarDensity,hc]

/-- Measurability of the original cutoff density is inherited from that
of the chosen kernel representative. -/
theorem polarDensity_measurable (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (n : ℕ) (hm : Measurable (fun z : ShellPoint => K n z.1 z.2.1 z.2.2.1 z.2.2.2)) :
    Measurable (fun z : ShellPoint => polarDensity D U K n z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold polarDensity
  apply Measurable.ite
  · unfold polarCut
    simp only [mem_Ioo,Set.ofPred_and]
    repeat' apply MeasurableSet.inter
    all_goals apply measurableSet_lt <;> fun_prop
  · fun_prop
  · exact measurable_const

end HearingTetrahedra.GermFormula.BlockAmplitude
