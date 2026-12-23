import HearingTetrahedra.GermFormula.PlanarShellLimit
import HearingTetrahedra.GermFormula.PlanarOpticalDenominator

/-!
# The moving planar saddle window

The normalized kernel is evaluated at the two physical radii and angles. Every spatial point in
the rescaled interior eventually lies in the original moving window. This converts the uniform
crossing density into the joint saddle limit.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real MeasureTheory Set Filter
open scoped Topology

/-- The first physical radius, represented by its fraction of duration. -/
def shellLeftRadius (n : ℕ) (z : ShellPoint) : ℝ := (n : ℝ)*z.1

/-- The second physical radius divided by duration in the sheared shell
coordinates. -/
def shellRightRatio (c : ℝ) (n : ℕ) (z : ShellPoint) : ℝ :=
  c-z.1+2*z.2.1/sqrt (n : ℝ)

/-- The second physical radius in the sheared shell coordinates. -/
def shellRightRadius (c : ℝ) (n : ℕ) (z : ShellPoint) : ℝ :=
  (n : ℝ) * shellRightRatio c n z

/-- The angular scale at the first endpoint. -/
def shellLeftScale (c : ℝ) (n : ℕ) (z : ShellPoint) : ℝ :=
  sqrt (c*shellLeftRadius n z)

/-- The angular scale at the second endpoint. -/
def shellRightScale (c : ℝ) (n : ℕ) (z : ShellPoint) : ℝ :=
  sqrt (c*shellRightRadius c n z)

/-- The first physical angular coordinate. -/
def shellPhi (D : PlanarBlock) (n : ℕ) (z : ShellPoint) : ℝ :=
  D.phi+2*z.2.2.1/shellLeftScale ‖D.q‖ n z

/-- The second physical angular coordinate. -/
def shellPsi (D : PlanarBlock) (n : ℕ) (z : ShellPoint) : ℝ :=
  D.psi+2*z.2.2.2/shellRightScale ‖D.q‖ n z

/-- The original strict cutoff in the rescaled coordinates. -/
def shellWindow (D : PlanarBlock) (U : OpticalWindows D) (n : ℕ) (z : ShellPoint) : Prop :=
  0 < n ∧ shellInterval ‖D.q‖ z.1 ∧
  shellRightRatio ‖D.q‖ n z ∈ Ioo (‖D.q‖/4) (3*‖D.q‖/4) ∧
  |shellPhi D n z-D.phi| < U.deltaPhi ∧
  |shellPsi D n z-D.psi| < U.deltaPsi

/-- Classical decidability of the rescaled moving window. -/
noncomputable instance shellWindowDecidable (D : PlanarBlock) (U : OpticalWindows D)
    (n : ℕ) (z : ShellPoint) : Decidable (shellWindow D U n z) := Classical.propDecidable _

/-- The cut-off angular deviations fit strictly within a half-circle. -/
theorem optical_window_size (D : PlanarBlock) (U : OpticalWindows D) :
    U.deltaPhi < π ∧ U.deltaPsi < π := by
  have hp : D.phi ∈ Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi) :=
    ⟨by linarith [U.phi_pos],by linarith [U.phi_pos]⟩
  have hq : D.psi ∈ Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi) :=
    ⟨by linarith [U.psi_pos],by linarith [U.psi_pos]⟩
  have ht := optical_opening U
  obtain ⟨hφ,_,hψ,_,_,_,_⟩ := U.strict _ hp _ hq
  have hp' : D.phi+U.deltaPhi ∈ Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi) :=
    ⟨by linarith [U.phi_pos],le_rfl⟩
  have hq' : D.psi+U.deltaPsi ∈ Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi) :=
    ⟨by linarith [U.psi_pos],le_rfl⟩
  obtain ⟨_,h₁,_,_,_,_,_⟩ := U.strict _ hp' _ hq
  obtain ⟨_,_,_,h₂,_,_,_⟩ := U.strict _ hp _ hq'
  exact ⟨by linarith [ht.2.2.1],by linarith [ht.2.2.1]⟩

/-- Both masses in the original radial interval are at positive radius,
and both rescaled angular arguments have a uniform sine lower bound. -/
theorem shellWindow_guard (D : PlanarBlock) (U : OpticalWindows D) (n : ℕ) (z : ShellPoint)
    (hw : shellWindow D U n z) :
    shellInterval ‖D.q‖ z.1 ∧
      0 < shellLeftScale ‖D.q‖ n z ∧ 0 < shellRightScale ‖D.q‖ n z ∧
      |z.2.2.1/shellLeftScale ‖D.q‖ n z| ≤ π/2 ∧
      |z.2.2.2/shellRightScale ‖D.q‖ n z| ≤ π/2 := by
  obtain ⟨hn,hl,hr,hφ,hψ⟩ := hw
  have hc := D.speed_pos
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hl' : 0 < z.1 := (by positivity : 0 < ‖D.q‖/4).trans hl.1
  have hr' : 0 < shellRightRatio ‖D.q‖ n z := (by positivity : 0 < ‖D.q‖/4).trans hr.1
  have hL : 0 < shellLeftScale ‖D.q‖ n z := by unfold shellLeftScale shellLeftRadius; positivity
  have hR : 0 < shellRightScale ‖D.q‖ n z := by unfold shellRightScale shellRightRadius; positivity
  obtain ⟨hδφ,hδψ⟩ := optical_window_size D U
  refine ⟨hl,hL,hR,?_,?_⟩
  · unfold shellPhi at hφ
    rw [add_sub_cancel_left, mul_div_assoc, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hφ
    linarith
  · unfold shellPsi at hψ
    rw [add_sub_cancel_left, mul_div_assoc, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hψ
    linarith

/-- The sheared second radial fraction tends to its unsheared limit. -/
theorem rightRatio_limit (c : ℝ) (z : ShellPoint) :
    Tendsto (fun n => shellRightRatio c n z) atTop (𝓝 (c-z.1)) := by
  have hroot : Tendsto (fun n : ℕ => sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := 2*z.2.1)).div_atTop hroot
  simpa [shellRightRatio] using (tendsto_const_nhds (x := c-z.1)).add h

/-- Both radial scales diverge for a fixed radial fraction in the interior. -/
theorem shell_scales_limit {c : ℝ} (hc : 0<c) (z : ShellPoint)
    (hl : shellInterval c z.1) :
    Tendsto (fun n => shellLeftScale c n z) atTop atTop ∧
      Tendsto (fun n => shellRightScale c n z) atTop atTop := by
  have hleft : 0 < z.1 := (by positivity : 0<c/4).trans hl.1
  have hright : 0 < c-z.1 := by linarith [hl.2]
  constructor
  · have h : Tendsto (fun n : ℕ => c*((n:ℝ)*z.1)) atTop atTop := by
      have hh := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).atTop_mul_const hleft
      simpa only [mul_comm c] using hh.atTop_mul_const hc
    exact Real.tendsto_sqrt_atTop.comp h
  · have hsmall : ∀ᶠ n in atTop, (c-z.1)/2 < shellRightRatio c n z :=
      (rightRatio_limit c z).eventually (Ioi_mem_nhds (by linarith))
    have hN : Tendsto (fun n : ℕ => (n:ℝ)*((c-z.1)/2)*c) atTop atTop :=
      ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).atTop_mul_const (half_pos hright)).atTop_mul_const hc
    have h : Tendsto (fun n => c*shellRightRadius c n z) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [hsmall,hN.eventually (eventually_ge_atTop b)] with n hn hn'
      have hp := mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg n)
      have hpc := mul_le_mul_of_nonneg_right hp hc.le
      unfold shellRightRadius
      linarith
    exact Real.tendsto_sqrt_atTop.comp h

/-- Both physical angular arguments tend to their central values. -/
theorem shell_angles_limit (D : PlanarBlock) (z : ShellPoint)
    (hl : shellInterval ‖D.q‖ z.1) :
    Tendsto (fun n => shellPhi D n z) atTop (𝓝 D.phi) ∧
      Tendsto (fun n => shellPsi D n z) atTop (𝓝 D.psi) := by
  obtain ⟨hL,hR⟩ := shell_scales_limit D.speed_pos z hl
  exact ⟨by simpa [shellPhi] using
      (tendsto_const_nhds (x:=D.phi)).add ((tendsto_const_nhds (x:=2*z.2.2.1)).div_atTop hL),
    by simpa [shellPsi] using
      (tendsto_const_nhds (x:=D.psi)).add ((tendsto_const_nhds (x:=2*z.2.2.2)).div_atTop hR)⟩

/-- Every fixed point in the interior eventually satisfies all moving
cutoffs. There is no dependence on a uniform cutoff time in the point. -/
theorem shellWindow_eventually (D : PlanarBlock) (U : OpticalWindows D) (z : ShellPoint)
    (hl : shellInterval ‖D.q‖ z.1) :
    ∀ᶠ n in atTop, shellWindow D U n z := by
  have hc := D.speed_pos
  have hr : ‖D.q‖-z.1 ∈ Ioo (‖D.q‖/4) (3*‖D.q‖/4) := by
    constructor <;> linarith [hl.1,hl.2]
  have h := (rightRatio_limit ‖D.q‖ z).eventually (Ioo_mem_nhds hr.1 hr.2)
  obtain ⟨hφ,hψ⟩ := shell_angles_limit D z hl
  filter_upwards [eventually_gt_atTop (0:ℕ),h,
    Metric.tendsto_nhds.mp hφ _ U.phi_pos,
    Metric.tendsto_nhds.mp hψ _ U.psi_pos] with n hn hrn hp hq
  exact ⟨hn,hl,hrn,by simpa only [Real.dist_eq] using hp,
    by simpa only [Real.dist_eq] using hq⟩

end HearingTetrahedra.GermFormula.BlockAmplitude
