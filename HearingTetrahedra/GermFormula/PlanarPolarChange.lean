import HearingTetrahedra.GermFormula.PlanarAffineSaddle

/-!
# Exact normalization of the physical polar crossing under the joint saddle

This supplies the exact Jacobians.
-/

noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real MeasureTheory Set Filter
open scoped Topology

/-- Strict radii and arguments in the original planar integral. The optical
window already lies inside the two-wall wedge. -/
def polarCut (D : PlanarBlock) (U : OpticalWindows D) (n : ℕ)
    (r s p q : ℝ) : Prop :=
  r ∈ Ioo (‖D.q‖*n/4) (3*‖D.q‖*n/4) ∧
  s ∈ Ioo (‖D.q‖*n/4) (3*‖D.q‖*n/4) ∧
  |p-D.phi| < U.deltaPhi ∧ |q-D.psi| < U.deltaPsi

/-- Classical decidability of the physical polar cutoff. -/
noncomputable instance polarCutDecidable (D : PlanarBlock) (U : OpticalWindows D)
    (n : ℕ) (r s p q : ℝ) : Decidable (polarCut D U n r s p q) :=
  Classical.propDecidable _

/-- Kernel integrand after passing from the two physical points to polar
coordinates. Both polar Jacobians are present. -/
def polarDensity (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) (n : ℕ) (r s p q : ℝ) : ℝ :=
  if polarCut D U n r s p q then r*s *
    exp ((‖D.q‖*r*cos (p-D.phi)+‖D.q‖*s*cos (q-D.psi))/2-‖D.q‖^2*n/4) *
    K n r s p q else 0

/-- The second affine radius agrees with the earlier shell parametrization. -/
theorem shellRightRadius_affine (c : ℝ) {n : ℕ} (hn : 0<n) (z : ShellPoint) :
    2*sqrt (n:ℝ)*z.2.1+(c*n-shellLeftRadius n z) = shellRightRadius c n z := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hroot := (sqrt_pos.2 hn').ne'
  unfold shellRightRadius shellRightRatio shellLeftRadius
  field_simp [hroot]
  ring_nf
  rw [sq_sqrt hn'.le]
  ring

/-- Positive multiplication converts the radial window to a fixed
fraction window. -/
theorem radial_mem_iff (c l : ℝ) {n : ℕ} (hn : 0<n) :
    (n:ℝ)*l ∈ Ioo (c*n/4) (3*c*n/4) ↔ l ∈ Ioo (c/4) (3*c/4) := by
  have h : (0:ℝ)<n := by exact_mod_cast hn
  change c*n/4 < (n:ℝ)*l ∧ (n:ℝ)*l < 3*c*n/4 ↔ _
  rw [show c*n/4 = (n:ℝ)*(c/4) by ring,show 3*c*n/4 = (n:ℝ)*(3*c/4) by ring]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨lt_of_mul_lt_mul_left h₁ h.le,lt_of_mul_lt_mul_left h₂ h.le⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨mul_lt_mul_of_pos_left h₁ h,mul_lt_mul_of_pos_left h₂ h⟩

/-- The four Jacobians multiplying the normalized polar density. -/
def rescaledPolarDensity (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) (n : ℕ) (z : ShellPoint) : ℝ :=
  let c := ‖D.q‖
  let r := shellLeftRadius n z
  let s := shellRightRadius c n z
  let R := safeAngularScale c r
  let S := safeAngularScale c s
  (n*(2*sqrt (n:ℝ))*(2/R)*(2/S)) *
    polarDensity D U K n r s (2/R*z.2.2.1+D.phi) (2/S*z.2.2.2+D.psi) / n

/-- On the positive radial window the safe scales equal the physical
scales and both angular coordinates coincide with the shell variables. -/
private theorem angular_coordinates (D : PlanarBlock) (n : ℕ) (z : ShellPoint)
    (hr : 0<shellLeftRadius n z) (hs : 0<shellRightRadius ‖D.q‖ n z) :
    (2/safeAngularScale ‖D.q‖ (shellLeftRadius n z))*z.2.2.1+D.phi = shellPhi D n z ∧
    (2/safeAngularScale ‖D.q‖ (shellRightRadius ‖D.q‖ n z))*z.2.2.2+D.psi = shellPsi D n z := by
  rw [safeAngularScale_of_pos (mul_pos D.speed_pos hr),
    safeAngularScale_of_pos (mul_pos D.speed_pos hs)]
  unfold shellPhi shellPsi shellLeftScale shellRightScale
  constructor <;> ring

/-- The physical cutoff is exactly the rescaled cutoff. -/
theorem polarCut_shellWindow (D : PlanarBlock) (U : OpticalWindows D) {n : ℕ}
    (hn : 0<n) (z : ShellPoint) :
    let c := ‖D.q‖
    let r := shellLeftRadius n z
    let s := shellRightRadius c n z
    polarCut D U n r s (2/safeAngularScale c r*z.2.2.1+D.phi)
      (2/safeAngularScale c s*z.2.2.2+D.psi) ↔ shellWindow D U n z := by
  dsimp only
  constructor
  · rintro ⟨hr,hs,hp,hq⟩
    have hc := D.speed_pos
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    have hr' : 0<shellLeftRadius n z := (by positivity : 0<‖D.q‖*n/4).trans hr.1
    have hs' : 0<shellRightRadius ‖D.q‖ n z := (by positivity : 0<‖D.q‖*n/4).trans hs.1
    obtain ⟨ep,eq⟩ := angular_coordinates D n z hr' hs'
    rw [ep] at hp
    rw [eq] at hq
    exact ⟨hn,(radial_mem_iff _ _ hn).mp hr,(radial_mem_iff _ _ hn).mp hs,hp,hq⟩
  · rintro ⟨_,hl,hr,hp,hq⟩
    have hL := (radial_mem_iff _ _ hn).mpr hl
    have hR := (radial_mem_iff _ _ hn).mpr hr
    have hc := D.speed_pos
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    have hr' : 0<shellLeftRadius n z := (by positivity : 0<‖D.q‖*n/4).trans hL.1
    have hs' : 0<shellRightRadius ‖D.q‖ n z := (by positivity : 0<‖D.q‖*n/4).trans hR.1
    obtain ⟨ep,eq⟩ := angular_coordinates D n z hr' hs'
    exact ⟨hL,hR,by rw [ep]; exact hp,by rw [eq]; exact hq⟩

/-- On the shell the radial sum exponent and the two cosine
exponents become exactly the three Gaussian-coordinate exponents. -/
theorem polar_exponent_rescale (D : PlanarBlock) {n : ℕ} (hn : 0<n) (z : ShellPoint)
    (hr : 0<shellLeftRadius n z) (hs : 0<shellRightRadius ‖D.q‖ n z) :
    let c := ‖D.q‖
    let r := shellLeftRadius n z
    let s := shellRightRadius c n z
    exp ((c*r*cos (shellPhi D n z-D.phi)+c*s*cos (shellPsi D n z-D.psi))/2-c^2*n/4) =
      exp (-z.2.1^2) *
      (angularWeight (shellLeftScale c n z) z.2.2.1 *
       angularWeight (shellRightScale c n z) z.2.2.2) * exp ((r+s)^2/(4*n)) := by
  dsimp only
  let c := ‖D.q‖
  let r := shellLeftRadius n z
  let s := shellRightRadius c n z
  let R := shellLeftScale c n z
  let S := shellRightScale c n z
  have hc := D.speed_pos
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hR : R^2 = c*r := sq_sqrt (mul_nonneg hc.le hr.le)
  have hS : S^2 = c*s := sq_sqrt (mul_nonneg hc.le hs.le)
  have hsum : r+s-c*n = 2*sqrt (n:ℝ)*z.2.1 := by
    have h := shellRightRadius_affine c hn z
    dsimp only [r,s,c]
    rw [← h]
    ring
  have hsumSq : (r+s-c*n)^2/(4*n) = z.2.1^2 := by
    rw [hsum,mul_pow,mul_pow,sq_sqrt hn'.le]
    field_simp [hn'.ne'] ; ring
  have hφ : shellPhi D n z-D.phi = 2*z.2.2.1/R := by unfold shellPhi R; ring
  have hψ : shellPsi D n z-D.psi = 2*z.2.2.2/S := by unfold shellPsi S; ring
  change exp ((c*r*cos (shellPhi D n z-D.phi)+c*s*cos (shellPsi D n z-D.psi))/2-c^2*n/4) =
    exp (-z.2.1^2) * (angularWeight R z.2.2.1 * angularWeight S z.2.2.2) *
      exp ((r+s)^2/(4*n))
  rw [angularWeight_cos,angularWeight_cos, hR,hS, hφ,hψ, ← Real.exp_add, ← Real.exp_add,← Real.exp_add]
  congr 1
  have h := saddle_exponent hn'.ne' r s c (2*z.2.2.1/R) (2*z.2.2.2/S)
  have hneg : -(r+s-c*(n:ℝ))^2/(4*(n:ℝ)) = -z.2.1^2 := by
    rw [neg_div,hsumSq]
  rw [hneg] at h
  linear_combination h

/-- Exact pointwise rescaling of the normalized polar integral. This is
the factor (2/(cpi^{3/2})), before integrating the unit Gaussian masses. -/
theorem rescaledPolarDensity_eq (D : PlanarBlock) (U : OpticalWindows D)
    (K : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) {n : ℕ} (hn : 0<n) (z : ShellPoint) :
    rescaledPolarDensity D U K n z =
      (2/(‖D.q‖*(sqrt π)^3)) *
        shellIntegrand (shellWindow D U) (shellLeftScale ‖D.q‖)
          (shellRightScale ‖D.q‖) (shellKernel D K) n z := by
  let c := ‖D.q‖
  let r := shellLeftRadius n z
  let s := shellRightRadius c n z
  by_cases hw : shellWindow D U n z
  · have hcut := (polarCut_shellWindow D U hn z).2 hw
    obtain ⟨hr,hs,hp,hq⟩ := shell_closed_coordinates D U n z hw
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    have hc := D.speed_pos
    have hr' : 0<r := lt_of_lt_of_le (by positivity : 0<c*n/4) hr.1
    have hs' : 0<s := lt_of_lt_of_le (by positivity : 0<c*n/4) hs.1
    obtain ⟨ep,eq⟩ := angular_coordinates D n z hr' hs'
    unfold rescaledPolarDensity
    dsimp only
    rw [polarDensity,if_pos hcut, shellIntegrand,if_pos hw, ep,eq,
      safeAngularScale_of_pos (mul_pos hc hr'),safeAngularScale_of_pos (mul_pos hc hs')]
    have hfac := simultaneous_saddle_factor hn' hr' hs' hc
    have hexp := polar_exponent_rescale D hn z hr' hs'
    unfold shellKernel normalizedCrossingKernel
    dsimp only at hexp
    change _ = _
    -- Rearrange the positive geometric prefactor, then substitute the
    -- exact exponent identity and the normalized kernel.
    calc
      _ = (n*(2*sqrt (n:ℝ))*(2/sqrt (c*r))*(2/sqrt (c*s))*(r*s)/n) *
        exp ((c*r*cos (shellPhi D n z-D.phi)+c*s*cos (shellPsi D n z-D.psi))/2-c^2*n/4) *
        K n r s (shellPhi D n z) (shellPsi D n z) := by ring
      _ = _ := by rw [hfac,hexp]; ring
  · have hcut := mt (polarCut_shellWindow D U hn z).1 hw
    simp [rescaledPolarDensity,polarDensity,shellIntegrand,hw,hcut]

end HearingTetrahedra.GermFormula.BlockAmplitude
