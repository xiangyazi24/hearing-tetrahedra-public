import HearingTetrahedra.GermFormula.BlockPlanarCrossing

/-!
# Strict optical angular denominators

The closed optical windows are separated from both Sommerfeld poles. Their compactness
gives a bound for the angular density.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real Set Filter
open scoped Topology

/-- The central strict optical conditions force the wedge reciprocal opening
to lie strictly between one and two. -/
theorem optical_opening {D : PlanarBlock} (U : OpticalWindows D) :
    0 < D.theta ∧ π/2 < D.theta ∧ D.theta < π ∧ 1 < D.nu ∧ D.nu < 2 := by
  have hp : D.phi ∈ Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi) :=
    ⟨by linarith [U.phi_pos], by linarith [U.phi_pos]⟩
  have hq : D.psi ∈ Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi) :=
    ⟨by linarith [U.psi_pos], by linarith [U.psi_pos]⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := U.strict _ hp _ hq
  have ht : 0 < D.theta := h₁.trans h₂
  have ht₁ : π/2 < D.theta := by linarith [abs_nonneg (D.phi-D.psi)]
  have ht₂ : D.theta < π := by linarith
  refine ⟨ht,ht₁,ht₂,?_,?_⟩
  · unfold PlanarBlock.nu
    exact (lt_div_iff₀ ht).2 (by linarith)
  · unfold PlanarBlock.nu
    exact (div_lt_iff₀ ht).2 (by linarith)

/-- Both angular denominators are nonzero throughout the closed window.
The two have opposite signs. -/
theorem optical_denominators {D : PlanarBlock} (U : OpticalWindows D)
    {p q : ℝ} (hp : p ∈ Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi))
    (hq : q ∈ Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi)) :
    cos (D.nu*(p+q)) < cos (π*D.nu) ∧
      cos (π*D.nu) < cos (D.nu*(p-q)) := by
  obtain ⟨ht,ht₁,ht₂,hn₁,hn₂⟩ := optical_opening U
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := U.strict p hp q hq
  let β := 2*π-π*D.nu
  have hn : 0 < D.nu := by linarith
  have hb₀ : 0 < β := by dsimp [β]; nlinarith [pi_pos]
  have hb₁ : β < π := by dsimp [β]; nlinarith [pi_pos]
  have hθ : D.nu * D.theta = π := by
    unfold PlanarBlock.nu
    exact div_mul_cancel₀ _ ht.ne'
  have he : cos β = cos (π*D.nu) := cos_two_pi_sub _
  have hlo : β < D.nu*(p+q) := by
    dsimp [β]
    nlinarith [mul_lt_mul_of_pos_left h₆ hn]
  have hhi : D.nu*(p+q) < 2*π-β := by
    dsimp [β]
    nlinarith [mul_lt_mul_of_pos_left h₅ hn]
  constructor
  · rw [← he]
    by_cases h : D.nu*(p+q) ≤ π
    · exact cos_lt_cos_of_nonneg_of_le_pi hb₀.le h hlo
    · rw [← cos_two_pi_sub (D.nu*(p+q))]
      exact cos_lt_cos_of_nonneg_of_le_pi hb₀.le (by linarith) (by linarith)
  · rw [← he, ← cos_abs (D.nu*(p-q))]
    have hd : |D.nu*(p-q)| < β := by
      rw [abs_mul,abs_of_pos hn]
      dsimp [β]
      nlinarith [mul_lt_mul_of_pos_left h₇ hn]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hb₁.le hd

/-- Continuity of the physical angular density across the entire closed
window, without passing through an optical pole. -/
theorem optical_density_continuousOn {D : PlanarBlock} (U : OpticalWindows D) :
    ContinuousOn (fun z : ℝ × ℝ => wedgeDensity D.nu z.1 z.2)
      (Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi) ×ˢ
       Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi)) := by
  intro z hz
  have h := optical_denominators U hz.1 hz.2
  unfold wedgeDensity
  have hsum : cos (D.nu*(z.1+z.2))-cos (π*D.nu) ≠ 0 := sub_ne_zero.mpr h.1.ne
  have hdiff : cos (D.nu*(z.1-z.2))-cos (π*D.nu) ≠ 0 := sub_ne_zero.mpr h.2.ne'
  apply ContinuousAt.continuousWithinAt
  fun_prop

/-- The center of the closed window is a continuity point of the
angular density on the ambient plane. -/
theorem optical_density_center {D : PlanarBlock} (U : OpticalWindows D) :
    ContinuousAt (fun z : ℝ × ℝ => wedgeDensity D.nu z.1 z.2) (D.phi,D.psi) := by
  have hp : D.phi ∈ Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi) :=
    ⟨by linarith [U.phi_pos], by linarith [U.phi_pos]⟩
  have hq : D.psi ∈ Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi) :=
    ⟨by linarith [U.psi_pos], by linarith [U.psi_pos]⟩
  have h := optical_denominators U hp hq
  unfold wedgeDensity
  have hsum : cos (D.nu*(D.phi+D.psi))-cos (π*D.nu) ≠ 0 := sub_ne_zero.mpr h.1.ne
  have hdiff : cos (D.nu*(D.phi-D.psi))-cos (π*D.nu) ≠ 0 := sub_ne_zero.mpr h.2.ne'
  fun_prop

/-- A uniform angular-density bound on the compact strict window. -/
theorem optical_density_bound {D : PlanarBlock} (U : OpticalWindows D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi),
      ∀ q ∈ Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi),
        |wedgeDensity D.nu p q| ≤ M := by
  let W := Icc (D.phi-U.deltaPhi) (D.phi+U.deltaPhi) ×ˢ
    Icc (D.psi-U.deltaPsi) (D.psi+U.deltaPsi)
  have hC : IsCompact W := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (fun z : ℝ × ℝ => |wedgeDensity D.nu z.1 z.2|) W :=
    continuous_abs.comp_continuousOn (optical_density_continuousOn U)
  obtain ⟨a,ha⟩ := (hC.image_of_continuousOn hcont).bddAbove
  refine ⟨max 0 a, le_max_left _ _, fun p hp q hq => ?_⟩
  exact (ha (mem_image_of_mem _ (show (p,q) ∈ W from ⟨hp,hq⟩))).trans (le_max_right _ _)

end HearingTetrahedra.GermFormula.BlockAmplitude
