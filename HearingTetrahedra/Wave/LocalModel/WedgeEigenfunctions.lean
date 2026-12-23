import HearingTetrahedra.Wave.LocalModel.EigenfunctionFamilies
import HearingTetrahedra.Wave.LocalModel.SeparatedModes
import HearingTetrahedra.Wave.LocalModel.WedgeGeometry

/-!
# The Bessel modes are generalized eigenfunctions of wedges

For opening `β < π` the angular orders `(j + 1) π / β` exceed one, so the normalized Bessel
modes of the wedge, and of the wedge cut by the plane orthogonal to its edge, are continuous
functions vanishing on the boundary, have bounded gradient near the edge, and solve the
eigenvalue equation with frequency `(ρ² + ζ²)^(1/2)`.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.WedgeFront

namespace HearingTetrahedra.Wave.LocalModel

open PeriodicTrace

/-- On the closure of a wedge the angle lies in the closed interval, away from the edge. -/
theorem arg_of_mem_closure {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {x : Point}
    (hx : x ∈ closure (wedgeSet β)) : planePart x = 0 ∨ (planePart x).arg ∈ Icc 0 β := by
  have hs : Continuous (sideForm β) := by
    unfold sideForm
    fun_prop
  have h1 : 0 ≤ (planePart x).im :=
    closure_minimal (fun y hy => ((arg_mem_Ioo_iff hβ.1 hβ.2.le _).mp hy).1.le)
      (isClosed_le continuous_const (Complex.continuous_im.comp continuous_plane)) hx
  have h2 : sideForm β (planePart x) ≤ 0 :=
    closure_minimal (fun y hy => ((arg_mem_Ioo_iff hβ.1 hβ.2.le _).mp hy).2.le)
      (isClosed_le (hs.comp continuous_plane) continuous_const) hx
  rcases eq_or_ne (planePart x) 0 with hz | hz
  · exact Or.inl hz
  · refine Or.inr ⟨Complex.arg_nonneg_iff.mpr h1, ?_⟩
    by_contra h
    rw [sideForm_eq] at h2
    have h3 := Real.sin_pos_of_pos_of_lt_pi (x := (planePart x).arg - β)
      (by linarith [not_le.mp h]) (by linarith [Complex.arg_le_pi (planePart x), hβ.1])
    exact absurd h2 (not_le.mpr (mul_pos (norm_pos_iff.mpr hz) h3))

/-- The closure of a wedge avoids the cut of the power functions, away from the edge. -/
theorem slit_of_mem_closure {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {x : Point}
    (hx : x ∈ closure (wedgeSet β)) : planeMap x = 0 ∨ planeMap x ∈ Complex.slitPlane := by
  rw [planeMap_apply]
  rcases arg_of_mem_closure hβ hx with h | h
  · exact Or.inl h
  · rcases eq_or_ne (planePart x) 0 with hz | hz
    · exact Or.inl hz
    · exact Or.inr (Complex.mem_slitPlane_iff_arg.mpr ⟨(h.2.trans_lt hβ.2).ne, hz⟩)

/-- The angular orders of a wedge. -/
def angularOrder (β : ℝ) (j : ℕ) : ℝ := ((j : ℝ) + 1) * (Real.pi / β)

/-- The angular orders of a wedge of opening less than `π` exceed one. -/
theorem one_le_angularOrder {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) (j : ℕ) : 1 ≤ angularOrder β j := by
  have h1 : 1 ≤ Real.pi / β := (one_le_div hβ.1).mpr hβ.2.le
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left j.cast_nonneg) h1

variable {β κ ζ : ℝ} {j : ℕ} {b b' : ℝ → ℂ}

/-- Separated solutions vanish at the boundary of the wedge. -/
theorem separated_wall (hβ : β ∈ Ioo 0 Real.pi) {x : Point} (hx : x ∈ closure (wedgeSet β))
    (hx' : x ∉ wedgeSet β) : separated (angularOrder β j) κ b x = 0 := by
  have hν : 0 < angularOrder β j := one_pos.trans_le (one_le_angularOrder hβ j)
  have h1 : ((planeMap x) ^ ((angularOrder β j : ℝ) : ℂ)).im = 0 := by
    rw [Complex.cpow_ofReal_im, planeMap_apply]
    rcases arg_of_mem_closure hβ hx with h | h
    · rw [h, norm_zero, Real.zero_rpow hν.ne', zero_mul]
    · have h2 : (planePart x).arg = 0 ∨ (planePart x).arg = β := by
        by_contra h3
        rw [not_or] at h3
        exact hx' ⟨lt_of_le_of_ne h.1 (Ne.symm h3.1), lt_of_le_of_ne h.2 h3.2⟩
      rcases h2 with h2 | h2
      · rw [h2, zero_mul, Real.sin_zero, mul_zero]
      · have h3 : β * angularOrder β j = ((j + 1 : ℕ) : ℝ) * Real.pi := by
          have := hβ.1.ne'
          rw [angularOrder]
          push_cast
          field_simp
        rw [h2, h3, Real.sin_nat_mul_pi, mul_zero]
  rw [separated, planarFactor, h1, zero_mul, Complex.ofReal_zero, zero_mul]

/-- Separated solutions are continuous on the closure of the wedge. -/
theorem continuousAt_separated (hβ : β ∈ Ioo 0 Real.pi) (hκ : 0 ≤ κ) (hb : IsAxialFactor ζ b b')
    {x : Point} (hx : x ∈ closure (wedgeSet β)) :
    ContinuousAt (separated (angularOrder β j) κ b) x := by
  have hν : 0 < angularOrder β j := one_pos.trans_le (one_le_angularOrder hβ j)
  rcases slit_of_mem_closure hβ hx with h | h
  · obtain ⟨K, hK, hbK⟩ := hb.bounded
    have h0 : separated (angularOrder β j) κ b x = 0 := by
      rw [separated, planarFactor, h, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hν.ne'),
        Complex.zero_im, zero_mul, Complex.ofReal_zero, zero_mul]
    rw [ContinuousAt, h0]
    apply squeeze_zero_norm (a := fun y => ‖planeMap y‖ ^ angularOrder β j *
      |besselProfile (angularOrder β j) 0| * K)
    · intro y
      rw [separated, norm_mul, Complex.norm_real, planarFactor, Real.norm_eq_abs, abs_mul]
      have h1 : |((planeMap y) ^ ((angularOrder β j : ℝ) : ℂ)).im| ≤
          ‖planeMap y‖ ^ angularOrder β j := by
        rw [← Complex.norm_cpow_real]
        exact Complex.abs_im_le_norm _
      have h2 := abs_besselProfile_le hν.le (t := κ * ‖planeMap y‖ ^ 2) (by positivity)
      have h3 := (hbK (axisMap y)).1
      gcongr
    · have h1 : Continuous fun y : Point => ‖planeMap y‖ ^ angularOrder β j *
          |besselProfile (angularOrder β j) 0| * K :=
        ((planeMap.continuous.norm.rpow_const fun _ => Or.inr hν.le).mul
          continuous_const).mul continuous_const
      have h2 := h1.tendsto x
      rwa [h, norm_zero, Real.zero_rpow hν.ne', zero_mul, zero_mul] at h2
  · exact (contDiffAt_separated hν.le hb.smooth h).continuousAt

/-- A separated solution cut to an open part `U` of the wedge is a generalized eigenfunction
if it vanishes at the boundary of `U`. -/
theorem isEigenfunction_separated (hβ : β ∈ Ioo 0 Real.pi) (hκ : 0 ≤ κ)
    (hb : IsAxialFactor ζ b b') {U : Opens Point} (hU : (U : Set Point) ⊆ wedgeSet β)
    (hwall : ∀ x ∈ closure (U : Set Point), x ∉ (U : Set Point) →
      separated (angularOrder β j) κ b x = 0) {τ : ℝ} (hτ : τ ^ 2 = 4 * κ + ζ ^ 2) :
    IsEigenfunction U τ ((U : Set Point).indicator (separated (angularOrder β j) κ b)) := by
  set ν := angularOrder β j with hνdef
  have hν1 : 1 ≤ ν := one_le_angularOrder hβ j
  have hν : 0 ≤ ν := zero_le_one.trans hν1
  have hslit (x : Point) (hx : x ∈ (U : Set Point)) : planeMap x ∈ Complex.slitPlane := by
    rcases slit_of_mem_closure hβ (subset_closure (hU hx)) with h | h
    · exfalso
      have h1 : (planePart x).arg ∈ Ioo 0 β := hU hx
      rw [← planeMap_apply, h, Complex.arg_zero] at h1
      exact lt_irrefl _ h1.1
    · exact h
  have hnear (x : Point) (hx : x ∈ (U : Set Point)) :
      (U : Set Point).indicator (separated ν κ b) =ᶠ[𝓝 x] separated ν κ b := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  refine ⟨?_, fun x hx => indicator_of_notMem hx _, ?_, fun x hx => ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ closure (U : Set Point)
    · have h1 : ContinuousAt (separated ν κ b) x :=
        continuousAt_separated hβ hκ hb (closure_mono hU hx)
      by_cases hxU : x ∈ (U : Set Point)
      · exact h1.congr (hnear x hxU).symm
      · have h2 := h1.tendsto
        rw [hwall x hx hxU] at h2
        rw [ContinuousAt, indicator_of_notMem hxU]
        exact squeeze_zero_norm (fun y => norm_indicator_le_norm_self _ y)
          (tendsto_zero_iff_norm_tendsto_zero.mp h2)
    · refine (continuousAt_const : ContinuousAt (fun _ : Point => (0 : ℂ)) x).congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact (indicator_of_notMem (fun h => hy (subset_closure h)) _).symm
  · exact ContDiffOn.congr (fun x hx => (contDiffAt_separated hν hb.smooth
      (hslit x hx)).contDiffWithinAt) fun x hx => indicator_of_mem hx _
  · have h1 (i : Fin 3) : fderiv ℝ (fun y => fderiv ℝ ((U : Set Point).indicator
        (separated ν κ b)) y (frame i)) x (frame i) =
          fderiv ℝ (fun y => fderiv ℝ (separated ν κ b) y (frame i)) x (frame i) := by
      have h2 : (fun y => fderiv ℝ ((U : Set Point).indicator (separated ν κ b)) y (frame i))
          =ᶠ[𝓝 x] fun y => fderiv ℝ (separated ν κ b) y (frame i) := by
        filter_upwards [(hnear x hx).fderiv (𝕜 := ℝ)] with y hy
        rw [hy]
      rw [h2.fderiv_eq]
    simp only [h1]
    rw [laplacian_separated hν hb (hslit x hx), ← hτ, indicator_of_mem hx, Complex.ofReal_pow]
  · obtain ⟨C, N, hC, h1, h2⟩ := growth_separated hν1 hκ hb
    refine ⟨C, N, hC, fun x => (norm_indicator_le_norm_self _ x).trans (h1 x), fun x hx => ?_⟩
    rw [(hnear x hx).fderiv_eq]
    exact h2 x (hslit x hx)

/-- The angular and radial factor of a wedge mode is a separated solution. -/
theorem wedgeFactor_eq (hβ : β ∈ Ioo 0 Real.pi) (a : ModeIndex) (x : Point) :
    wedgeFactor β a x = Real.sqrt (2 / β) * (|a.1 0| / 2) ^ angularOrder β a.2 *
      planarFactor (angularOrder β a.2) (a.1 0 ^ 2 / 4) (planeMap x) := by
  have hν : 0 < angularOrder β a.2 := one_pos.trans_le (one_le_angularOrder hβ a.2)
  have h1 : (|a.1 0| * ‖planePart x‖ / 2) ^ 2 = a.1 0 ^ 2 / 4 * ‖planePart x‖ ^ 2 := by
    rw [div_pow, mul_pow, sq_abs]
    ring
  have h2 : (|a.1 0| * ‖planePart x‖ / 2) ^ angularOrder β a.2 =
      (|a.1 0| / 2) ^ angularOrder β a.2 * ‖planePart x‖ ^ angularOrder β a.2 := by
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    congr 1
    ring
  rw [wedgeFactor, planarFactor, Complex.cpow_ofReal_im, planeMap_apply]
  change Real.sqrt (2 / β) * besselJ (angularOrder β a.2) _ *
    Real.sin (angularOrder β a.2 * _) = _
  rw [besselJ_eq_profile hν (by positivity), h1, h2, mul_comm (Complex.arg _)]
  ring

private theorem isAxialFactor_exp (C : ℂ) (ζ : ℝ) :
    IsAxialFactor ζ (fun t => C * Complex.exp (Complex.I * ((ζ * t : ℝ) : ℂ)))
      fun t => C * (Complex.exp (Complex.I * ((ζ * t : ℝ) : ℂ)) * (Complex.I * (ζ : ℂ))) := by
  have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((ζ * t : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((ζ * t : ℝ) : ℂ)) * (Complex.I * (ζ : ℂ))) t := by
    have h2 : HasDerivAt (fun t : ℝ => ζ * t) ζ t := by
      have h3 := (hasDerivAt_id t).const_mul ζ
      rwa [mul_one] at h3
    exact (h2.ofReal_comp.const_mul Complex.I).cexp
  have hn (t : ℝ) : ‖Complex.exp (Complex.I * ((ζ * t : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  refine ⟨fun t => (h1 t).const_mul C, fun t => ?_, ?_, ‖C‖ * (1 + |ζ|), by positivity,
    fun t => ⟨?_, ?_⟩⟩
  · refine (((h1 t).mul_const (Complex.I * (ζ : ℂ))).const_mul C).congr_deriv ?_
    linear_combination (C * Complex.exp (Complex.I * ((ζ * t : ℝ) : ℂ)) * (ζ : ℂ) ^ 2) *
      Complex.I_mul_I
  · exact contDiff_const.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id))).cexp
  · rw [norm_mul, hn, mul_one]
    exact le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))
  · rw [norm_mul, norm_mul, hn, one_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)

private theorem isAxialFactor_sin (C ζ : ℝ) :
    IsAxialFactor ζ (fun t => ((C * Real.sin (ζ * t) : ℝ) : ℂ))
      fun t => ((C * (Real.cos (ζ * t) * ζ) : ℝ) : ℂ) := by
  have h2 (t : ℝ) : HasDerivAt (fun t : ℝ => ζ * t) ζ t := by
    have h3 := (hasDerivAt_id t).const_mul ζ
    rwa [mul_one] at h3
  refine ⟨fun t => ((h2 t).sin.const_mul C).ofReal_comp, fun t => ?_, ?_, |C| * (1 + |ζ|),
    by positivity, fun t => ⟨?_, ?_⟩⟩
  · refine (((h2 t).cos.mul_const ζ).const_mul C).ofReal_comp.congr_deriv ?_
    push_cast
    ring
  · exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((Real.abs_sin_le_one _).trans
      (le_add_of_nonneg_right (abs_nonneg _))) (abs_nonneg _)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (le_add_of_nonneg_left zero_le_one)

private theorem frequency_sq (a : ModeIndex) :
    axialFrequency a ^ 2 = 4 * (a.1 0 ^ 2 / 4) + a.1 1 ^ 2 := by
  rw [axialFrequency, Real.sq_sqrt (by positivity)]
  ring

/-- The modes of a wedge are generalized eigenfunctions. -/
theorem isEigenfunction_wedgeMode (hβ : β ∈ Ioo 0 Real.pi) {U : Opens Point}
    (hU : (U : Set Point) = wedgeSet β) (a : ModeIndex) :
    IsEigenfunction U (axialFrequency a) (wedgeMode β a) := by
  let C : ℂ := ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    ((Real.sqrt (2 / β) * (|a.1 0| / 2) ^ angularOrder β a.2 : ℝ) : ℂ)
  have h1 := isEigenfunction_separated (j := a.2) hβ (by positivity : 0 ≤ a.1 0 ^ 2 / 4)
    (isAxialFactor_exp C (a.1 1)) hU.subset
    (fun x hx hx' => separated_wall hβ (hU ▸ hx) (hU ▸ hx')) (frequency_sq a)
  have h2 : wedgeMode β a = (U : Set Point).indicator (separated (angularOrder β a.2)
      (a.1 0 ^ 2 / 4) fun t => C * Complex.exp (Complex.I * ((a.1 1 * t : ℝ) : ℂ))) := by
    rw [wedgeMode, hU]
    congr 1
    funext x
    have h3 : axisMap x = x 2 := rfl
    rw [wedgeFactor_eq hβ, separated, h3]
    simp only [C]
    push_cast
    ring
  rw [h2]
  exact h1

/-- The modes of a wedge cut by the plane orthogonal to its edge are generalized
eigenfunctions. -/
theorem isEigenfunction_edgeProductMode (hβ : β ∈ Ioo 0 Real.pi) {U : Opens Point}
    (hU : (U : Set Point) = edgeProductSet β) (a : ModeIndex) :
    IsEigenfunction U (axialFrequency a) (edgeProductMode β a) := by
  let C : ℝ := Real.sqrt (2 / Real.pi) *
    (Real.sqrt (2 / β) * (|a.1 0| / 2) ^ angularOrder β a.2)
  have hsub : (U : Set Point) ⊆ wedgeSet β := hU.subset.trans inter_subset_left
  have hwall (x : Point) (hx : x ∈ closure (U : Set Point)) (hx' : x ∉ (U : Set Point)) :
      separated (angularOrder β a.2) (a.1 0 ^ 2 / 4)
        (fun t => ((C * Real.sin (a.1 1 * t) : ℝ) : ℂ)) x = 0 := by
    by_cases hxW : x ∈ wedgeSet β
    · have h1 : 0 ≤ x 2 := by
        have h2 : (U : Set Point) ⊆ {y | 0 ≤ y 2} := fun y hy => by
          have h5 : 0 < y 2 := (hU.subset hy).2
          exact h5.le
        exact closure_minimal h2 (isClosed_le continuous_const (by fun_prop)) hx
      have h3 : ¬ 0 < x 2 := fun h => hx' (hU.symm.subset ⟨hxW, h⟩)
      have h4 : axisMap x = 0 := le_antisymm (not_lt.mp h3) h1
      rw [separated, h4, mul_zero, Real.sin_zero, mul_zero, Complex.ofReal_zero, mul_zero]
    · exact separated_wall hβ (closure_mono hsub hx) hxW
  have h1 := isEigenfunction_separated (j := a.2) hβ (by positivity : 0 ≤ a.1 0 ^ 2 / 4)
    (isAxialFactor_sin C (a.1 1)) hsub hwall (frequency_sq a)
  have h2 : edgeProductMode β a = (U : Set Point).indicator (separated (angularOrder β a.2)
      (a.1 0 ^ 2 / 4) fun t => ((C * Real.sin (a.1 1 * t) : ℝ) : ℂ)) := by
    rw [edgeProductMode, hU]
    congr 1
    funext x
    have h3 : axisMap x = x 2 := rfl
    rw [wedgeFactor_eq hβ, separated, h3]
    simp only [C]
    push_cast
    ring
  rw [h2]
  exact h1

end HearingTetrahedra.Wave.LocalModel
