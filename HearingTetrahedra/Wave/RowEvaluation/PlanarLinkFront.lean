import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkFold

/-!
# The front kernel of a wedge at a face

A planar row runs inside a face of the active wedge, where both azimuths vanish and
`WedgeFrontKernel` does not apply. For an opening below `π / 2` the odd extension across the
face doubles the wedge, the reference azimuths become interior, and the front kernel of the
small wedge at the face has the same formula with both azimuths zero.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The spectral kernel of the double wedge made odd in the middle plane. -/
def oddFaceKernel (β : ℝ) (h : ℝ → ℂ) (x y : Point) : ℂ :=
  spectralKernel (2 * β) h (foldTurn β x) (foldTurn β y) -
    spectralKernel (2 * β) h (foldTurn β x) (foldMirror β y)

/-- The integral for the counting measure is the sum, summable or not. -/
private theorem integral_count_complex (f : ℕ → ℂ) : ∫ n, f n ∂Measure.count = ∑' n, f n := by
  by_cases hf : Integrable f Measure.count
  · rw [integral_countable hf]
    refine tsum_congr fun n => ?_
    simp [Measure.real]
  · rw [integral_undef hf, tsum_eq_zero_of_not_summable]
    exact fun h => hf (integrable_count_iff.mpr h.norm)

/-- **The odd extension.** The kernel of a wedge is the odd kernel of the double wedge. -/
theorem spectralKernel_face {β : ℝ} (hβ : β ∈ Ioo 0 (Real.pi / 2)) {h : ℝ → ℂ}
    (hh : Continuous h) {C : ℝ} (hC : ∀ x, ‖h x‖ ≤ C / (1 + x ^ 2) ^ 5) {x y : Point}
    (hx : x ∈ wedgeSet β) (hy : y ∈ wedgeSet β) :
    spectralKernel β h x y = oddFaceKernel β h x y := by
  have hβ1 : β ∈ Ioo 0 Real.pi := ⟨hβ.1, by linarith [hβ.2, Real.pi_pos]⟩
  have hβ2 : 2 * β ∈ Ioo 0 Real.pi := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  obtain ⟨px, -⟩ := polar_of_wedge hx
  obtain ⟨py, -⟩ := polar_of_wedge hy
  let S : ℝ := max ‖planePart x‖ ‖planePart y‖
  have sx : ‖planePart x‖ ≤ S := le_max_left _ _
  have sy : ‖planePart y‖ ≤ S := le_max_right _ _
  have e1 := (foldTurn_polar hβ hx).1
  have e2 := (foldTurn_polar hβ hy).1
  have e3 := (foldMirror_polar hβ hy).1
  obtain ⟨_, _, h2⟩ := exists_wedge_spectral hβ2 hh hC S
  obtain ⟨_, _, h1⟩ := exists_wedge_spectral hβ1 hh hC S
  obtain ⟨i1, -⟩ := h2 _ (foldTurn_mem hβ hx) _ (foldTurn_mem hβ hy) (e1 ▸ px) (e1 ▸ sx)
    (e2 ▸ py) (e2 ▸ sy)
  obtain ⟨i2, -⟩ := h2 _ (foldTurn_mem hβ hx) _ (foldMirror_mem hβ hy) (e1 ▸ px) (e1 ▸ sx)
    (e3 ▸ py) (e3 ▸ sy)
  obtain ⟨i3, -⟩ := h1 x hx y hy px sx py sy
  rw [oddFaceKernel, spectralKernel, spectralKernel, spectralKernel, ← integral_sub i1 i2]
  have i4 := i1.sub i2
  simp only [Pi.sub_def] at i4
  unfold radialMeasure at i3 i4 ⊢
  rw [integral_prod _ i3, integral_prod _ i4]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [integral_count_complex]
  have hf (j : ℕ) : axialFrequency (ξ, j) = axialFrequency (ξ, 0) := rfl
  let F : ℕ → ℂ := fun j => h (axialFrequency (ξ, j)) *
      (wedgeMode (2 * β) (ξ, j) (foldTurn β x) *
        conj (wedgeMode (2 * β) (ξ, j) (foldTurn β y))) -
    h (axialFrequency (ξ, j)) * (wedgeMode (2 * β) (ξ, j) (foldTurn β x) *
        conj (wedgeMode (2 * β) (ξ, j) (foldMirror β y)))
  have hodd (n : ℕ) : F (2 * n + 1) =
      h (axialFrequency (ξ, n)) * (wedgeMode β (ξ, n) x * conj (wedgeMode β (ξ, n) y)) := by
    have h2 : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = 2⁻¹ := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h3 : ((-1 : ℂ) ^ (n + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    simp only [F]
    rw [wedgeMode_double_turn hβ hx, wedgeMode_double_turn hβ hy,
      wedgeMode_double_mirror hβ hy, hf (2 * n + 1), hf n]
    simp only [map_neg, map_mul, Complex.conj_ofReal]
    push_cast
    linear_combination (2 * h (axialFrequency (ξ, 0)) * wedgeMode β (ξ, n) x *
      conj (wedgeMode β (ξ, n) y)) * ((((-1 : ℂ) ^ (n + 1)) ^ 2) * h2 + (2⁻¹ : ℂ) * h3)
  have heven (n : ℕ) : F (2 * n) = 0 := by
    simp only [F]
    rw [wedgeMode_double_even hβ hy, sub_self]
  have hsupp : Function.support F ⊆ Set.range (fun n : ℕ => 2 * n + 1) := by
    intro j hj
    rcases Nat.even_or_odd' j with ⟨n, rfl | rfl⟩
    · exact absurd (heven n) hj
    · exact ⟨n, rfl⟩
  have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b hab => by
    simp only at hab
    omega
  refine Eq.trans (tsum_congr fun n => (hodd n).symm) ?_
  exact hinj.tsum_eq hsupp

/-- The wedge sum of the double wedge's angular density. -/
theorem angularKernel_double {β s : ℝ} (hβ : β ≠ 0)
    (h1 : RegularAzimuth (Real.pi / (2 * β)) s)
    (h2 : RegularAzimuth (Real.pi / (2 * β)) (s + 2 * β)) :
    angularKernel (Real.pi / (2 * β)) s + angularKernel (Real.pi / (2 * β)) (s + 2 * β) =
      angularKernel (Real.pi / β) s := by
  have hν : Real.pi / β = 2 * (Real.pi / (2 * β)) := by field_simp
  have hπ : Real.pi / (2 * β) * (s + 2 * β) = Real.pi / (2 * β) * s + Real.pi := by
    field_simp
  unfold RegularAzimuth at h1 h2
  rw [hπ, Real.cos_add_pi] at h2
  unfold angularKernel
  rw [hπ, Real.cos_add_pi, hν]
  set ν := Real.pi / (2 * β)
  rw [show Real.pi * (2 * ν) = 2 * (Real.pi * ν) by ring, show 2 * ν * s = 2 * (ν * s) by ring,
    Real.sin_two_mul, Real.cos_two_mul, Real.cos_two_mul]
  set c := Real.cos (ν * s)
  set p := Real.cos (Real.pi * ν)
  have d1 : c - p ≠ 0 := sub_ne_zero.mpr h1
  have d2 : -c - p ≠ 0 := sub_ne_zero.mpr h2
  have d3 : 2 * c ^ 2 - 1 - (2 * p ^ 2 - 1) ≠ 0 := by
    rw [show 2 * c ^ 2 - 1 - (2 * p ^ 2 - 1) = -2 * ((c - p) * (-c - p)) by ring]
    exact mul_ne_zero (by norm_num) (mul_ne_zero d1 d2)
  have hpi := Real.pi_ne_zero
  rw [div_add_div _ _ d1 d2, div_eq_div_iff (mul_ne_zero d1 d2) d3]
  ring

/-- The reversal of the second angular component. -/
def angleFlip : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun d := ![d 0, d 1, -d 2]
  invFun d := ![d 0, d 1, -d 2]
  left_inv d := by
    funext i
    fin_cases i <;> simp
  right_inv d := by
    funext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop

/-- The reversal preserves the volume. -/
theorem measurePreserving_angleFlip : MeasurePreserving angleFlip := by
  have h := volume_preserving_pi (α' := fun _ : Fin 3 => ℝ) (β' := fun _ : Fin 3 => ℝ)
    (f := fun i t => if i = 2 then -t else t) (fun i => by
      by_cases hi : i = 2
      · simp only [hi, if_true]
        exact Measure.measurePreserving_neg volume
      · simp only [hi, if_false]
        exact MeasurePreserving.id volume)
  have e : (angleFlip : (Fin 3 → ℝ) → Fin 3 → ℝ) =
      fun a i => if i = 2 then -a i else a i := by
    funext d i
    fin_cases i <;> simp [angleFlip]
  rwa [e]

/-- The reversal is an isometry about a centre with no angular components. -/
theorem angleFlip_mem_ball {s ε : ℝ} {d : Fin 3 → ℝ} (h : angleFlip d ∈ Metric.ball ![s, 0, 0] ε) :
    d ∈ Metric.ball (![s, 0, 0] : Fin 3 → ℝ) ε := by
  have hε : 0 < ε := Metric.pos_of_mem_ball h
  rw [Metric.mem_ball, dist_pi_lt_iff hε] at h ⊢
  intro i
  have hi := h i
  fin_cases i <;> simpa [angleFlip, Real.dist_eq] using hi

/-- The azimuth is the reference azimuth plus the azimuth about zero. -/
private theorem rayAzimuth_shift (ψ η g : ℝ) : rayAzimuth ψ η g = ψ + rayAzimuth 0 η g := by
  simp [rayAzimuth]

/-- The azimuth about zero is odd in the angular component. -/
private theorem rayAzimuth_odd (η g : ℝ) : rayAzimuth 0 η (-g) = -rayAzimuth 0 η g := by
  have h : radialCosine η (-g) = radialCosine η g := by
    rw [radialCosine, radialCosine, neg_sq]
  rw [rayAzimuth, rayAzimuth, h, neg_div, Real.arctan_neg, zero_add, zero_add]

/-- The difference of the two densities of the double wedge is the density of the wedge. -/
theorem frontDensity_face {β : ℝ} (hβ : β ≠ 0) {d : Fin 3 → ℝ}
    (h1 : d ∈ frontRegion (Real.pi / (2 * β)) β β)
    (h2 : angleFlip d ∈ frontRegion (Real.pi / (2 * β)) β β) :
    frontDensity (Real.pi / (2 * β)) β β d -
        frontDensity (Real.pi / (2 * β)) β β (angleFlip d) =
      frontDensity (Real.pi / β) 0 0 d := by
  obtain ⟨-, -, m1, p1⟩ := h1
  obtain ⟨-, -, m2, p2⟩ := h2
  have f0 : angleFlip d 0 = d 0 := rfl
  have f1 : angleFlip d 1 = d 1 := rfl
  have f2 : angleFlip d 2 = -d 2 := rfl
  rw [f0, f1, f2] at m2 p2
  simp only [frontDensity, f0, f1, f2]
  simp only [rayAzimuth_shift β, rayAzimuth_odd] at m1 p1 m2 p2 ⊢
  set a := rayAzimuth 0 (d 0) (d 1)
  set b := rayAzimuth 0 (d 0) (d 2)
  rw [show β + a - (β + b) = a - b by ring, show β + a + (β + b) = a + b + 2 * β by ring,
    show β + a - (β + -b) = a + b by ring, show β + a + (β + -b) = a - b + 2 * β by ring]
  rw [show β + a - (β + b) = a - b by ring] at m1
  rw [show β + a + (β + b) = a + b + 2 * β by ring] at p1
  rw [show β + a - (β + -b) = a + b by ring] at m2
  rw [show β + a + (β + -b) = a - b + 2 * β by ring] at p2
  rw [← angularKernel_double hβ m1 p2, ← angularKernel_double hβ m2 p1]
  ring

/-- The phase of two turned points at the middle azimuth. -/
theorem frontPhase_foldTurn (β : ℝ) (x y : Point) (d : Fin 3 → ℝ) :
    frontPhase β β (foldTurn β x) (foldTurn β y) d = frontPhase 0 0 x y d := by
  have h := Real.sin_sq_add_cos_sq β
  have e (z : Point) : radialPart β (foldTurn β z) = z 0 ∧ angularPart β (foldTurn β z) = z 1 := by
    constructor <;> simp [radialPart, angularPart, foldTurn]
    · linear_combination (z 0) * h
    · linear_combination (z 1) * h
  have e0 (z : Point) : radialPart 0 z = z 0 ∧ angularPart 0 z = z 1 := by
    simp [radialPart, angularPart]
  unfold frontPhase
  rw [(e x).1, (e x).2, (e y).1, (e y).2, (e0 x).1, (e0 x).2, (e0 y).1, (e0 y).2,
    foldTurn_axial, foldTurn_axial]

/-- The phase with a mirrored second point and reversed second component. -/
theorem frontPhase_foldMirror (β : ℝ) (x y : Point) (d : Fin 3 → ℝ) :
    frontPhase β β (foldTurn β x) (foldMirror β y) (angleFlip d) = frontPhase 0 0 x y d := by
  rw [← frontPhase_foldTurn β x y d]
  have f0 : angleFlip d 0 = d 0 := rfl
  have f1 : angleFlip d 1 = d 1 := rfl
  have f2 : angleFlip d 2 = -d 2 := rfl
  have h := Real.sin_sq_add_cos_sq β
  have e1 : radialPart β (foldMirror β y) = radialPart β (foldTurn β y) := by
    simp [radialPart, foldMirror, foldTurn]
    linear_combination (0 : ℝ) * h
  have e2 : angularPart β (foldMirror β y) = -angularPart β (foldTurn β y) := by
    simp [angularPart, foldMirror, foldTurn]
    ring
  have e3 : radialCosine (d 0) (-d 2) = radialCosine (d 0) (d 2) := by
    rw [radialCosine, radialCosine, neg_sq]
  unfold frontPhase
  rw [f0, f1, f2, e1, e2, e3, foldMirror_axial]
  simp only [foldTurn_axial]
  ring

/-- The integrand of a front kernel with compactly supported regular cutoff is integrable. -/
private theorem integrable_frontPiece {ν ψ φ : ℝ} {b : (Fin 3 → ℝ) → ℝ} (hb : Continuous b)
    (hc : HasCompactSupport b) (hs : tsupport b ⊆ frontRegion ν ψ φ) (K : ℝ) (x y : Point) :
    Integrable (frontPiece ν ψ φ b K x y) :=
  (continuous_frontPiece hb hs K x y).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hc.isCompact fun _ hd => frontPiece_eq_zero K x y hd)

/-- The difference of the two front kernels of the double wedge is the front kernel of the
wedge at the face. -/
theorem frontKernel_face {β : ℝ} (hβ : β ≠ 0) {b : (Fin 3 → ℝ) → ℝ} (hb : Continuous b)
    (hc : HasCompactSupport b) (hs : tsupport b ⊆ frontRegion (Real.pi / (2 * β)) β β)
    (hs' : tsupport (b ∘ angleFlip) ⊆ frontRegion (Real.pi / (2 * β)) β β) (K : ℝ)
    (x y : Point) :
    frontKernel (Real.pi / (2 * β)) β β b K (foldTurn β x) (foldTurn β y) -
        frontKernel (Real.pi / (2 * β)) β β (b ∘ angleFlip) K (foldTurn β x) (foldMirror β y) =
      frontKernel (Real.pi / β) 0 0 b K x y := by
  have hb' : Continuous (b ∘ angleFlip) := hb.comp angleFlip.continuous
  have hc' : HasCompactSupport (b ∘ angleFlip) := hc.comp_homeomorph angleFlip
  have i1 := integrable_frontPiece hb hc hs K (foldTurn β x) (foldTurn β y)
  have i2 := integrable_frontPiece hb' hc' hs' K (foldTurn β x) (foldMirror β y)
  have i3 := measurePreserving_angleFlip.integrable_comp_of_integrable i2
  have e := measurePreserving_angleFlip.integral_comp angleFlip.measurableEmbedding
    (frontPiece (Real.pi / (2 * β)) β β (b ∘ angleFlip) K (foldTurn β x) (foldMirror β y))
  unfold frontKernel
  rw [← mul_sub]
  congr 1
  change (∫ d, frontPiece (Real.pi / (2 * β)) β β b K (foldTurn β x) (foldTurn β y) d) -
      (∫ d, frontPiece (Real.pi / (2 * β)) β β (b ∘ angleFlip) K (foldTurn β x)
        (foldMirror β y) d) = ∫ d, wave K (frontPhase 0 0 x y d) *
      (Complex.I * ((b d * frontDensity (Real.pi / β) 0 0 d /
        (radialCosine (d 0) (d 1) * radialCosine (d 0) (d 2)) : ℝ) : ℂ))
  rw [← e]
  refine (integral_sub i1 i3).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  have f0 : angleFlip d 0 = d 0 := rfl
  have f1 : angleFlip d 1 = d 1 := rfl
  have f2 : angleFlip d 2 = -d 2 := rfl
  have e3 : radialCosine (d 0) (-d 2) = radialCosine (d 0) (d 2) := by
    rw [radialCosine, radialCosine, neg_sq]
  have eb : (b ∘ angleFlip) (angleFlip d) = b d := by
    rw [comp_apply]
    exact congrArg b (angleFlip.symm_apply_apply d)
  change frontPiece _ β β b K _ _ d -
    frontPiece _ β β (b ∘ angleFlip) K _ _ (angleFlip d) = _
  unfold frontPiece
  rw [frontPhase_foldTurn, frontPhase_foldMirror, eb, f0, f1, f2, e3]
  by_cases hd : b d = 0
  · simp [hd]
  have h1 : d ∈ frontRegion (Real.pi / (2 * β)) β β := hs (subset_tsupport b hd)
  have h2 : angleFlip d ∈ frontRegion (Real.pi / (2 * β)) β β :=
    hs' (subset_tsupport _ (show (b ∘ angleFlip) (angleFlip d) ≠ 0 by rwa [eb]))
  beta_reduce
  rw [← frontDensity_face hβ h1 h2]
  push_cast
  ring

end HearingTetrahedra.Wave.RowEvaluation
