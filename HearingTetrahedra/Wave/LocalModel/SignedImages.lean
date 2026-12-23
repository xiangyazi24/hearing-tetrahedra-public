import HearingTetrahedra.Wave.LocalModel.FreeRepresentation
import HearingTetrahedra.Wave.LocalModel.Placement
import HearingTetrahedra.Wave.LocalModel.Restriction

/-!
# Signed images represent the Dirichlet form of a chamber

Let a finite group of linear isometries with signs have the open chamber `U`: almost every point
is moved into `U` by exactly one element, and every other point of the closure of `U` is fixed
by an element of sign `-1`. Then the normalized signed sums of plane waves represent the
Dirichlet form of `U`. The resolvent of an odd smooth function is odd, hence vanishes on the
walls, and its restriction to the chamber is the solution there.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff Distributions InnerProductSpace ComplexConjugate SchwartzMap
  Laplacian
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

open PeriodicTrace

variable (I : ImageGroup)

/-- The sign of an element as a complex number. -/
def signOf (g : I.Element) : ℂ := (((I.sign g : ℤˣ) : ℤ) : ℂ)

private theorem signOf_mul (g h : I.Element) : signOf I (g * h) = signOf I g * signOf I h := by
  simp [signOf]

private theorem signOf_sq (g : I.Element) : signOf I g * signOf I g = 1 := by
  rcases Int.units_eq_one_or (I.sign g) with h | h <;> simp [signOf, h]

private theorem signOf_inv (g : I.Element) : signOf I g⁻¹ = signOf I g := by
  rw [signOf, map_inv, Int.units_inv_eq_self]
  rfl

private theorem conj_signOf (g : I.Element) : conj (signOf I g) = signOf I g := by
  simp [signOf]

/-- Composition with an element of the group. -/
def groupMove (g : I.Element) : Ambient ℂ →ₗᵢ[ℂ] Ambient ℂ :=
  moved (I.action g).toAffineIsometryEquiv ℂ

private theorem coeFn_groupMove (g : I.Element) (u : Ambient ℂ) :
    groupMove I g u =ᵐ[volume] fun x => u (I.action g x) :=
  coeFn_moved _ u

private theorem ae_action (g : I.Element) {p : Point → Prop} (h : ∀ᵐ x, p x) :
    ∀ᵐ x, p (I.action g x) :=
  (I.action g).measurePreserving.quasiMeasurePreserving.ae h

private theorem groupMove_mul (g h : I.Element) (u : Ambient ℂ) :
    groupMove I g (groupMove I h u) = groupMove I (h * g) u := by
  apply Lp.ext
  filter_upwards [coeFn_groupMove I g (groupMove I h u),
    ae_action I g (coeFn_groupMove I h u), coeFn_groupMove I (h * g) u] with x h1 h2 h3
  rw [h1, h2, h3, map_mul]
  rfl

private theorem groupMove_one (u : Ambient ℂ) : groupMove I 1 u = u := by
  apply Lp.ext
  filter_upwards [coeFn_groupMove I 1 u] with x h1
  rw [h1, map_one]
  rfl

private theorem inner_groupMove (g : I.Element) (u v : Ambient ℂ) :
    ⟪groupMove I g u, v⟫_ℂ = ⟪u, groupMove I g⁻¹ v⟫_ℂ := by
  rw [← (groupMove I g).inner_map_map u, groupMove_mul, inv_mul_cancel, groupMove_one]

/-- The signed sum over the group. -/
def signedSum : Ambient ℂ →L[ℂ] Ambient ℂ :=
  ∑ g, signOf I g • (groupMove I g).toContinuousLinearMap

private theorem signedSum_apply (u : Ambient ℂ) :
    signedSum I u = ∑ g, signOf I g • groupMove I g u := by
  simp [signedSum]

private theorem coeFn_signedSum (u : Ambient ℂ) :
    signedSum I u =ᵐ[volume] fun x => ∑ g, signOf I g * u (I.action g x) := by
  have h1 : ∀ᵐ x, ∀ g, (signOf I g • groupMove I g u : Ambient ℂ) x =
      signOf I g * u (I.action g x) := by
    refine ae_all_iff.mpr fun g => ?_
    filter_upwards [Lp.coeFn_smul (signOf I g) (groupMove I g u), coeFn_groupMove I g u]
      with x h2 h3
    rw [h2, Pi.smul_apply, h3, smul_eq_mul]
  rw [signedSum_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun g => signOf I g • groupMove I g u, h1]
    with x h2 h3
  rw [h2]
  exact Finset.sum_congr rfl fun g _ => h3 g

/-- The signed sum is odd. -/
private theorem groupMove_signedSum (h : I.Element) (u : Ambient ℂ) :
    groupMove I h (signedSum I u) = signOf I h • signedSum I u := by
  rw [signedSum_apply, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  rw [map_smul, groupMove_mul, Equiv.coe_mulRight, signOf_mul, smul_smul]
  congr 1
  rw [mul_left_comm, signOf_sq, mul_one]

private theorem inner_signedSum (u v : Ambient ℂ) :
    ⟪signedSum I u, v⟫_ℂ = ⟪u, signedSum I v⟫_ℂ := by
  rw [signedSum_apply, signedSum_apply, sum_inner, inner_sum]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun g => ?_
  rw [inner_smul_left, inner_groupMove, inner_smul_right, conj_signOf, Equiv.inv_apply,
    signOf_inv]

/-- The geometric conditions on the chamber of a signed group: the chamber is the open set
`U`, it is a fundamental domain up to a null set, and its walls are mirrors. -/
structure IsChamber (U : Opens Point) : Prop where
  /-- The chamber is the open set `U`. -/
  chamber : I.chamber = U
  /-- Almost every point is moved into the chamber by exactly one element. -/
  unique_image : ∀ᵐ x, ∃ g₀, ∀ g, I.action g x ∈ (U : Set Point) ↔ g = g₀
  /-- The other points of the closure are fixed by an element of sign `-1`. -/
  mirror : ∀ x ∈ closure (U : Set Point), x ∉ (U : Set Point) →
    ∃ g, I.sign g = -1 ∧ I.action g x = x

variable {I} {U : Opens Point}

/-- The restriction to the chamber. -/
private abbrev chamberCut' (U : Opens Point) : Ambient ℂ →L[ℂ] Ambient ℂ :=
  cut U U.isOpen.measurableSet

/-- The odd extension of the restriction of an odd function is the function. -/
private theorem signedSum_cut (h : IsChamber I U) {u : Ambient ℂ}
    (hu : ∀ g, groupMove I g u = signOf I g • u) : signedSum I (chamberCut' U u) = u := by
  have h1 : ∀ᵐ x, ∀ g, chamberCut' U u (I.action g x) =
      (U : Set Point).indicator u (I.action g x) :=
    ae_all_iff.mpr fun g => ae_action I g (coeFn_cut _ _ u)
  have h2 : ∀ᵐ x, ∀ g, u (I.action g x) = signOf I g * u x := by
    refine ae_all_iff.mpr fun g => ?_
    filter_upwards [coeFn_groupMove I g u, Lp.coeFn_smul (signOf I g) u] with x h3 h4
    rw [← h3, hu g, h4, Pi.smul_apply, smul_eq_mul]
  apply Lp.ext
  filter_upwards [coeFn_signedSum I (chamberCut' U u), h1, h2, h.unique_image]
    with x h3 h4 h5 ⟨g₀, h6⟩
  rw [h3, Finset.sum_eq_single g₀]
  · rw [h4, indicator_of_mem ((h6 g₀).mpr rfl), h5, ← mul_assoc, signOf_sq, one_mul]
  · intro g _ hg
    rw [h4, indicator_of_notMem fun hx => hg ((h6 g).mp hx), mul_zero]
  · exact fun hx => (hx (Finset.mem_univ g₀)).elim

/-- The restriction of the odd extension of a function on the chamber. -/
private theorem cut_signedSum_cut (h : IsChamber I U) (u : Ambient ℂ) :
    chamberCut' U (signedSum I (chamberCut' U u)) = chamberCut' U u := by
  have h1 : ∀ᵐ x, ∀ g, chamberCut' U u (I.action g x) =
      (U : Set Point).indicator u (I.action g x) :=
    ae_all_iff.mpr fun g => ae_action I g (coeFn_cut _ _ u)
  apply Lp.ext
  filter_upwards [coeFn_cut _ U.isOpen.measurableSet (signedSum I (chamberCut' U u)),
    coeFn_cut _ U.isOpen.measurableSet u, coeFn_signedSum I (chamberCut' U u), h1,
    h.unique_image] with x h2 h3 h4 h5 ⟨g₀, h6⟩
  rw [h2, h3]
  by_cases hx : x ∈ (U : Set Point)
  · have hone : I.action 1 x = x := by
      rw [map_one]
      rfl
    have h7 : 1 = g₀ := (h6 1).mp (hone.symm ▸ hx)
    rw [indicator_of_mem hx, indicator_of_mem hx, h4, Finset.sum_eq_single 1]
    · rw [h5, hone, indicator_of_mem hx]
      simp [signOf]
    · intro g _ hg
      rw [h5, indicator_of_notMem fun hx => hg (((h6 g).mp hx).trans h7.symm), mul_zero]
    · exact fun hx => (hx (Finset.mem_univ 1)).elim
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

section Odd

/-- The signed sum of a rapidly decreasing function. -/
def oddSchwartz (I : ImageGroup) (f : 𝓢(Point, ℂ)) : 𝓢(Point, ℂ) :=
  ∑ g, signOf I g • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (I.action g).toContinuousLinearEquiv f

private theorem toLp_oddSchwartz (f : 𝓢(Point, ℂ)) :
    (oddSchwartz I f).toLp 2 volume = signedSum I (f.toLp 2 volume) := by
  have h1 : ∀ᵐ x, ∀ g, (f.toLp 2 volume : Ambient ℂ) (I.action g x) = f (I.action g x) :=
    ae_all_iff.mpr fun g => ae_action I g (f.coeFn_toLp 2 volume)
  apply Lp.ext
  filter_upwards [(oddSchwartz I f).coeFn_toLp 2 volume, coeFn_signedSum I (f.toLp 2 volume), h1]
    with x h2 h3 h4
  rw [h2, h3, oddSchwartz, sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [h4, smul_apply, smul_eq_mul]
  rfl

/-- The resolvent of an odd function is odd. -/
private theorem smoothResolvent_odd {l : ℝ} (hl : 1 ≤ l) (f : 𝓢(Point, ℂ)) (g : I.Element)
    (x : Point) : smoothResolvent l (oddSchwartz I f) (I.action g x) =
      signOf I g * smoothResolvent l (oddSchwartz I f) x := by
  let ψ := smoothResolvent l (oddSchwartz I f)
  obtain ⟨G, hG⟩ := resolves_smoothResolvent l hl (oddSchwartz I f)
  have h1 := hG.moved (U' := ⊤) (I.action g).toAffineIsometryEquiv rfl
  have h2 := hG.smul (signOf I g)
  have h3 : moved (I.action g).toAffineIsometryEquiv ℂ ((oddSchwartz I f).toLp 2 volume) =
      signOf I g • (oddSchwartz I f).toLp 2 volume := by
    rw [toLp_oddSchwartz]
    exact groupMove_signedSum I g _
  rw [h3] at h1
  have h4 : groupMove I g (ψ.toLp 2 volume) = signOf I g • ψ.toLp 2 volume := h1.unique h2 hl
  have h5 : (fun x => ψ (I.action g x)) =ᵐ[volume] fun x => signOf I g * ψ x := by
    filter_upwards [coeFn_groupMove I g (ψ.toLp 2 volume),
      Lp.coeFn_smul (signOf I g) (ψ.toLp 2 volume),
      ψ.coeFn_toLp 2 volume, ae_action I g (ψ.coeFn_toLp 2 volume)] with x h6 h7 h8 h9
    rw [← h9, ← h6, h4, h7, Pi.smul_apply, h8, smul_eq_mul]
  exact congrFun ((Continuous.ae_eq_iff_eq volume
    (ψ.continuous.comp (I.action g).continuous) (continuous_const.mul ψ.continuous)).mp h5) x

/-- The restriction of the resolvent of an odd function solves the equation in the
chamber. -/
private theorem resolves_cut (h : IsChamber I U) {l : ℝ} (hl : 1 ≤ l) (f : 𝓢(Point, ℂ)) :
    ∃ G, Resolves U l (chamberCut' U ((oddSchwartz I f).toLp 2 volume))
      (chamberCut' U ((smoothResolvent l (oddSchwartz I f)).toLp 2 volume)) G := by
  set X := oddSchwartz I f
  set ψ := smoothResolvent l X
  let φ : Point → ℂ := (U : Set Point).indicator ψ
  have hwall (x : Point) (hx : x ∈ frontier (U : Set Point)) : ψ x = 0 := by
    have hx' : x ∉ (U : Set Point) := by
      rw [U.isOpen.frontier_eq] at hx
      exact hx.2
    obtain ⟨g, hg, hgx⟩ := h.mirror x (frontier_subset_closure hx) hx'
    have h1 := smoothResolvent_odd (I := I) hl f g x
    have h2 : signOf I g = -1 := by simp [signOf, hg]
    rw [hgx, h2, neg_one_mul] at h1
    exact self_eq_neg.mp h1
  have hφc : Continuous φ := ψ.continuous.indicator hwall
  have hnear (x : Point) (hx : x ∈ (U : Set Point)) : φ =ᶠ[𝓝 x] ψ := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  have hφs : ContDiffOn ℝ ∞ φ U :=
    (ψ.smooth ⊤).contDiffOn.congr fun x hx => indicator_of_mem hx _
  have h2 : MemLp φ 2 volume := (ψ.memLp 2 volume).indicator U.isOpen.measurableSet
  have hG : MemLp ((U : Set Point).indicator fun x => samples (fderiv ℝ φ x)) 2 volume := by
    have h3 : ((U : Set Point).indicator fun x => samples (fderiv ℝ φ x)) =
        (U : Set Point).indicator fun x => samples (fderiv ℝ ψ x) :=
      indicator_congr fun x hx => by rw [(hnear x hx).fderiv_eq]
    rw [h3]
    exact (memLp_gradient ψ).indicator U.isOpen.measurableSet
  have hg : MemLp ((U : Set Point).indicator
      ((X - (l : ℂ) ^ 2 • ψ : 𝓢(Point, ℂ)) : Point → ℂ)) 2 volume :=
    (SchwartzMap.memLp _ 2 volume).indicator U.isOpen.measurableSet
  have h4 := resolves_classical hφc (fun x hx => indicator_of_notMem hx _) hφs h2 hG hg
    (fun x hx => by
      have h5 (i : Fin 3) : fderiv ℝ (fun y => fderiv ℝ φ y (frame i)) x (frame i) =
          fderiv ℝ (fun y => fderiv ℝ ψ y (frame i)) x (frame i) := by
        have h6 : (fun y => fderiv ℝ φ y (frame i)) =ᶠ[𝓝 x]
            fun y => fderiv ℝ ψ y (frame i) := by
          filter_upwards [(hnear x hx).fderiv (𝕜 := ℝ)] with y hy
          rw [hy]
        rw [h6.fderiv_eq]
      simp only [h5]
      rw [sum_second_derivatives, laplacian_smoothResolvent l hl, indicator_of_mem hx,
        ← neg_apply, neg_sub]) l
  have e1 : h2.toLp φ = chamberCut' U (ψ.toLp 2 volume) := by
    apply Lp.ext
    filter_upwards [h2.coeFn_toLp, coeFn_cut _ U.isOpen.measurableSet (ψ.toLp 2 volume),
      ψ.coeFn_toLp 2 volume] with x h5 h6 h7
    rw [h5, h6]
    by_cases hx : x ∈ (U : Set Point)
    · rw [indicator_of_mem hx, h7]
      exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      exact indicator_of_notMem hx _
  have e2 : hg.toLp _ + (l : ℂ) ^ 2 • h2.toLp φ = chamberCut' U (X.toLp 2 volume) := by
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    filter_upwards [coeFn_cut _ U.isOpen.measurableSet (X.toLp 2 volume), X.coeFn_toLp 2 volume]
      with x h6 h7
    rw [h6, Pi.add_apply, Pi.smul_apply]
    by_cases hx : x ∈ (U : Set Point)
    · have h8 : φ x = ψ x := indicator_of_mem hx _
      rw [indicator_of_mem hx, indicator_of_mem hx, h7, h8, sub_apply,
        smul_apply, sub_add_cancel]
    · have h8 : φ x = 0 := indicator_of_notMem hx _
      rw [indicator_of_notMem hx, indicator_of_notMem hx, h8, smul_zero, add_zero]
  rw [e2, e1] at h4
  exact ⟨_, h4⟩

end Odd

section Family

/-- The mode family of a signed group, in standard coordinates. -/
def groupGap (I : ImageGroup) : GapModes where
  measure := freeGap.measure
  sigmaFinite := freeGap.sigmaFinite
  mode a := groupMode I a.1
  frequency := freeGap.frequency
  measurable_mode := by
    have h1 : Function.uncurry (fun a : ModeIndex => groupMode I a.1) =
        (univ ×ˢ I.chamber).indicator fun q : ModeIndex × Point =>
          ((Real.sqrt (Fintype.card I.Element) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ) *
            ∑ g, (((I.sign g : ℤˣ) : ℤ) : ℂ) * planeWave q.1.1 (I.action g q.2) := by
      funext q
      rw [indicator_univ_prod]
      rfl
    rw [h1]
    refine Measurable.indicator ?_ (MeasurableSet.univ.prod I.measurable)
    have h2 (g : I.Element) :
        Continuous fun q : ModeIndex × Point => planeWave q.1.1 (I.action g q.2) := by
      unfold planeWave
      fun_prop
    exact (continuous_const.mul (continuous_finsetSum _ fun g _ =>
      continuous_const.mul (h2 g))).measurable
  measurable_frequency := freeGap.measurable_frequency
  frequency_nonneg := freeGap.frequency_nonneg

/-- The normalization of the signed sums. -/
private def cardFactor (I : ImageGroup) : ℝ := (Real.sqrt (Fintype.card I.Element))⁻¹

private theorem cardFactor_sq (I : ImageGroup) :
    cardFactor I ^ 2 * (Fintype.card I.Element : ℝ) = 1 := by
  have h1 : (0 : ℝ) < Fintype.card I.Element := Nat.cast_pos.mpr Fintype.card_pos
  rw [cardFactor, inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']

/-- The transform of a signed group: the normalized Fourier transform of the odd extension of
the restriction to the chamber. -/
def groupTransform (I : ImageGroup) (U : Opens Point) : Ambient ℂ →L[ℂ] Spectral (groupGap I) :=
  (((cardFactor I : ℝ) : ℂ) • (freeTransform.toContinuousLinearMap.comp
    ((signedSum I).comp (cut U U.isOpen.measurableSet))) : Ambient ℂ →L[ℂ] Spectral freeGap)

private theorem freeMode_eq (a : ModeIndex) (x : Point) :
    freeGap.mode a x = (waveConstant : ℂ) * planeWave a.1 x := by
  change WaveModel.free.baseMode a x = _
  rw [baseMode_eq_groupMode (M := .free) trivial]
  change (univ : Set Point).indicator (fun x =>
    ((Real.sqrt (Fintype.card Unit) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ) *
      ∑ g : Unit, ((((1 : Unit →* ℤˣ) g : ℤˣ) : ℤ) : ℂ) *
        planeWave a.1 ((1 : Unit →* (Point ≃ₗᵢ[ℝ] Point)) g x)) x = _
  rw [indicator_of_mem (mem_univ x)]
  simp [waveConstant]

private theorem integrable_of_bounded {u : Point → ℂ} (hu : MemLp u 2 volume) {R : ℝ}
    (hR : Function.support u ⊆ Metric.closedBall 0 R) : Integrable u := by
  have : IsFiniteMeasure ((volume : Measure Point).restrict (Metric.closedBall 0 R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have h1 : IntegrableOn u (Metric.closedBall 0 R) :=
    (hu.restrict _).integrable (by norm_num)
  exact (integrableOn_iff_integrable_of_support_subset hR).mp h1

/-- The odd extension of a function restricted to the chamber. -/
private def oddExtension (I : ImageGroup) (u : Point → ℂ) (x : Point) : ℂ :=
  ∑ g, signOf I g * I.chamber.indicator u (I.action g x)

private theorem coefficient_group (I : ImageGroup) {u : Point → ℂ} (hu : MemLp u 2 volume)
    {R : ℝ} (hR : Function.support u ⊆ Metric.closedBall 0 R) (a : ModeIndex) :
    (groupGap I).coefficient u a =
      (cardFactor I : ℂ) * freeGap.coefficient (oddExtension I u) a := by
  let v : Point → ℂ := I.chamber.indicator u
  have hv : MemLp v 2 volume := hu.indicator I.measurable
  have hvi : Integrable v := integrable_of_bounded hv (R := R) fun x hx => hR fun h => hx
    (indicator_apply_eq_zero.mpr fun _ => h)
  have hw (y : Point) : ‖planeWave a.1 y‖ = 1 := by
    rw [planeWave, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hwc : Continuous (planeWave a.1) := by
    unfold planeWave
    fun_prop
  have hi (g : I.Element) :
      Integrable fun y => conj (planeWave a.1 y) * v (I.action g y) := by
    have h1 : Integrable fun y => v (I.action g y) :=
      (I.action g).measurePreserving.integrable_comp_of_integrable hvi
    exact h1.bdd_mul (c := 1) (Complex.continuous_conj.comp hwc).aestronglyMeasurable
      (.of_forall fun y => by rw [RCLike.norm_conj, hw])
  have hi' (g : I.Element) :
      Integrable fun y => conj (planeWave a.1 (I.action g y)) * v y :=
    hvi.bdd_mul (c := 1) (Complex.continuous_conj.comp
      (hwc.comp (I.action g).continuous)).aestronglyMeasurable
      (.of_forall fun y => by rw [RCLike.norm_conj, hw])
  have hchange (g : I.Element) :
      ∫ y, conj (planeWave a.1 y) * v (I.action g y) =
        ∫ y, conj (planeWave a.1 (I.action g⁻¹ y)) * v y := by
    refine Eq.trans ?_ ((I.action g).measurePreserving.integral_comp
      (I.action g).toHomeomorph.measurableEmbedding
      fun y => conj (planeWave a.1 (I.action g⁻¹ y)) * v y)
    congr 1
    funext y
    have h1 : I.action g⁻¹ (I.action g y) = y := by
      have h2 := DFunLike.congr_fun (I.action.map_mul g⁻¹ g) y
      rw [inv_mul_cancel, map_one] at h2
      exact h2.symm
    rw [h1]
  have e1 : freeGap.coefficient (oddExtension I u) a =
      (waveConstant : ℂ) * ∑ g, signOf I g * ∫ y, conj (planeWave a.1 y) * v (I.action g y) := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun g _ => (hi g).const_mul _, ← integral_const_mul]
    rw [GapModes.coefficient]
    congr 1
    funext y
    rw [freeMode_eq, map_mul, Complex.conj_ofReal, oddExtension, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [v]
    ring
  have e2 : (groupGap I).coefficient u a = ((cardFactor I * waveConstant : ℝ) : ℂ) *
      ∑ g, signOf I g * ∫ y, conj (planeWave a.1 (I.action g y)) * v y := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun g _ => (hi' g).const_mul _, ← integral_const_mul,
      GapModes.coefficient]
    congr 1
    funext y
    change conj (I.chamber.indicator _ y) * u y = _
    by_cases hy : y ∈ I.chamber
    · have h1 : v y = u y := indicator_of_mem hy _
      have h2 : ((Real.sqrt (Fintype.card I.Element) * (Real.sqrt (2 * Real.pi)) ^ 3)⁻¹ : ℂ) =
          ((cardFactor I * waveConstant : ℝ) : ℂ) := by
        rw [cardFactor, waveConstant, ← mul_inv]
        push_cast
        rfl
      rw [indicator_of_mem hy, h1, h2, map_mul, Complex.conj_ofReal, map_sum, mul_assoc,
        Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_mul, mul_assoc]
      congr 1
      exact conj_signOf I g
    · have h1 : v y = 0 := indicator_of_notMem hy _
      simp [indicator_of_notMem hy, h1]
  rw [e1, e2]
  simp only [hchange]
  rw [Complex.ofReal_mul, mul_assoc]
  congr 2
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun g => ?_
  rw [Equiv.inv_apply, signOf_inv, inv_inv]

private theorem groupTransform_bounded (h : IsChamber I U) {u : Point → ℂ}
    (hu : MemLp u 2 volume) (hu' : ∃ R, Function.support u ⊆ Metric.closedBall 0 R) :
    groupTransform I U (hu.toLp u) =ᵐ[(groupGap I).measure] (groupGap I).coefficient u := by
  obtain ⟨R, hR⟩ := hu'
  have hv : MemLp (I.chamber.indicator u) 2 volume := hu.indicator I.measurable
  have hvm : MemLp (oddExtension I u) 2 volume :=
    memLp_finsetSum _ fun g _ =>
      (hv.comp_measurePreserving (I.action g).measurePreserving).const_mul (signOf I g)
  have hsupp : Function.support (oddExtension I u) ⊆ Metric.closedBall 0 R := by
    intro x hx
    by_contra hxR
    apply hx
    refine Finset.sum_eq_zero fun g _ => ?_
    have h1 : I.action g x ∉ Function.support u := by
      intro h2
      have h3 := hR h2
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map] at h3
      exact hxR (mem_closedBall_zero_iff.mpr h3)
    have h4 : I.chamber.indicator u (I.action g x) = 0 :=
      indicator_apply_eq_zero.mpr fun _ => Function.notMem_support.mp h1
    rw [h4, mul_zero]
  have h1 : signedSum I (cut U U.isOpen.measurableSet (hu.toLp u)) = hvm.toLp _ := by
    have h2 : ∀ᵐ x, ∀ g, cut U U.isOpen.measurableSet (hu.toLp u) (I.action g x) =
        I.chamber.indicator u (I.action g x) := by
      refine ae_all_iff.mpr fun g => ae_action I g
        (p := fun x => cut U U.isOpen.measurableSet (hu.toLp u) x = I.chamber.indicator u x) ?_
      filter_upwards [coeFn_cut _ U.isOpen.measurableSet (hu.toLp u), hu.coeFn_toLp]
        with x h3 h4
      rw [h3, h.chamber]
      by_cases hx : x ∈ (U : Set Point)
      · rw [indicator_of_mem hx, indicator_of_mem hx, h4]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    apply Lp.ext
    filter_upwards [coeFn_signedSum I (cut U U.isOpen.measurableSet (hu.toLp u)),
      hvm.coeFn_toLp, h2] with x h3 h4 h5
    rw [h3, h4]
    exact Finset.sum_congr rfl fun g _ => by rw [h5]
  have h2 : groupTransform I U (hu.toLp u) =
      ((cardFactor I : ℝ) : ℂ) • freeTransform (hvm.toLp _) := by
    rw [← h1]
    rfl
  rw [h2]
  filter_upwards [Lp.coeFn_smul ((cardFactor I : ℝ) : ℂ) (freeTransform (hvm.toLp _)),
    coeFn_freeTransform_bounded hvm ⟨R, hsupp⟩] with a h3 h4
  exact h3.trans (by rw [Pi.smul_apply, h4, coefficient_group I hu hR, smul_eq_mul])

private theorem inner_groupResolvent {l : ℝ} (hl : 1 ≤ l) (u v : Ambient ℂ) :
    ⟪v, spectralResolvent (groupTransform I U) l hl u⟫_ℂ =
      ((cardFactor I ^ 2 : ℝ) : ℂ) * ⟪signedSum I (chamberCut' U v),
        spectralResolvent freeTransform.toContinuousLinearMap l hl
          (signedSum I (chamberCut' U u))⟫_ℂ := by
  let c : ℂ := ((cardFactor I : ℝ) : ℂ)
  let p := freeTransform (signedSum I (chamberCut' U v))
  let q := freeTransform (signedSum I (chamberCut' U u))
  have h1 : ⟪v, spectralResolvent (groupTransform I U) l hl u⟫_ℂ =
      ⟪c • p, resolventMultiplier freeGap l hl (c • q)⟫_ℂ := by
    rw [spectralResolvent, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  have h2 : ⟪signedSum I (chamberCut' U v), spectralResolvent freeTransform.toContinuousLinearMap
      l hl (signedSum I (chamberCut' U u))⟫_ℂ = ⟪p, resolventMultiplier freeGap l hl q⟫_ℂ := by
    rw [spectralResolvent, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [h1, h2, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
  congr 1
  simp only [c, Complex.conj_ofReal]
  push_cast
  ring

private theorem groupResolvent_odd (h : IsChamber I U) {l : ℝ} (hl : 1 ≤ l) (f : 𝓢(Point, ℂ)) :
    spectralResolvent (groupTransform I U) l hl (chamberCut' U ((oddSchwartz I f).toLp 2 volume)) =
      chamberCut' U ((smoothResolvent l (oddSchwartz I f)).toLp 2 volume) := by
  have hX (g : I.Element) : groupMove I g ((oddSchwartz I f).toLp 2 volume) =
      signOf I g • (oddSchwartz I f).toLp 2 volume := by
    rw [toLp_oddSchwartz]
    exact groupMove_signedSum I g _
  set ψ := smoothResolvent l (oddSchwartz I f) with hψ
  have hψg (g : I.Element) : groupMove I g (ψ.toLp 2 volume) = signOf I g • ψ.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [coeFn_groupMove I g (ψ.toLp 2 volume),
      Lp.coeFn_smul (signOf I g) (ψ.toLp 2 volume),
      ψ.coeFn_toLp 2 volume, ae_action I g (ψ.coeFn_toLp 2 volume)] with x h6 h7 h8 h9
    rw [h6, h7, Pi.smul_apply, h8, h9, smul_eq_mul]
    exact smoothResolvent_odd hl f g x
  apply ext_inner_left ℂ
  intro v
  rw [inner_groupResolvent, cut_cut, signedSum_cut h hX, spectralResolvent_free, inner_signedSum,
    ← inner_cut_left]
  have h1 : signedSum I (ψ.toLp 2 volume) = (Fintype.card I.Element : ℂ) • ψ.toLp 2 volume := by
    rw [signedSum_apply]
    simp only [hψg, smul_smul, signOf_sq, one_smul]
    rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [← hψ, h1, inner_smul_right, ← mul_assoc]
  have h2 : ((cardFactor I ^ 2 : ℝ) : ℂ) * (Fintype.card I.Element : ℂ) = 1 := by
    have h3 := congrArg (fun r : ℝ => (r : ℂ)) (cardFactor_sq I)
    simpa using h3
  rw [h2, one_mul]

private theorem groupResolvent_zero {l : ℝ} (hl : 1 ≤ l) {u : Ambient ℂ}
    (hu : chamberCut' U u = 0) : spectralResolvent (groupTransform I U) l hl u = 0 := by
  apply ext_inner_left ℂ
  intro v
  rw [inner_groupResolvent, hu, map_zero, map_zero, inner_zero_right, mul_zero,
    inner_zero_right]

/-- The signed sums of plane waves over a group with chamber `U` represent the Dirichlet
form of `U`. -/
theorem represents_groupGap (h : IsChamber I U) : Represents (groupGap I) U := by
  apply represents_of_transform (groupTransform I U)
  · exact fun u hu hu' => groupTransform_bounded h hu hu'
  · intro l hl u
    let S : Set (Ambient ℂ) :=
      (range fun f : 𝓢(Point, ℂ) => chamberCut' U ((oddSchwartz I f).toLp 2 volume)) ∪
        {u | chamberCut' U u = 0}
    apply exists_resolves_of_dense (S := S) _ hl
    · rintro z (⟨f, rfl⟩ | hz)
      · obtain ⟨G, hG⟩ := resolves_cut h hl f
        exact ⟨G, by rw [groupResolvent_odd h hl]; exact hG⟩
      · refine ⟨0, ?_⟩
        rw [groupResolvent_zero hl hz]
        apply resolves_of_ae_zero
        have hz' : chamberCut' U z = 0 := hz
        filter_upwards [coeFn_cut _ U.isOpen.measurableSet z, Lp.coeFn_zero ℂ 2 volume]
          with x h1 h2 hx
        rw [← indicator_of_mem hx z, ← h1, hz', h2, Pi.zero_apply]
    · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro z hz
      rw [Submodule.mem_orthogonal] at hz
      have h1 : z = chamberCut' U z := by
        have h2 : z - chamberCut' U z ∈ S := Or.inr (by
          change chamberCut' U (z - chamberCut' U z) = 0
          rw [map_sub, cut_cut, sub_self])
        have h3 := hz _ (Submodule.subset_span h2)
        have h4 : ⟪z - chamberCut' U z, chamberCut' U z⟫_ℂ = 0 := by
          rw [← inner_cut_left, map_sub, cut_cut, sub_self, inner_zero_left]
        apply sub_eq_zero.mp
        apply inner_self_eq_zero (𝕜 := ℂ).mp
        rw [inner_sub_right, h3, h4, sub_zero]
      have h2 (f : 𝓢(Point, ℂ)) : ⟪(f.toLp 2 volume : Ambient ℂ), signedSum I z⟫_ℂ = 0 := by
        have h3 := hz _ (Submodule.subset_span (Or.inl ⟨f, rfl⟩))
        rwa [inner_cut_left, ← h1, toLp_oddSchwartz, inner_signedSum] at h3
      have h3 : signedSum I z = 0 := by
        have hcl : IsClosed {v : Ambient ℂ | ⟪v, signedSum I z⟫_ℂ = 0} :=
          isClosed_singleton.preimage (innerSLFlip ℂ (signedSum I z)).continuous
        have h4 (v : Ambient ℂ) : ⟪v, signedSum I z⟫_ℂ = 0 :=
          closure_minimal (by rintro _ ⟨f, rfl⟩; exact h2 f) hcl (dense_schwartz v)
        exact inner_self_eq_zero.mp (h4 _)
      have h4 := cut_signedSum_cut h z
      rw [← h1, h3, map_zero] at h4
      exact h4.symm

end Family

end HearingTetrahedra.Wave.LocalModel
