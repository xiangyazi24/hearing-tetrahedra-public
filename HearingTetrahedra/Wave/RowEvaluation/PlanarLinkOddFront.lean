import HearingTetrahedra.Wave.RowEvaluation.PlacedFront
import HearingTetrahedra.Wave.RowEvaluation.PlanarFaceCross
import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkOdd

/-!
# The front of the odd wedge modes at a face

The odd extension of the wedge modes across a face has, near a pair of face points, the front
kernel with both azimuths zero, against every smooth joint weight supported near the two points,
on both sides of the face.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The odd part of a joint weight under the reflections of its two points. -/
private def oddWeight (W : Point × Point → ℂ) (z : Point × Point) : ℂ :=
  W z - W (flipCoord 1 z.1, z.2) - W (z.1, flipCoord 1 z.2) +
    W (flipCoord 1 z.1, flipCoord 1 z.2)

/-- The reflection of the first point of a pair preserves the volume. -/
private theorem flip_first :
    MeasurePreserving (fun z : Point × Point => (flipCoord 1 z.1, z.2)) ∧
      MeasurableEmbedding (fun z : Point × Point => (flipCoord 1 z.1, z.2)) :=
  ⟨(flipCoord 1).measurePreserving.prod (MeasurePreserving.id _),
    ((flipCoord 1).toHomeomorph.prodCongr (Homeomorph.refl Point)).measurableEmbedding⟩

/-- The reflection of the second point of a pair preserves the volume. -/
private theorem flip_second_point :
    MeasurePreserving (fun z : Point × Point => (z.1, flipCoord 1 z.2)) ∧
      MeasurableEmbedding (fun z : Point × Point => (z.1, flipCoord 1 z.2)) :=
  ⟨(MeasurePreserving.id _).prod (flipCoord 1).measurePreserving,
    ((Homeomorph.refl Point).prodCongr (flipCoord 1).toHomeomorph).measurableEmbedding⟩

/-- Integrating a function that is odd in each point against a weight is integrating it against
the odd part of the weight over one quarter. -/
private theorem integral_odd_weight {G W : Point × Point → ℂ}
    (h1 : ∀ z : Point × Point, G (flipCoord 1 z.1, z.2) = -G z)
    (h2 : ∀ z : Point × Point, G (z.1, flipCoord 1 z.2) = -G z)
    (hG : Integrable fun z => G z * W z) :
    ∫ z, G z * W z =
      ∫ z in {z : Point × Point | 0 < z.1 1 ∧ 0 < z.2 1}, G z * oddWeight W z := by
  set Q : Set (Point × Point) := {z | 0 < z.1 1 ∧ 0 < z.2 1} with hQ
  have hc : Continuous fun x : Point => x 1 := by fun_prop
  have hQm : MeasurableSet Q :=
    ((isOpen_lt continuous_const (hc.comp continuous_fst)).inter
      (isOpen_lt continuous_const (hc.comp continuous_snd))).measurableSet
  have hflip (x : Point) : flipCoord 1 x 1 = -x 1 := by rw [flipCoord_apply, if_pos rfl]
  have hae : ∀ᵐ x : Point, x 1 ≠ 0 := by
    have h := (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae
      (Measure.ae_eval_ne (μ := fun _ : Fin 3 => (volume : Measure ℝ)) 1 0)
    exact h
  have hae2 : ∀ᵐ z : Point × Point, z.1 1 ≠ 0 ∧ z.2 1 ≠ 0 :=
    ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hae).and
      ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hae)
  -- the four quarters
  let T1 : Point × Point → Point × Point := fun z => (flipCoord 1 z.1, z.2)
  let T2 : Point × Point → Point × Point := fun z => (z.1, flipCoord 1 z.2)
  obtain ⟨p1, e1⟩ := flip_first
  obtain ⟨p2, e2⟩ := flip_second_point
  let F : Point × Point → ℂ := fun z => G z * W z
  have i0 : Integrable (Q.indicator F) := hG.indicator hQm
  have i1 : Integrable (Q.indicator (F ∘ T1)) := (p1.integrable_comp_of_integrable hG).indicator hQm
  have i2 : Integrable (Q.indicator (F ∘ T2)) := (p2.integrable_comp_of_integrable hG).indicator hQm
  have i3 : Integrable (Q.indicator (F ∘ T1 ∘ T2)) :=
    (p2.integrable_comp_of_integrable (p1.integrable_comp_of_integrable hG)).indicator hQm
  have hsplit : ∀ᵐ z : Point × Point, F z =
      Q.indicator F z + (Q.indicator (F ∘ T1)) (T1 z) + (Q.indicator (F ∘ T2)) (T2 z) +
        (Q.indicator (F ∘ T1 ∘ T2)) (T1 (T2 z)) := by
    filter_upwards [hae2] with z hz
    have m1 : T1 z ∈ Q ↔ z.1 1 < 0 ∧ 0 < z.2 1 := by
      simp only [hQ, T1, Set.mem_ofPred_eq, hflip, neg_pos]
    have m2 : T2 z ∈ Q ↔ 0 < z.1 1 ∧ z.2 1 < 0 := by
      simp only [hQ, T2, Set.mem_ofPred_eq, hflip, neg_pos]
    have m3 : T1 (T2 z) ∈ Q ↔ z.1 1 < 0 ∧ z.2 1 < 0 := by
      simp only [hQ, T1, T2, Set.mem_ofPred_eq, hflip, neg_pos]
    have m0 : z ∈ Q ↔ 0 < z.1 1 ∧ 0 < z.2 1 := Iff.rfl
    have v1 : (F ∘ T1) (T1 z) = F z := by simp [T1, flipCoord_flipCoord]
    have v2 : (F ∘ T2) (T2 z) = F z := by simp [T2, flipCoord_flipCoord]
    have v3 : (F ∘ T1 ∘ T2) (T1 (T2 z)) = F z := by simp [T1, T2, flipCoord_flipCoord]
    simp only [indicator_apply, m0, m1, m2, m3, v1, v2, v3]
    rcases lt_or_gt_of_ne hz.1 with a | a <;> rcases lt_or_gt_of_ne hz.2 with b | b <;>
      simp [a, b, not_lt.mpr a.le, not_lt.mpr b.le]
  have j1 := p1.integrable_comp_of_integrable i1
  have j2 := p2.integrable_comp_of_integrable i2
  have j3 := p2.integrable_comp_of_integrable (p1.integrable_comp_of_integrable i3)
  have c1 : ∫ z, Q.indicator (F ∘ T1) (T1 z) = ∫ z, Q.indicator (F ∘ T1) z :=
    p1.integral_comp e1 _
  have c2 : ∫ z, Q.indicator (F ∘ T2) (T2 z) = ∫ z, Q.indicator (F ∘ T2) z :=
    p2.integral_comp e2 _
  have c3 : ∫ z, Q.indicator (F ∘ T1 ∘ T2) (T1 (T2 z)) =
      ∫ z, Q.indicator (F ∘ T1 ∘ T2) z :=
    (p1.comp p2).integral_comp (e1.comp e2) _
  have hsum : ∫ z, F z = (∫ z, Q.indicator F z) + (∫ z, Q.indicator (F ∘ T1) z) +
      (∫ z, Q.indicator (F ∘ T2) z) + ∫ z, Q.indicator (F ∘ T1 ∘ T2) z := by
    rw [integral_congr_ae hsplit, ← c1, ← c2, ← c3]
    have k1 : Integrable fun z => Q.indicator F z + Q.indicator (F ∘ T1) (T1 z) := i0.add j1
    have k2 : Integrable fun z => Q.indicator F z + Q.indicator (F ∘ T1) (T1 z) +
        Q.indicator (F ∘ T2) (T2 z) := k1.add j2
    have k3 : Integrable fun z => Q.indicator (F ∘ T1 ∘ T2) (T1 (T2 z)) := j3
    have k4 : Integrable fun z => Q.indicator (F ∘ T1) (T1 z) := j1
    have k5 : Integrable fun z => Q.indicator (F ∘ T2) (T2 z) := j2
    rw [integral_add k2 k3, integral_add k1 k5, integral_add i0 k4]
  change ∫ z, F z = _
  rw [hsum, ← integral_add i0 i1,
    ← integral_add (f := fun z => Q.indicator F z + Q.indicator (F ∘ T1) z) (i0.add i1) i2,
    ← integral_add (f := fun z => Q.indicator F z + Q.indicator (F ∘ T1) z +
      Q.indicator (F ∘ T2) z) ((i0.add i1).add i2) i3, ← integral_indicator hQm]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ Q
  · have h12 : G (flipCoord 1 z.1, flipCoord 1 z.2) = G z := by
      rw [h1 (z.1, flipCoord 1 z.2), h2, neg_neg]
    simp only [indicator_of_mem hz, comp_apply, F, T1, T2, oddWeight, h1 z, h2 z, h12]
    ring
  · simp only [indicator_of_notMem hz, add_zero]

/-- The front kernel at a face is odd in the earlier point for a cutoff that is even in the
second angular component. -/
theorem frontKernel_odd_second (ν : ℝ) {b : (Fin 3 → ℝ) → ℝ}
    (hb : ∀ d : Fin 3 → ℝ, b ![d 0, d 1, -d 2] = b d) (k : ℝ) (x y : Point) :
    frontKernel ν 0 0 b k x (flipCoord 1 y) = -frontKernel ν 0 0 b k x y := by
  unfold frontKernel
  rw [← mul_neg, ← integral_neg]
  congr 1
  rw [← measurePreserving_angleFlip.integral_comp angleFlip.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  have e : angleFlip d = ![d 0, d 1, -d 2] := rfl
  have e0 : radialCosine (d 0) (-d 2) = radialCosine (d 0) (d 2) := by
    rw [radialCosine, radialCosine, neg_sq]
  have ephase : frontPhase 0 0 x (flipCoord 1 y) ![d 0, d 1, -d 2] = frontPhase 0 0 x y d := by
    simp only [frontPhase, radialPart, angularPart, radialCosine, flipCoord_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_sq, Real.cos_zero,
      Real.sin_zero]
    simp
  have edensity : frontDensity ν 0 0 ![d 0, d 1, -d 2] = -frontDensity ν 0 0 d := by
    have heven (s : ℝ) : angularKernel ν (-s) = angularKernel ν s := by
      unfold angularKernel
      rw [mul_neg, Real.cos_neg]
    have hodd (η g : ℝ) : rayAzimuth 0 η (-g) = -rayAzimuth 0 η g := by
      have h : radialCosine η (-g) = radialCosine η g := by
        rw [radialCosine, radialCosine, neg_sq]
      rw [rayAzimuth, rayAzimuth, h, neg_div, Real.arctan_neg, zero_add, zero_add]
    simp only [frontDensity, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hodd,
      sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  beta_reduce
  rw [e, ephase, edensity, hb]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e0]
  push_cast
  ring

/-- The front kernel is odd in each of its two points. -/
private theorem frontKernel_odd_pair (ν : ℝ) {b : (Fin 3 → ℝ) → ℝ}
    (hb1 : ∀ d : Fin 3 → ℝ, b ![d 0, -d 1, d 2] = b d)
    (hb2 : ∀ d : Fin 3 → ℝ, b ![d 0, d 1, -d 2] = b d) (k : ℝ) :
    (∀ z : Point × Point, frontKernel ν 0 0 b k (flipCoord 1 z.1) z.2 =
      -frontKernel ν 0 0 b k z.1 z.2) ∧
    ∀ z : Point × Point, frontKernel ν 0 0 b k z.1 (flipCoord 1 z.2) =
      -frontKernel ν 0 0 b k z.1 z.2 :=
  ⟨fun z => frontKernel_odd_first ν hb1 k z.1 z.2,
    fun z => frontKernel_odd_second ν hb2 k z.1 z.2⟩

/-- The modes of a product of two extended modes against a weight are wedge modes against the
odd part of the weight. -/
private theorem integral_odd_modes {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi)
    (hreg : ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)).Regular)
    (a : ModeIndex) {W : Point × Point → ℂ} (hW : Continuous W) (hc : HasCompactSupport W) :
    ∫ z : Point × Point, (oddWedgeModes β).mode a z.1 * conj ((oddWedgeModes β).mode a z.2) *
        W z =
      ∫ z : Point × Point,
        ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)).mode a z.1 *
        conj (((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)).mode a z.2) *
        oddWeight W z := by
  set F := (WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point) with hF
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Point × Point)
  have hbox : tsupport W ⊆ Metric.closedBall (0 : Point) R ×ˢ Metric.closedBall (0 : Point) R := by
    rwa [closedBall_prod_same]
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hW
  have hint (V : Point × Point → ℂ) (hV : Measurable V) (hVM : ∀ z, ‖V z‖ ≤ M)
      (hVs : ∀ z, V z ≠ 0 → z ∈ Metric.closedBall (0 : Point) R ×ˢ Metric.closedBall 0 R)
      (f g : Point → ℂ)
      (hf : MemLp f 2 (volume.restrict (Metric.closedBall (0 : Point) R)))
      (hg : MemLp g 2 (volume.restrict (Metric.closedBall (0 : Point) R))) :
      Integrable fun z : Point × Point => f z.1 * conj (g z.2) * V z := by
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Point) R)) :=
      isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
    have h1 := (hf.integrable one_le_two).mul_prod
      ((hg.star).integrable one_le_two)
    rw [Measure.prod_restrict] at h1
    have h2 : IntegrableOn (fun z : Point × Point => f z.1 * conj (g z.2) * V z)
        (Metric.closedBall (0 : Point) R ×ˢ Metric.closedBall 0 R) :=
      h1.mul_bdd hV.aestronglyMeasurable (ae_of_all _ hVM)
    refine h2.integrable_of_forall_notMem_eq_zero fun z hz => ?_
    have : V z = 0 := by
      by_contra h
      exact hz (hVs z h)
    rw [this, mul_zero]
  have hmem (a : ModeIndex) := hreg.memLp a R
  have hodd (a : ModeIndex) : MemLp ((oddWedgeModes β).mode a) 2
      (volume.restrict (Metric.closedBall (0 : Point) R)) :=
    (oddWedgeModes_regular hβ hreg).memLp a R
  have h1 : ∀ z : Point × Point, (oddWedgeModes β).mode a (flipCoord 1 z.1) *
      conj ((oddWedgeModes β).mode a z.2) =
      -((oddWedgeModes β).mode a z.1 * conj ((oddWedgeModes β).mode a z.2)) := fun z => by
    rw [oddWedgeModes_odd, neg_mul]
  have h2 : ∀ z : Point × Point, (oddWedgeModes β).mode a z.1 *
      conj ((oddWedgeModes β).mode a (flipCoord 1 z.2)) =
      -((oddWedgeModes β).mode a z.1 * conj ((oddWedgeModes β).mode a z.2)) := fun z => by
    rw [oddWedgeModes_odd, map_neg, mul_neg]
  have hG : Integrable fun z : Point × Point =>
      (oddWedgeModes β).mode a z.1 * conj ((oddWedgeModes β).mode a z.2) * W z :=
    hint W hW.measurable hM (fun z hz => hbox (subset_tsupport W hz)) _ _ (hodd a) (hodd a)
  rw [integral_odd_weight (G := fun z => (oddWedgeModes β).mode a z.1 *
    conj ((oddWedgeModes β).mode a z.2)) h1 h2 hG]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := {z : Point × Point | 0 < z.1 1 ∧ 0 < z.2 1})
    (f := fun z => F.mode a z.1 * conj (F.mode a z.2) * oddWeight W z)]
  · have hc1 : Continuous fun x : Point => x 1 := by fun_prop
    refine setIntegral_congr_fun
      ((isOpen_lt continuous_const (hc1.comp continuous_fst)).inter
        (isOpen_lt continuous_const (hc1.comp continuous_snd))).measurableSet fun z hz => ?_
    rw [oddWedgeModes_upper hβ a hz.1.le, oddWedgeModes_upper hβ a hz.2.le]
  intro z hz
  have h0 (x : Point) (hx : ¬0 < x 1) : F.mode a x = 0 := by
    have h := oddWedgeModes_upper hβ a (x := flipCoord 1 x)
      (by rw [flipCoord_apply, if_pos rfl]; linarith [not_lt.mp hx])
    rw [← hF] at h
    change F.mode a x = 0
    by_contra hne
    have hmem' : x ∈ wedgeSet β := by
      change wedgeMode (max β 0) a x ≠ 0 at hne
      rw [max_eq_left hβ.1.le, wedgeMode] at hne
      exact mem_of_indicator_ne_zero hne
    have harg : Complex.arg (planePart x) ∈ Ioo 0 β := hmem'
    have him : (planePart x).im = x 1 := by simp [planePart]
    have h2' : 0 ≤ (planePart x).im := Complex.arg_nonneg_iff.mp harg.1.le
    have h3 : (planePart x).im = 0 := le_antisymm (him.le.trans (not_lt.mp hx)) h2'
    rcases le_or_gt 0 (planePart x).re with hr | hr
    · have h4 : Complex.arg (planePart x) = 0 := Complex.arg_eq_zero_iff.mpr ⟨hr, h3⟩
      linarith [harg.1]
    · have h4 : Complex.arg (planePart x) = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hr, h3⟩
      linarith [harg.2, hβ.2]
  rcases not_and_or.mp hz with h | h
  · rw [h0 z.1 h, zero_mul, zero_mul]
  · rw [h0 z.2 h, map_zero, mul_zero, zero_mul]

/-- **The front of the odd wedge modes at a face.** -/
theorem hasFront_oddWedge {β : ℝ} (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hν : Real.sin (Real.pi * (Real.pi / (2 * β))) ≠ 0)
    (hreg : ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)).Regular)
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {x₀ y₀ : Point}
    (hx : planePart x₀ = (r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I))
    (hy : planePart y₀ = (r' : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) {ℓ : ℝ}
    (hℓ : ℓ = Real.sqrt ((r + r') ^ 2 + (x₀ 2 - y₀ 2) ^ 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ → ℝ, WindowCutoff ρ ℓ ε →
      ∀ b : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ b →
        tsupport b ⊆ Metric.ball ![(x₀ 2 - y₀ 2) / ℓ, 0, 0] ε →
        b =ᶠ[𝓝 ![(x₀ 2 - y₀ 2) / ℓ, 0, 0]] 1 →
        (∀ d : Fin 3 → ℝ, b ![d 0, -d 1, d 2] = b d) →
        (∀ d : Fin 3 → ℝ, b ![d 0, d 1, -d 2] = b d) →
          ∃ δ : ℝ, 0 < δ ∧ HasFront (oddWedgeModes β) (fun s => (ρ s : ℂ))
            (fun k z => frontKernel (Real.pi / β) 0 0 b k z.1 z.2) x₀ y₀ δ := by
  have hβ1 : β ∈ Ioo 0 Real.pi := ⟨hβ.1, by linarith [hβ.2, Real.pi_pos]⟩
  obtain ⟨ε₁, hε₁, h1⟩ := testedWave_faceFront_cross hβ hν hr hr' hx hy hℓ
  obtain ⟨ε₂, hε₂, h2⟩ := rapidNear_faceFront hβ hν hr hr' hx hy hℓ
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ρ hw b hb hbt hbone hb1 hb2 => ?_⟩
  have hw1 : WindowCutoff ρ ℓ ε₁ := ⟨hw.smooth, hw.compact, hw.support.trans
    (Ioo_subset_Ioo (by linarith [min_le_left ε₁ ε₂]) (by linarith [min_le_left ε₁ ε₂])),
    hw.near_one⟩
  have hw2 : WindowCutoff ρ ℓ ε₂ := ⟨hw.smooth, hw.compact, hw.support.trans
    (Ioo_subset_Ioo (by linarith [min_le_right ε₁ ε₂]) (by linarith [min_le_right ε₁ ε₂])),
    hw.near_one⟩
  obtain ⟨δ₁, hδ₁, hbound⟩ :=
    h1 ρ hw1 b hb (hbt.trans (Metric.ball_subset_ball (min_le_left _ _))) hbone
  obtain ⟨hT, -⟩ := h2 ρ hw2 b hb (hbt.trans (Metric.ball_subset_ball (min_le_right _ _))) hbone
  -- a ball about a face point meets the upper half space inside the wedge
  have hnear (p : Point) (s : ℝ) (hs : 0 < s)
      (hp : planePart p = (s : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) :
      ∀ᶠ x in 𝓝 p, 0 < x 1 → x ∈ wedgeSet β := by
    have hps : planePart p = (s : ℂ) := by
      rw [hp, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    have hslit : planePart p ∈ Complex.slitPlane := by
      rw [hps]
      exact Complex.ofReal_mem_slitPlane.mpr hs
    have hcont : ContinuousAt (fun x : Point => Complex.arg (planePart x)) p := by
      have hc : Continuous planePart := by
        unfold planePart
        fun_prop
      exact (Complex.continuousAt_arg hslit).comp hc.continuousAt
    have h0 : Complex.arg (planePart p) = 0 := by rw [hps, Complex.arg_ofReal_of_nonneg hs.le]
    have hlt : ∀ᶠ x in 𝓝 p, Complex.arg (planePart x) < β :=
      hcont.eventually_lt_const (by beta_reduce; rw [h0]; exact hβ.1)
    filter_upwards [hlt] with x hx h1x
    have him : (planePart x).im = x 1 := by simp [planePart]
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr (him ▸ h1x.le)) fun h => ?_, hx⟩
    have h3 := (Complex.arg_eq_zero_iff.mp h.symm).2
    rw [him] at h3
    exact h1x.ne' h3
  obtain ⟨η₁, hη₁, n1⟩ := Metric.eventually_nhds_iff_ball.mp (hnear x₀ r hr hx)
  obtain ⟨η₂, hη₂, n2⟩ := Metric.eventually_nhds_iff_ball.mp (hnear y₀ r' hr' hy)
  let δ : ℝ := min δ₁ (min η₁ η₂)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hη₁ hη₂)
  have hfix (p : Point) (s : ℝ)
      (hp : planePart p = (s : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) :
      flipCoord 1 p = p := by
    have h1 : p 1 = 0 := by
      have h := congrArg Complex.im hp
      simpa [planePart] using h
    ext j
    rw [flipCoord_apply]
    split_ifs with hj
    · rw [hj, h1, neg_zero]
    · rfl
  have hball (p : Point) (hp : flipCoord 1 p = p) (x : Point) (hx : x ∈ Metric.ball p δ) :
      flipCoord 1 x ∈ Metric.ball p δ := by
    rw [Metric.mem_ball] at hx ⊢
    calc dist (flipCoord 1 x) p = dist (flipCoord 1 x) (flipCoord 1 p) := by rw [hp]
      _ = dist x p := (flipCoord 1).dist_map x p
      _ < δ := hx
  refine ⟨δ, hδ, fun N => ?_⟩
  obtain ⟨C, hC⟩ := hbound N
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hC
  refine ⟨4 * |C|, max k₀ 1, by positivity, fun l hl W hW hs => ?_⟩
  have hl1 : 1 ≤ l := (le_max_right _ _).trans hl
  have hWc : HasCompactSupport W :=
    ((isCompact_closedBall x₀ δ).prod (isCompact_closedBall y₀ δ)).of_isClosed_subset
      (isClosed_tsupport W) (hs.trans (prod_mono Metric.ball_subset_closedBall
        Metric.ball_subset_closedBall))
  -- the odd part of the weight
  have c1 : ContDiff ℝ ∞ fun z : Point × Point => (flipCoord 1 z.1, z.2) :=
    ((flipCoord 1).toContinuousLinearEquiv.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have c2 : ContDiff ℝ ∞ fun z : Point × Point => (z.1, flipCoord 1 z.2) :=
    contDiff_fst.prodMk ((flipCoord 1).toContinuousLinearEquiv.contDiff.comp contDiff_snd)
  have hV : ContDiff ℝ ∞ (oddWeight W) :=
    ((hW.sub (hW.comp c1)).sub (hW.comp c2)).add (hW.comp (c1.comp c2))
  have hfx := hfix x₀ r hx
  have hfy := hfix y₀ r' hy
  have hVz : ∀ z, z ∉ Metric.ball x₀ δ ×ˢ Metric.ball y₀ δ → oddWeight W z = 0 := by
    intro z hz
    have h0 (w : Point × Point) (hw : w ∉ Metric.ball x₀ δ ×ˢ Metric.ball y₀ δ) : W w = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hw (hs h)
    have m1 : (flipCoord 1 z.1, z.2) ∉ Metric.ball x₀ δ ×ˢ Metric.ball y₀ δ := fun h => hz
      ⟨by simpa only [flipCoord_flipCoord] using hball x₀ hfx _ h.1, h.2⟩
    have m2 : (z.1, flipCoord 1 z.2) ∉ Metric.ball x₀ δ ×ˢ Metric.ball y₀ δ := fun h => hz
      ⟨h.1, by simpa only [flipCoord_flipCoord] using hball y₀ hfy _ h.2⟩
    have m3 : (flipCoord 1 z.1, flipCoord 1 z.2) ∉ Metric.ball x₀ δ ×ˢ Metric.ball y₀ δ :=
      fun h => hz ⟨by simpa only [flipCoord_flipCoord] using hball x₀ hfx _ h.1,
        by simpa only [flipCoord_flipCoord] using hball y₀ hfy _ h.2⟩
    rw [oddWeight, h0 z hz, h0 _ m1, h0 _ m2, h0 _ m3]
    ring
  have hVs : tsupport (oddWeight W) ⊆ Metric.ball x₀ δ ×ˢ Metric.ball y₀ δ := by
    -- the four reflected supports are compact subsets of the product of balls
    let K : Set (Point × Point) := tsupport W ∪
      (fun z => (flipCoord 1 z.1, z.2)) '' tsupport W ∪
      (fun z => (z.1, flipCoord 1 z.2)) '' tsupport W ∪
      (fun z => (flipCoord 1 z.1, flipCoord 1 z.2)) '' tsupport W
    have hK : IsClosed K := by
      refine (((hWc.isCompact.union (hWc.isCompact.image c1.continuous)).union
        (hWc.isCompact.image c2.continuous)).union
          (hWc.isCompact.image (c1.continuous.comp c2.continuous))).isClosed
    have hsub : support (oddWeight W) ⊆ K := by
      intro z hz
      by_contra h
      have h0 (w : Point × Point) (hw : w ∉ tsupport W) : W w = 0 :=
        image_eq_zero_of_notMem_tsupport hw
      have a0 : z ∉ tsupport W := fun a => h (Or.inl (Or.inl (Or.inl a)))
      have a1 : (flipCoord 1 z.1, z.2) ∉ tsupport W := fun a => h (Or.inl (Or.inl (Or.inr
        ⟨_, a, by simp only [flipCoord_flipCoord]⟩)))
      have a2 : (z.1, flipCoord 1 z.2) ∉ tsupport W := fun a => h (Or.inl (Or.inr
        ⟨_, a, by simp only [flipCoord_flipCoord]⟩))
      have a3 : (flipCoord 1 z.1, flipCoord 1 z.2) ∉ tsupport W := fun a => h (Or.inr
        ⟨_, a, by simp only [flipCoord_flipCoord]⟩)
      exact hz (by rw [oddWeight, h0 _ a0, h0 _ a1, h0 _ a2, h0 _ a3]; ring)
    refine (closure_minimal hsub hK).trans ?_
    rintro z (((h | ⟨w, h, rfl⟩) | ⟨w, h, rfl⟩) | ⟨w, h, rfl⟩)
    · exact hs h
    · exact ⟨hball x₀ hfx _ (hs h).1, (hs h).2⟩
    · exact ⟨(hs h).1, hball y₀ hfy _ (hs h).2⟩
    · exact ⟨hball x₀ hfx _ (hs h).1, hball y₀ hfy _ (hs h).2⟩
  have hVb := hk₀ l ((le_max_left _ _).trans hl) (oddWeight W) hV
    (hVs.trans (prod_mono (Metric.ball_subset_ball (min_le_left _ _))
      (Metric.ball_subset_ball (min_le_left _ _))))
  -- the left side
  have htime (q : ℝ) : ∫ t : ℝ, (ρ t : ℂ) * Complex.exp (Complex.I * (((l - q) * t : ℝ) : ℂ)) =
      timeTest (fun s => (ρ s : ℂ)) l q := by
    simp only [RowEvaluation.timeTest, wave, one_mul]
  have hL : (∫ a, timeTest (fun s => (ρ s : ℂ)) l ((oddWedgeModes β).frequency a) *
      (∫ z : Point × Point, (oddWedgeModes β).mode a z.1 *
        conj ((oddWedgeModes β).mode a z.2) * W z) ∂(oddWedgeModes β).measure) =
      testedWave ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)) ρ
        (oddWeight W) l := by
    unfold testedWave
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    beta_reduce
    rw [integral_odd_modes hβ1 hreg a hW.continuous hWc, htime]
    rfl
  -- the right side
  obtain ⟨o1, o2⟩ := frontKernel_odd_pair (Real.pi / β) hb1 hb2 l
  have hR : ∫ z, frontKernel (Real.pi / β) 0 0 b l z.1 z.2 * W z =
      ∫ z in wedgeSet β ×ˢ wedgeSet β,
        frontKernel (Real.pi / β) 0 0 b l z.1 z.2 * oddWeight W z := by
    have hi : Integrable fun z : Point × Point =>
        frontKernel (Real.pi / β) 0 0 b l z.1 z.2 * W z :=
      ((hT l).mul hW.continuous).integrable_of_hasCompactSupport hWc.mul_left
    rw [integral_odd_weight o1 o2 hi]
    have hc1 : Continuous fun x : Point => x 1 := by fun_prop
    have hQm : MeasurableSet {z : Point × Point | 0 < z.1 1 ∧ 0 < z.2 1} :=
      ((isOpen_lt continuous_const (hc1.comp continuous_fst)).inter
        (isOpen_lt continuous_const (hc1.comp continuous_snd))).measurableSet
    have hWm : MeasurableSet (wedgeSet β) :=
      (LocalModel.isOpen_wedgeSet hβ1.1 hβ1.2.le).measurableSet
    rw [← integral_indicator hQm, ← integral_indicator (hWm.prod hWm)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ Metric.ball x₀ δ ×ˢ Metric.ball y₀ δ
    · have e : z ∈ {z : Point × Point | 0 < z.1 1 ∧ 0 < z.2 1} ↔ z ∈ wedgeSet β ×ˢ wedgeSet β := by
        have up (x : Point) (hx : x ∈ wedgeSet β) : 0 < x 1 := by
          have harg : Complex.arg (planePart x) ∈ Ioo 0 β := hx
          have him : (planePart x).im = x 1 := by simp [planePart]
          refine him ▸ lt_of_le_of_ne (Complex.arg_nonneg_iff.mp harg.1.le) fun h => ?_
          rcases le_or_gt 0 (planePart x).re with hr | hr
          · have h4 : Complex.arg (planePart x) = 0 :=
              Complex.arg_eq_zero_iff.mpr ⟨hr, h.symm⟩
            linarith [harg.1]
          · have h4 : Complex.arg (planePart x) = Real.pi :=
              Complex.arg_eq_pi_iff.mpr ⟨hr, h.symm⟩
            linarith [harg.2, hβ1.2]
        constructor
        · intro h
          exact ⟨n1 _ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz.1)
            h.1, n2 _ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
              hz.2) h.2⟩
        · exact fun h => ⟨up _ h.1, up _ h.2⟩
      by_cases hq : z ∈ wedgeSet β ×ˢ wedgeSet β
      · rw [indicator_of_mem (e.mpr hq), indicator_of_mem hq]
      · rw [indicator_of_notMem (mt e.mp hq), indicator_of_notMem hq]
    · have h0 (s : Set (Point × Point)) : s.indicator (fun w =>
          frontKernel (Real.pi / β) 0 0 b l w.1 w.2 * oddWeight W w) z = 0 :=
        indicator_apply_eq_zero.mpr fun _ => by rw [hVz z hz, mul_zero]
      rw [h0, h0]
  -- the norm of the odd part
  have hN : ∫ z, ‖oddWeight W z‖ ≤ 4 * ∫ z, ‖W z‖ := by
    have i0 : Integrable W := hW.continuous.integrable_of_hasCompactSupport hWc
    obtain ⟨p1, e1⟩ := flip_first
    obtain ⟨p2, e2⟩ := flip_second_point
    have i1 := (p1.integrable_comp_of_integrable i0).norm
    have i2 := (p2.integrable_comp_of_integrable i0).norm
    have i3 := (p2.integrable_comp_of_integrable (p1.integrable_comp_of_integrable i0)).norm
    have v1 := p1.integral_comp e1 (fun z => ‖W z‖)
    have v2 := p2.integral_comp e2 (fun z => ‖W z‖)
    have v3 := (p1.comp p2).integral_comp (e1.comp e2) (fun z => ‖W z‖)
    simp only [comp_apply] at i1 i2 i3 v1 v2 v3
    have k1 := i0.norm.add i1
    have k2 := k1.add i2
    have k3 := k2.add i3
    refine (integral_mono (hV.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro ((isCompact_closedBall x₀ δ).prod (isCompact_closedBall y₀ δ))
        fun z hz => hVz z fun h => hz (prod_mono Metric.ball_subset_closedBall
          Metric.ball_subset_closedBall h))).norm k3 fun z => ?_).trans_eq ?_
    · simp only [oddWeight, Pi.add_apply]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    · simp only [Pi.add_apply]
      rw [integral_add (f := fun z => ‖W z‖ + ‖W (flipCoord 1 z.1, z.2)‖ +
          ‖W (z.1, flipCoord 1 z.2)‖) ((i0.norm.add i1).add i2) i3,
        integral_add (f := fun z => ‖W z‖ + ‖W (flipCoord 1 z.1, z.2)‖) (i0.norm.add i1) i2,
        integral_add i0.norm i1, v1, v2, v3]
      ring
  rw [hL, hR]
  refine hVb.trans ?_
  have hp : (0 : ℝ) ≤ l ^ N := pow_nonneg (by linarith) N
  have h0 : 0 ≤ ∫ z, ‖oddWeight W z‖ := integral_nonneg fun z => norm_nonneg _
  calc C / l ^ N * ∫ z, ‖oddWeight W z‖ ≤ |C| / l ^ N * ∫ z, ‖oddWeight W z‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self C) hp) h0
    _ ≤ |C| / l ^ N * (4 * ∫ z, ‖W z‖) :=
        mul_le_mul_of_nonneg_left hN (div_nonneg (abs_nonneg C) hp)
    _ = 4 * |C| / l ^ N * ∫ z, ‖W z‖ := by ring

end HearingTetrahedra.Wave.RowEvaluation
