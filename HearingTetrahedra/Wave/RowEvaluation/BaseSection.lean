import HearingTetrahedra.Wave.RowEvaluation.DirectionWave
import HearingTetrahedra.Wave.RowEvaluation.SectionChart
import HearingTetrahedra.Wave.RowEvaluation.ShortGap

/-!
# The integral over the first mark in coordinates of the section

The position of the first mark is written with a transverse and a longitudinal coordinate, and
the directions are written in a chart in which the phase is affine in the position. The integral
over the first mark, the directions and the short time becomes the integral of the amplitude of
the marks.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The point with transverse coordinates `y` and longitudinal coordinate `t` in the frame `o`
at `p₀`. The longitudinal direction is the first vector of the frame. -/
def framePoint (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point) (x : Plane × ℝ) : Point :=
  p₀ + (x.2 • o 0 + (x.1 0 • o 1 + x.1 1 • o 2))

/-- The coordinates of a point in the frame. -/
def frameCoord (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ z : Point) : Plane × ℝ :=
  (!₂[⟪z - p₀, o 1⟫, ⟪z - p₀, o 2⟫], ⟪z - p₀, o 0⟫)

/-- The coordinates of a point of the frame. -/
theorem frameCoord_framePoint (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point)
    (x : Plane × ℝ) : frameCoord o p₀ (framePoint o p₀ x) = x := by
  have h (i j : Fin 3) : ⟪o i, o j⟫ = if i = j then 1 else 0 := o.inner_eq_ite i j
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i <;> simp [frameCoord, framePoint, inner_add_left, real_inner_smul_left, h]
  · simp [frameCoord, framePoint, inner_add_left, real_inner_smul_left, h]

/-- A point is determined by its coordinates. -/
theorem framePoint_frameCoord (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ z : Point) :
    framePoint o p₀ (frameCoord o p₀ z) = z := by
  have h := o.sum_repr (z - p₀)
  simp only [Fin.sum_univ_three, o.repr_apply_apply, real_inner_comm (z - p₀)] at h
  have h1 : framePoint o p₀ (frameCoord o p₀ z) = p₀ + (⟪z - p₀, o 0⟫ • o 0 +
      (⟪z - p₀, o 1⟫ • o 1 + ⟪z - p₀, o 2⟫ • o 2)) := rfl
  rw [h1, ← add_assoc (⟪z - p₀, o 0⟫ • o 0), h, add_sub_cancel]

/-- The coordinates are smooth. -/
theorem contDiff_frameCoord (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point) :
    ContDiff ℝ ∞ (frameCoord o p₀) := by
  have h (i : Fin 3) : ContDiff ℝ ∞ fun z : Point => ⟪z - p₀, o i⟫ :=
    (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  refine ContDiff.prodMk ((contDiff_piLp 2).mpr fun i => ?_) (h 0)
  fin_cases i
  · exact h 1
  · exact h 2

/-- The point of the frame depends continuously on the coordinates. -/
theorem continuous_framePoint (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point) :
    Continuous (framePoint o p₀) := by
  have h (i : Fin 2) : Continuous fun x : Plane × ℝ => x.1 i :=
    (EuclideanSpace.proj i).continuous.comp continuous_fst
  exact continuous_const.add ((continuous_snd.smul continuous_const).add
    (((h 0).smul continuous_const).add ((h 1).smul continuous_const)))

/-- The integral over space in the coordinates of a frame. -/
theorem integral_framePoint (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point) {F : Point → ℂ}
    (hF : Continuous F) (hc : HasCompactSupport F) :
    ∫ z, F z = ∫ y : Plane, ∫ t : ℝ, F (framePoint o p₀ (y, t)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have he : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  let T : (Fin 3 → ℝ) → Point := fun v => p₀ + o.repr.symm (WithLp.toLp 2 v)
  have hT : MeasurePreserving T := (measurePreserving_add_left volume p₀).comp
    (o.repr.symm.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin 3)))
  have hTe : MeasurableEmbedding T := (measurableEmbedding_addLeft p₀).comp
    (o.repr.symm.toHomeomorph.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding)
  have h1 (x : ℝ × (Fin 2 → ℝ)) : T (e x) = framePoint o p₀ (WithLp.toLp 2 x.2, x.1) := by
    have h2 : (e x : Fin 3 → ℝ) = ![x.1, x.2 0, x.2 1] := by
      funext i
      fin_cases i <;> rfl
    simp only [T, framePoint, h2, ← o.sum_repr_symm, Fin.sum_univ_three]
    simp [add_assoc]
  have h3 : ∫ z, F z = ∫ x : ℝ × (Fin 2 → ℝ), F (framePoint o p₀ (WithLp.toLp 2 x.2, x.1)) := by
    rw [← hT.integral_comp hTe F, ← he.integral_comp e.measurableEmbedding fun v => F (T v)]
    simp only [h1]
  have hi : Integrable fun x : ℝ × (Fin 2 → ℝ) =>
      F (framePoint o p₀ (WithLp.toLp 2 x.2, x.1)) := by
    have h4 : Integrable F := hF.integrable_of_hasCompactSupport hc
    refine ((he.integrable_comp_emb e.measurableEmbedding).mpr
      ((hT.integrable_comp_emb hTe).mpr h4)).congr (ae_of_all _ fun x => ?_)
    exact congrArg F (h1 x)
  rw [h3]
  refine (integral_prod_symm _ hi).trans ?_
  exact ((PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
      fun y : Plane => ∫ t : ℝ, F (framePoint o p₀ (y, t)))

/-- The order of integration for three variables. -/
private theorem integral_time_first {G : Point × (Dir × ℝ) → ℂ} (hG : Continuous G)
    (hc : HasCompactSupport G) :
    ∫ z, ∫ d, ∫ s, G (z, (d, s)) = ∫ s, ∫ d, ∫ z, G (z, (d, s)) := by
  have hi : Integrable G ((volume : Measure Point).prod (volume : Measure (Dir × ℝ))) :=
    hG.integrable_of_hasCompactSupport hc
  have h1 (z : Point) : ∫ d, ∫ s, G (z, (d, s)) = ∫ q, G (z, q) := by
    refine (integral_prod (fun q => G (z, q)) ?_).symm
    refine (hG.comp (by fun_prop)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (hc.isCompact.image continuous_snd) fun q hq => ?_
    by_contra h0
    exact hq ⟨(z, q), subset_tsupport G h0, rfl⟩
  simp only [h1]
  rw [← integral_prod G hi, integral_prod_symm G hi]
  exact integral_prod_symm (fun q => ∫ z, G (z, q)) hi.integral_prod_right

/-- The integral over the first mark, the directions and the short time in the coordinates of
the section. The integral over the directions is given by a chart `χ` with density `J`, and in
the chart the phase is affine in the position. -/
theorem integral_base_section (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point)
    {ν : Dir → Point} {M : Point × Dir → ℝ} (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M)
    {q : Dir → ℂ} (hq : Continuous q) (hqc : HasCompactSupport q) {χ : Plane × ℝ → Dir}
    {J : Plane × ℝ → ℂ} (hJ : ∀ F : Dir → ℂ, Continuous F → tsupport F ⊆ tsupport q →
      ∫ d, F d = ∫ x, J x * F (χ x)) {Ψ ζ : Plane × ℝ → ℝ}
    (hphase : ∀ x, q (χ x) ≠ 0 → ∀ y t, dirPhase ν M (framePoint o p₀ (y, t))
      (framePoint o p₀ (y, t)) (χ x) = ⟪y, x.1⟫ + t * ζ x + Ψ x)
    {a : Plane → ℂ} (ha : Continuous a) (hac : HasCompactSupport a) {l : ℝ → ℂ}
    (hl : Continuous l) (hlc : HasCompactSupport l) {C : Point → ℂ} (hC : Continuous C)
    (hCc : HasCompactSupport C) {f : ℝ → ℝ} (hf : Continuous f) {b : Point → ℂ}
    (hb : Continuous b) (hbc : HasCompactSupport b) {κ : ℝ → ℂ} (hκ : Continuous κ)
    (hκc : HasCompactSupport κ) (k : ℝ) :
    ∫ z, a (frameCoord o p₀ z).1 * l (frameCoord o p₀ z).2 * ∫ d, (∫ s, κ s *
      (wave k (dirPhase ν M z z d + s) * stepKernel C f (o 0) b s k (frameCoord o p₀ z).2 (ν d))) *
        q d = ∫ s, κ s * (wave k s * ∫ x, wave k (Ψ x) * (J x * q (χ x)) *
          cutAmplitude a l C f (o 0) b ζ (fun x => ν (χ x)) s k x) := by
  let X : Point → ℂ := fun z => a (frameCoord o p₀ z).1 * l (frameCoord o p₀ z).2
  let S : (Point × ℝ) × ℝ → ℂ := fun x => stepKernel C f (o 0) b x.1.2 k x.2 x.1.1
  have hfr : Continuous (frameCoord o p₀) := (contDiff_frameCoord o p₀).continuous
  have hX : Continuous X := (ha.comp (continuous_fst.comp hfr)).mul
    (hl.comp (continuous_snd.comp hfr))
  have hXc : HasCompactSupport X := by
    refine HasCompactSupport.intro ((hac.isCompact.prod hlc.isCompact).image
      (continuous_framePoint o p₀)) fun z hz => ?_
    by_contra h0
    refine hz ⟨frameCoord o p₀ z, ⟨subset_tsupport a fun h => h0 (by simp [X, h]),
      subset_tsupport l fun h => h0 (by simp [X, h])⟩, framePoint_frameCoord o p₀ z⟩
  have hw : Continuous (wave k) := (contDiff_wave k).continuous
  let G : Point × (Dir × ℝ) → ℂ := fun z => X z.1 * (q z.2.1 * (κ z.2.2 *
    (wave k (dirPhase ν M z.1 z.1 z.2.1 + z.2.2) *
      S ((ν z.2.1, z.2.2), (frameCoord o p₀ z.1).2))))
  have hν' := hν.continuous
  have hG : Continuous G := by
    have h1 : Continuous fun z : Point × (Dir × ℝ) => dirPhase ν M z.1 z.1 z.2.1 :=
      continuous_dirPhase_comp hν hM (by fun_prop) (by fun_prop) (by fun_prop)
    have h2 : Continuous fun z : Point × (Dir × ℝ) =>
        stepKernel C f (o 0) b z.2.2 k (frameCoord o p₀ z.1).2 (ν z.2.1) :=
      continuous_stepKernel_comp hC hCc hf (o 0) hb hbc k (hν'.comp (by fun_prop)) (by fun_prop)
        (continuous_snd.comp (hfr.comp continuous_fst))
    exact (hX.comp continuous_fst).mul ((hq.comp (by fun_prop)).mul ((hκ.comp (by fun_prop)).mul
      ((hw.comp (h1.add (by fun_prop))).mul h2)))
  have hGc : HasCompactSupport G := by
    refine HasCompactSupport.intro (hXc.isCompact.prod (hqc.isCompact.prod hκc.isCompact))
      fun z hz => ?_
    by_contra h0
    exact hz ⟨subset_tsupport X fun h => h0 (by simp [G, h]),
      subset_tsupport q fun h => h0 (by simp [G, h]),
        subset_tsupport κ fun h => h0 (by simp [G, h])⟩
  have h1 : ∫ z, X z * ∫ d, (∫ s, κ s * (wave k (dirPhase ν M z z d + s) *
      S ((ν d, s), (frameCoord o p₀ z).2))) * q d = ∫ z, ∫ d, ∫ s, G (z, (d, s)) := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [G, integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun d => mul_comm _ _)
  refine h1.trans ((integral_time_first hG hGc).trans ?_)
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  beta_reduce
  have hslice (d : Dir) : Continuous fun z => G (z, (d, s)) := hG.comp (by fun_prop)
  have hslicec (d : Dir) : HasCompactSupport fun z => G (z, (d, s)) := hXc.mul_right
  have h2 : Continuous fun d => ∫ z, G (z, (d, s)) := by
    have h3 : (fun d => ∫ z, G (z, (d, s))) = fun d => ∫ z in tsupport X, G (z, (d, s)) := by
      funext d
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
      simp [G, image_eq_zero_of_notMem_tsupport hz]
    rw [h3]
    exact continuous_parametric_integral_of_continuous (f := fun d z => G (z, (d, s)))
      (hG.comp (by fun_prop : Continuous fun x : Dir × Point => (x.2, (x.1, s)))) hXc.isCompact
  have h4 : tsupport (fun d => ∫ z, G (z, (d, s))) ⊆ tsupport q :=
    closure_mono fun d hd h => hd (by simp [G, h])
  rw [hJ _ h2 h4, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  by_cases hx : q (χ x) = 0
  · simp [G, hx]
  rw [integral_framePoint o p₀ (hslice _) (hslicec _), cutAmplitude, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  beta_reduce
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [G, X, S, frameCoord_framePoint, hphase x hx y t, wave_add, stepKernel]
  ring

end HearingTetrahedra.Wave.RowEvaluation
