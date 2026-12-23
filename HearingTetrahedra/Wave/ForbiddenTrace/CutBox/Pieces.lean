import HearingTetrahedra.Wave.ForbiddenTrace.CutWord
import HearingTetrahedra.Wave.ForbiddenTrace.TraceReduction
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ParametricIntegral
import HearingTetrahedra.Wave.ForbiddenTrace.CutTraceOrder
import HearingTetrahedra.Wave.ForbiddenTrace.ConicMark
import HearingTetrahedra.Wave.ForbiddenTrace.BoxRecovery
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Cut pieces of a joint test supported in one box

A joint test supported in a unit box is expanded in its Fourier series, the
buffer cutoffs being reinserted in every coordinate. Each Fourier mode is a
cyclic word of position multipliers and spectrally localised half waves, so the
fields `FibreIdentity` and `CutResolution` follow from Parseval at the original
cut, and the crude majorant is summable. The other part of `OperatorBound` is the
bound on the complementary words. -/

noncomputable section
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology InnerProductSpace BigOperators SchwartzMap FourierTransform ContDiff
  ComplexConjugate ENNReal Distributions
open HearingTetrahedra.TetraGram HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.CutBox
open PeriodicTrace ForbiddenArc CutWord

variable {m : ℕ}

/-- Coordinates of positions (three at each mark) and delays. -/
abbrev BoxCoord (m : ℕ) := (Fin (m+1) × Fin 3) ⊕ Fin (m+1)

/-- The coordinate vector of a marked point. -/
def coord (z : MarkedPoint m) : BoxCoord m → ℝ :=
  Sum.elim (fun q => z.1 q.1 q.2) z.2

/-- Marked points as one Euclidean space. -/
def flat : EuclideanSpace ℝ (BoxCoord m) ≃L[ℝ] MarkedPoint m :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (fun i => WithLp.toLp 2 (fun d => y (Sum.inl (i,d))),
        fun j => y (Sum.inr j))
      invFun := fun z => WithLp.toLp 2 (coord z)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun y => by
        refine PiLp.ext (fun q => ?_)
        rcases q with q | q <;> rfl
      right_inv := fun z => rfl }

theorem flat_toLp_coord (z : MarkedPoint m) : flat (WithLp.toLp 2 (coord z)) = z := rfl

theorem continuous_coord (q : BoxCoord m) : Continuous (fun z : MarkedPoint m => coord z q) := by
  rcases q with q | j
  · exact (PiLp.continuous_apply 2 _ q.2).comp ((continuous_apply q.1).comp continuous_fst)
  · exact (continuous_apply j).comp continuous_snd

/-- The test is supported in the open unit box with lower corner `o`. -/
def InBox (o : BoxCoord m → ℝ) (w : MarkedPoint m → ℂ) : Prop :=
  ∀ z ∈ tsupport w, ∀ q, coord z q ∈ Ioo (o q) (o q + 1)

/-- One smooth buffer in every coordinate: supported inside the unit box, with values in
`[0,1]`, and equal to one on the support of the test. One may choose them with supports much
smaller than the box. -/
structure BoxCutoffs (w : MarkedPoint m → ℂ) (_hw : JointTest w)
    (o : BoxCoord m → ℝ) where
  val : BoxCoord m → ℝ → ℝ
  smooth : ∀ q, ContDiff ℝ ∞ (val q)
  compact : ∀ q, HasCompactSupport (val q)
  support : ∀ q, tsupport (val q) ⊆ Ioo (o q) (o q + 1)
  range : ∀ q t, 0 ≤ val q t ∧ val q t ≤ 1
  one : ∀ q, ∀ z ∈ tsupport w, val q (coord z q) = 1

section Test

variable (w : MarkedPoint m → ℂ) (hw : JointTest w) (o : BoxCoord m → ℝ)
  (β : BoxCutoffs w hw o)

/-- The test in Euclidean coordinates. -/
def boxTest : 𝓢(EuclideanSpace ℝ (BoxCoord m), ℂ) :=
  (hw.2.comp_homeomorph (flat (m := m)).toHomeomorph).toSchwartzMap
    (f := w ∘ flat) (hw.1.comp (flat (m := m)).contDiff)

/-- Fourier coefficient of the test in the box. -/
def boxCoefficient (n : BoxCoord m → ℤ) : ℂ :=
  (𝓕 (boxTest w hw)) (integerFrequency n)

/-- One coordinate factor of a Fourier mode, with its buffer. -/
def factor (n : BoxCoord m → ℤ) (q : BoxCoord m) (t : ℝ) : ℂ :=
  (β.val q t : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * n q * t : ℝ) : ℂ))

/-- Position factor at mark `i`. -/
def site (n : BoxCoord m → ℤ) (i : Fin (m+1)) (x : Point) : ℂ :=
  ∏ d : Fin 3, factor w hw o β n (Sum.inl (i,d)) (x d)

/-- The product test of one Fourier mode. -/
def modeTest (n : BoxCoord m → ℤ) (z : MarkedPoint m) : ℂ :=
  (∏ i, site w hw o β n i (z.1 i)) * (∏ j, factor w hw o β n (Sum.inr j) (z.2 j))

theorem norm_factor (n : BoxCoord m → ℤ) (q : BoxCoord m) (t : ℝ) :
    ‖factor w hw o β n q t‖ = β.val q t := by
  rw [factor, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (β.range q t).1]

theorem norm_site_le (n : BoxCoord m → ℤ) (i : Fin (m+1)) (x : Point) :
    ‖site w hw o β n i x‖ ≤ 1 := by
  rw [site, norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun d _ => ?_)
  rw [norm_factor]
  exact (β.range _ _).2

theorem contDiff_factor (n : BoxCoord m → ℤ) (q : BoxCoord m) :
    ContDiff ℝ ∞ (factor w hw o β n q) := by
  have h1 : ContDiff ℝ ∞ (fun t => (β.val q t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (β.smooth q)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => ((2 * Real.pi * n q * t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact h1.mul (contDiff_const.mul h2).cexp

theorem contDiff_site (n : BoxCoord m → ℤ) (i : Fin (m+1)) :
    ContDiff ℝ ∞ (site w hw o β n i) := by
  unfold site
  refine contDiff_prod (fun d _ => (contDiff_factor w hw o β n _).comp ?_)
  exact (EuclideanSpace.proj (𝕜 := ℝ) d).contDiff

/-- The product of all buffers, a joint test dominating every mode. -/
def envelope (z : MarkedPoint m) : ℂ :=
  ∏ q, (β.val q (coord z q) : ℂ)

theorem norm_modeTest (n : BoxCoord m → ℤ) (z : MarkedPoint m) :
    ‖modeTest w hw o β n z‖ = ‖envelope w hw o β z‖ := by
  unfold modeTest envelope site
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [norm_mul, norm_prod, norm_factor, Complex.norm_real,
    Real.norm_of_nonneg (β.range _ _).1, coord, Sum.elim_inl,
    Sum.elim_inr]

theorem jointTest_envelope : JointTest (envelope w hw o β) := by
  constructor
  · unfold envelope
    refine contDiff_prod (fun q _ => Complex.ofRealCLM.contDiff.comp
      ((β.smooth q).comp ?_))
    have h : (fun z : MarkedPoint m => coord z q) =
        fun z => (flat (m := m)).symm z q := rfl
    rw [h]
    exact (EuclideanSpace.proj (𝕜 := ℝ) q).contDiff.comp (flat (m := m)).symm.contDiff
  · have hc : IsCompact ((flat (m := m)) ''
        ((WithLp.toLp 2) '' Set.pi univ (fun q => tsupport (β.val q)))) :=
      ((isCompact_univ_pi fun q => (β.compact q).isCompact).image
        (PiLp.continuous_toLp 2 _)).image (flat (m := m)).continuous
    refine HasCompactSupport.intro hc (fun z hz => ?_)
    have h : ∃ q, coord z q ∉ tsupport (β.val q) := by
      by_contra h
      push Not at h
      exact hz ⟨WithLp.toLp 2 (coord z), ⟨coord z, fun q _ => h q, rfl⟩, flat_toLp_coord z⟩
    obtain ⟨q, hq⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ q)
      (by rw [image_eq_zero_of_notMem_tsupport hq, Complex.ofReal_zero])

/-- Fourier reconstruction of the test, with the buffers reinserted. -/
theorem hasSum_modeTest (z : MarkedPoint m) :
    HasSum (fun n => boxCoefficient w hw n * modeTest w hw o β n z) (w z) := by
  have hbw : envelope w hw o β z * w z = w z := by
    by_cases h : w z = 0
    · rw [h, mul_zero]
    · have hz : z ∈ tsupport w := subset_tsupport w h
      have he : envelope w hw o β z = 1 :=
        Finset.prod_eq_one (fun q _ => by
          rw [β.one q z hz, Complex.ofReal_one])
      rw [he, one_mul]
  have hmode (n : BoxCoord m → ℤ) : modeTest w hw o β n z = envelope w hw o β z *
      UnitAddTorus.mFourier n (fun q => (coord z q : UnitAddCircle)) := by
    have h : modeTest w hw o β n z = ∏ q, factor w hw o β n q (coord z q) := by
      unfold modeTest site
      rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
      rfl
    have hf : UnitAddTorus.mFourier n (fun q => (coord z q : UnitAddCircle)) =
        ∏ q, Complex.exp (Complex.I * ((2 * Real.pi * n q * coord z q : ℝ) : ℂ)) := by
      change (∏ q, fourier (n q) (coord z q : UnitAddCircle)) = _
      refine Finset.prod_congr rfl (fun q _ => ?_)
      rw [fourier_coe_apply]
      congr 1
      push_cast
      ring
    rw [h, hf, envelope, ← Finset.prod_mul_distrib]
    rfl
  by_cases hx : coord z ∈ unitCell o
  · have key := unitCell_reconstruct o (boxTest w hw) (fun x hx => by
      change w (flat (WithLp.toLp 2 x)) = 0
      refine image_eq_zero_of_notMem_tsupport (fun h => hx (fun q => ?_))
      have h1 := β.one q _ h
      have h2 := β.support q (subset_tsupport (β.val q) (Function.mem_support.mpr
        (show β.val q _ ≠ 0 by rw [h1]; exact one_ne_zero)))
      rcases q with q | q <;> exact h2) hx
    have key' := key.mul_left (envelope w hw o β z)
    change HasSum _ (envelope w hw o β z * w z) at key'
    rw [hbw] at key'
    refine key'.congr_fun (fun n => ?_)
    rw [hmode, smul_eq_mul, boxCoefficient]
    ring
  · have h0 : envelope w hw o β z = 0 := by
      obtain ⟨q, hq⟩ := not_forall.mp hx
      refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
      rw [image_eq_zero_of_notMem_tsupport
        (fun h => hq (Ioo_subset_Ioc_self (β.support q h))),
        Complex.ofReal_zero]
    have hz : w z = 0 := by rw [← hbw, h0, zero_mul]
    simp only [hmode, h0, zero_mul, mul_zero, hz]
    exact hasSum_zero

/-- The mode functional of the test is the sum over its Fourier modes. -/
theorem hasSum_cyclicMode_box {f : ℕ → Point → ℂ} (hf : OrthonormalModes f) (freq : ℕ → ℝ)
    (k : ℝ) (ν : Fin (m+1) → ℕ) :
    HasSum (fun n => boxCoefficient w hw n * cyclicMode f freq (modeTest w hw o β n) k ν)
      (cyclicMode f freq w k ν) := by
  let P : MarkedPoint m → ℂ := fun z =>
    modeKernel f ν z.1 * delayPhase (fun j => k - freq (ν j)) z.2
  have hE : Integrable (fun z => envelope w hw o β z * P z) :=
    mode_integrable hf (jointTest_envelope w hw o β) ν _
  have hcoef : Summable (fun n => ‖boxCoefficient w hw n‖) :=
    (integerSamples_summable (boxTest w hw)).norm
  have hcont (n : BoxCoord m → ℤ) : Continuous (modeTest w hw o β n) := by
    unfold modeTest
    refine Continuous.mul (continuous_finsetProd _ fun i _ => ?_)
      (continuous_finsetProd _ fun j _ => ?_)
    · exact (contDiff_site w hw o β n i).continuous.comp
        ((continuous_apply i).comp continuous_fst)
    · exact (contDiff_factor w hw o β n _).continuous.comp
        ((continuous_apply j).comp continuous_snd)
  have hP : AEStronglyMeasurable P := by
    have h1 : ∀ n, AEStronglyMeasurable (f n) MeasureTheory.volume := fun n => (hf.memLp n).1
    have hK : AEStronglyMeasurable (modeKernel f ν) MeasureTheory.volume := by
      unfold modeKernel
      refine Finset.aestronglyMeasurable_fun_prod _ (fun j _ => ?_)
      exact ((h1 _).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_eval
            (μ := fun _ : Fin (m+1) => (MeasureTheory.volume : Measure Point)) (j+1))).mul
        ((h1 _).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_eval
            (μ := fun _ : Fin (m+1) => (MeasureTheory.volume : Measure Point)) j)).star
    have hD : Continuous (delayPhase (fun j => k - freq (ν j))) := by
      unfold delayPhase
      fun_prop
    exact hK.comp_fst.mul (hD.comp continuous_snd).aestronglyMeasurable
  have h := hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume)
    (F := fun n z => boxCoefficient w hw n * (modeTest w hw o β n z * P z))
    (f := fun z => w z * P z)
    (fun n z => ‖boxCoefficient w hw n‖ * ‖envelope w hw o β z * P z‖)
    (fun n => ((hcont n).aestronglyMeasurable.mul hP).const_mul _)
    (fun n => .of_forall fun z => by
      simp only [norm_mul, norm_modeTest, le_refl])
    (.of_forall fun z => hcoef.mul_right _)
    (by
      simp only [tsum_mul_right]
      exact hE.norm.const_mul _)
    (.of_forall fun z => by
      simpa only [mul_assoc] using (hasSum_modeTest w hw o β z).mul_right (P z))
  have h' := h.mul_left (1 / (2 * Real.pi) : ℂ)
  refine h'.congr_fun (fun n => ?_)
  rw [integral_const_mul]
  unfold cyclicMode
  simp only [P]
  ring

/-- The delay window of one gap. -/
def window (j : Fin (m+1)) : 𝓢(ℝ, ℂ) :=
  ((β.compact (Sum.inr j)).comp_left (g := Complex.ofReal)
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (β.smooth (Sum.inr j)))

theorem delayFactor_eq (freq : ℕ → ℝ) (n : BoxCoord m → ℤ) (k : ℝ) (ν : Fin (m+1) → ℕ)
    (j : Fin (m+1)) :
    cyclicDelayFactor freq (fun j => factor w hw o β n (Sum.inr j)) k ν j =
      angularWindow (window w hw o β j)
        (k + 2 * Real.pi * n (Sum.inr j) - freq (ν j)) := by
  rw [angularWindow_eq_integral, cyclicDelayFactor]
  refine integral_congr_ae (.of_forall fun s => ?_)
  change factor w hw o β n (Sum.inr j) s * _ =
    _ * (β.val (Sum.inr j) s : ℂ)
  unfold factor
  rw [mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2
  push_cast
  ring

end Test

private theorem norm_basisEntry_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) (p q : ℕ) :
    ‖⟪b q, A (b p)⟫_ℂ‖ ≤ 1 := by
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
  rw [b.orthonormal.norm_eq_one, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [b.orthonormal.norm_eq_one, mul_one]
  exact hA

/-! ### The operators of one mode -/

variable {U : Opens Point}

private theorem scalarFactor_ae {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hb : ∀ x, ‖c x‖ ≤ 1)
    (g : Physical U) :
    ((physicalScalarFactor U c g : Ambient ℂ) : Point → ℂ) =ᵐ[MeasureTheory.volume]
      fun x => c x * (g : Ambient ℂ) x := by
  have hcm : MemLp c ∞ (MeasureTheory.volume : Measure Point) :=
    memLp_top_of_bound hc.continuous.aestronglyMeasurable 1 (.of_forall hb)
  let M : Ambient ℂ →L[ℂ] Ambient ℂ :=
    (ContinuousLinearMap.lsmul ℂ ℂ).holderL MeasureTheory.volume ∞ 2 2 (hcm.toLp c)
  have hM (u : Ambient ℂ) : (M u : Point → ℂ) =ᵐ[MeasureTheory.volume] fun x => c x * u x := by
    have h : (M u : Point → ℂ) =ᵐ[MeasureTheory.volume]
        fun x => (ContinuousLinearMap.lsmul ℂ ℂ) ((hcm.toLp c : Point → ℂ) x) (u x) :=
      (ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2) (hcm.toLp c) u
    filter_upwards [h, hcm.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    rfl
  have heq : (fun g : Physical U => (physicalScalarFactor U c g : Ambient ℂ)) =
      fun g : Physical U => M (g : Ambient ℂ) := by
    refine (dense_toClosedRange _).equalizer
      (continuous_subtype_val.comp (physicalScalarFactor U c).continuous)
      (M.continuous.comp continuous_subtype_val) (funext fun f => ?_)
    change (physicalScalarFactor U c (testValue U f) : Ambient ℂ) = M (testLp U f)
    rw [(physicalScalarFactor_spec U c hc 1 zero_le_one hb).1]
    change testLp U (smoothScalarTests U c f) = M (testLp U f)
    refine Lp.ext ?_
    have h1 : (testLp U (smoothScalarTests U c f) : Point → ℂ) =ᵐ[MeasureTheory.volume]
        (smoothScalarTests U c f : Point → ℂ) :=
      MemLp.coeFn_toLp ((smoothScalarTests U c f).continuous.memLp_of_hasCompactSupport
        (smoothScalarTests U c f).hasCompactSupport)
    have h2 : (testLp U f : Point → ℂ) =ᵐ[MeasureTheory.volume] (f : Point → ℂ) :=
      MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)
    filter_upwards [h1, h2, hM (testLp U f)] with x e1 e2 e3
    rw [e1, e3, e2, smoothScalarTests_apply U hc]
  rw [congrFun heq g]
  exact hM _

private theorem inner_scalarFactor (B : DirichletEigenbasis U) {c : Point → ℂ}
    (hc : ContDiff ℝ ∞ c) (hb : ∀ x, ‖c x‖ ≤ 1) (p q : ℕ) :
    ⟪B.basis q, physicalScalarFactor U c (B.basis p)⟫_ℂ =
      ∫ x, c x * (eigenModes B p x * conj (eigenModes B q x)) := by
  rw [Submodule.coe_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [scalarFactor_ae hc hb (B.basis p)] with x hx
  rw [hx, RCLike.inner_apply]
  simp only [eigenModes]
  ring

-- The physical space stays opaque below, which keeps instance comparisons cheap.
attribute [local irreducible] testLp physicalScalarFactor

section Pieces

variable (B : DirichletEigenbasis U) (w : MarkedPoint m → ℂ) (hw : JointTest w)
  (o : BoxCoord m → ℝ) (β : BoxCutoffs w hw o)

/-- Position multiplier of one mode on the physical space. -/
def markOp (n : BoxCoord m → ℤ) (i : Fin (m+1)) : Physical U →L[ℂ] Physical U :=
  physicalScalarFactor U (site w hw o β n i)

/-- The spectrally localised half wave of one gap. -/
def gapSymbol (n : BoxCoord m → ℤ) (k : ℝ) (j : Fin (m+1)) : BoundedSymbol ℕ :=
  spareSymbol B (window w hw o β j) (k + 2 * Real.pi * n (Sum.inr j)) (-1)

/-- Mark followed by the half wave of the same index. -/
def stepOp (n : BoxCoord m → ℤ) (k : ℝ) (j : Fin (m+1)) : Physical U →L[ℂ] Physical U :=
  (diagMultiplier B.basis (gapSymbol B w hw o β n k j)).comp (markOp w hw o β n j)

theorem gapSymbol_apply (n : BoxCoord m → ℤ) (k : ℝ) (j : Fin (m+1)) (p : ℕ) :
    gapSymbol B w hw o β n k j p = angularWindow (window w hw o β j)
      (k + 2 * Real.pi * n (Sum.inr j) - eigenFrequency B p) := by
  rw [gapSymbol, spareSymbol_apply, neg_one_mul, ← sub_eq_add_neg]
  rfl

private theorem inner_diag (F : BoundedSymbol ℕ) (p : ℕ) (x : Physical U) :
    ⟪B.basis p, diagMultiplier B.basis F x⟫_ℂ = F p * ⟪B.basis p, x⟫_ℂ := by
  simpa only [B.basis.repr_apply_apply] using repr_diagMultiplier B.basis F x p

theorem inner_stepOp (n : BoxCoord m → ℤ) (k : ℝ) (j : Fin (m+1)) (p q : ℕ) :
    ⟪B.basis q, stepOp B w hw o β n k j (B.basis p)⟫_ℂ =
      gapSymbol B w hw o β n k j q *
        ∫ x, site w hw o β n j x * (eigenModes B p x * conj (eigenModes B q x)) := by
  rw [stepOp, ContinuousLinearMap.comp_apply, inner_diag, markOp,
    inner_scalarFactor B (contDiff_site w hw o β n j) (norm_site_le w hw o β n j)]

theorem cyclicMode_modeTest (n : BoxCoord m → ℤ) (k : ℝ) (ν : Fin (m+1) → ℕ) :
    cyclicMode (eigenModes B) (eigenFrequency B) (modeTest w hw o β n) k ν =
      (1/(2*Real.pi) : ℂ) *
        ∏ i, ⟪B.basis (ν i), stepOp B w hw o β n k i (B.basis (ν (i-1)))⟫_ℂ := by
  have h := cyclicMode_separated_positions_delays (eigenModes B) (eigenFrequency B)
    (site w hw o β n) (fun j => factor w hw o β n (Sum.inr j)) k ν
  refine h.trans ?_
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [inner_stepOp, delayFactor_eq, gapSymbol_apply, mul_comm]
  rfl

/-- A uniform bound for all the multipliers of all modes. -/
def wordBound : ℝ := 1 + ∑ j : Fin (m+1), angularBound (window w hw o β j) 0 0

private theorem bound_nonneg (η : 𝓢(ℝ, ℂ)) (p : ℕ) : 0 ≤ angularBound η 0 p :=
  (mul_nonneg (by positivity) (norm_nonneg _)).trans (angularWindow_decay η p 0)

theorem wordBound_nonneg : 0 ≤ wordBound w hw o β :=
  add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => bound_nonneg _ _)

theorem norm_markOp_le (n : BoxCoord m → ℤ) (i : Fin (m+1)) :
    ‖markOp (U := U) w hw o β n i‖ ≤ 1 :=
  (physicalScalarFactor_spec U _ (contDiff_site w hw o β n i) 1 zero_le_one
    (norm_site_le w hw o β n i)).2

theorem norm_stepOp_le (n : BoxCoord m → ℤ) (k : ℝ) (j : Fin (m+1)) :
    ‖stepOp B w hw o β n k j‖ ≤ wordBound w hw o β := by
  have hF : ‖diagMultiplier B.basis (gapSymbol B w hw o β n k j)‖ ≤
      wordBound w hw o β := by
    refine (norm_diagMultiplier_le _ _).trans (ciSup_le fun p => ?_)
    have h := angularWindow_decay (window w hw o β j) 0
      (k + 2 * Real.pi * n (Sum.inr j) - eigenFrequency B p)
    rw [pow_zero, one_mul] at h
    rw [gapSymbol_apply]
    refine h.trans ?_
    exact (Finset.single_le_sum (f := fun j => angularBound (window w hw o β j) 0 0)
      (fun _ _ => bound_nonneg _ _) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  simpa using mul_le_mul hF (norm_markOp_le w hw o β n j)
    (ContinuousLinearMap.opNorm_nonneg _) (wordBound_nonneg w hw o β)

/-- The Fourier modes, enumerated. -/
def modeIndex (m : ℕ) : ℕ ≃ (BoxCoord m → ℤ) :=
  Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := BoxCoord m → ℤ))

/-- The complementary word of one Fourier mode: every mark and every half wave
except the half wave of the spare gap `t`. It does not depend on the cut. -/
def boxBlock (k : ℝ) (t : Fin (m+1)) (u : ℕ) : Physical U →L[ℂ] Physical U :=
  ((1/(2*Real.pi) : ℂ) * boxCoefficient w hw (modeIndex m u)) •
    complement (stepOp B w hw o β (modeIndex m u) k) (markOp w hw o β (modeIndex m u) t) t

/-- The cut pieces of the box test, with spare gap `t` and original cut `c`. -/
def boxPieces (k : ℝ) (t c : Fin (m+1)) : CutPieces U where
  window _ := window w hw o β t
  shift u := 2 * Real.pi * modeIndex m u (Sum.inr t)
  sign _ := -1
  sheetSign _ := by simp
  entry u i p := ((1/(2*Real.pi) : ℂ) * boxCoefficient w hw (modeIndex m u)) *
    cutEntry B.basis (stepOp B w hw o β (modeIndex m u) k)
      (markOp w hw o β (modeIndex m u) t) t c i p
  block u := boxBlock B w hw o β k t u
  crude u := ‖(1/(2*Real.pi) : ℂ) * boxCoefficient w hw (modeIndex m u)‖ *
    wordBound w hw o β ^ m
  crude_nonneg _ := mul_nonneg (norm_nonneg _) (pow_nonneg (wordBound_nonneg w hw o β) _)

theorem boxPieces_cutResolution (k : ℝ) (t c : Fin (m+1)) :
    (boxPieces B w hw o β k t c).CutResolution B := by
  have key (u p : ℕ) := cutEntry_resolution B.basis
    (T := stepOp B w hw o β (modeIndex m u) k) (A := markOp w hw o β (modeIndex m u) t)
    (wordBound_nonneg w hw o β) (norm_stepOp_le B w hw o β (modeIndex m u) k)
    (norm_markOp_le w hw o β (modeIndex m u) t) t c p
  constructor
  · intro u p J
    change (∑ i ∈ Finset.range J, ‖_ * cutEntry B.basis _ _ t c i p‖) ≤
      ‖_‖ * wordBound w hw o β ^ m
    simp only [norm_mul _ (cutEntry _ _ _ _ _ _ _), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((key u p).1 J) (norm_nonneg _)
  · intro u p
    have h := ((key u p).2.mul_left
      ((1/(2*Real.pi) : ℂ) * boxCoefficient w hw (modeIndex m u))).tendsto_sum_nat
    change Tendsto _ atTop (𝓝 ⟪B.basis p, boxBlock B w hw o β k t u (B.basis p)⟫_ℂ)
    rw [boxBlock, smul_apply, inner_smul_right]
    exact h

theorem boxPieces_norm_block_le (k : ℝ) (t c : Fin (m+1)) (u : ℕ) :
    ‖(boxPieces B w hw o β k t c).block u‖ ≤ (boxPieces B w hw o β k t c).crude u := by
  change ‖boxBlock B w hw o β k t u‖ ≤ _ * wordBound w hw o β ^ m
  rw [boxBlock]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (norm_complement_le (wordBound_nonneg w hw o β)
    (norm_stepOp_le B w hw o β _ k) (norm_markOp_le w hw o β _ t) t) (norm_nonneg _)

/-! ### Summability over the Fourier modes -/

private theorem summable_weighted (N : ℕ) :
    Summable (fun n : BoxCoord m → ℤ =>
      (1 + ‖integerFrequency n‖^2)^N * ‖boxCoefficient w hw n‖) := by
  let g : EuclideanSpace ℝ (BoxCoord m) → ℂ := fun ξ => (((1 + ‖ξ‖^2)^N : ℝ) : ℂ)
  have hg : g.HasTemperateGrowth := by
    have h : (fun ξ : EuclideanSpace ℝ (BoxCoord m) => (1 + ‖ξ‖^2)^N).HasTemperateGrowth :=
      ((Function.HasTemperateGrowth.const 1).add
        (Function.hasTemperateGrowth_norm_sq (H := EuclideanSpace ℝ (BoxCoord m)))).pow N
    exact Complex.ofRealCLM.hasTemperateGrowth.comp h
  let b : 𝓢(EuclideanSpace ℝ (BoxCoord m), ℂ) :=
    𝓕⁻ (SchwartzMap.smulLeftCLM ℂ g (𝓕 (boxTest w hw)))
  have h := (integerSamples_summable b).norm
  refine h.congr (fun n => ?_)
  simp only [b, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, norm_mul, g, Complex.norm_real]
  rw [Real.norm_of_nonneg (by positivity)]
  rfl

private theorem cube_le {k x y : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) (hy : |y| ≤ x) :
    (1 + k + |2 * Real.pi * y|)^3 ≤ (1 + k + 2 * Real.pi)^3 * 4 * (1 + x^2)^2 := by
  have hp := Real.pi_pos
  have h1 : 1 + k + |2 * Real.pi * y| ≤ (1 + k + 2 * Real.pi) * (1 + x) := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)]
    have h := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2 * Real.pi by positivity)
    have h2 := mul_nonneg hk hx
    nlinarith
  have h2 : (1 + x)^3 ≤ 4 * (1 + x^2)^2 := by
    have ha : (1 + x)^2 ≤ 2 * (1 + x^2) := by nlinarith [sq_nonneg (x - 1)]
    have hb : 1 + x ≤ 2 * (1 + x^2) := by nlinarith [sq_nonneg (x - 1)]
    calc (1 + x)^3 = (1 + x)^2 * (1 + x) := by ring
      _ ≤ (2 * (1 + x^2)) * (2 * (1 + x^2)) :=
        mul_le_mul ha hb (by positivity) (by positivity)
      _ = _ := by ring
  refine (pow_le_pow_left₀ (by positivity) h1 3).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

private theorem coordinate_le (n : BoxCoord m → ℤ) (q : BoxCoord m) :
    |(n q : ℝ)| ≤ ‖integerFrequency n‖ :=
  PiLp.norm_apply_le (integerFrequency n) q

private theorem countingFactor_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ countingFactor A := by
  unfold countingFactor
  have : 0 ≤ ∑' n : ℕ, 1/(n:ℝ)^2 := tsum_nonneg (fun _ => by positivity)
  positivity

/-- The crude majorant pays the cubic nuclear price of the spare. -/
theorem boxPieces_summable_crude {r k : ℝ} (hr : 0 < r) (hk : 0 ≤ k) (t c : Fin (m+1)) :
    Summable (fun u => (boxPieces B w hw o β k t c).cubic r k u *
      (boxPieces B w hw o β k t c).crude u) := by
  let K : ℝ := countingFactor ((12*r)^3) * ((1 + k + 2 * Real.pi)^3 * 4) *
    angularBound (window w hw o β t) 0 6 * ‖(1/(2*Real.pi) : ℂ)‖ *
    wordBound w hw o β ^ m
  have hs := ((summable_weighted w hw 2).comp_injective (modeIndex m).injective).mul_left K
  have hC := countingFactor_nonneg (show 0 ≤ (12*r)^3 by positivity)
  have hb := bound_nonneg (window w hw o β t) 6
  have hM := wordBound_nonneg w hw o β
  refine .of_nonneg_of_le (fun u => ?_) (fun u => ?_) hs
  · exact mul_nonneg (mul_nonneg (mul_nonneg hC
      (pow_nonneg (add_nonneg (add_nonneg zero_le_one hk) (abs_nonneg _)) _)) hb)
      ((boxPieces B w hw o β k t c).crude_nonneg u)
  · change countingFactor ((12*r)^3) *
        (1 + k + |2 * Real.pi * modeIndex m u (Sum.inr t)|)^3 *
        angularBound (window w hw o β t) 0 6 *
        (‖(1/(2*Real.pi) : ℂ) * boxCoefficient w hw (modeIndex m u)‖ *
          wordBound w hw o β ^ m) ≤
      K * ((1 + ‖integerFrequency (modeIndex m u)‖^2)^2 *
        ‖boxCoefficient w hw (modeIndex m u)‖)
    have h := cube_le hk (norm_nonneg (integerFrequency (modeIndex m u)))
      (coordinate_le (modeIndex m u) (Sum.inr t))
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h hC) hb) (by positivity)).trans (le_of_eq ?_)
    simp only [K]
    ring

/-- The fibres of the trace at the original cut. -/
theorem boxPieces_fibreIdentity (hU : Bornology.IsBounded (U : Set Point)) {r : ℝ}
    (hr : 0 < r) (hsub : (U : Set Point) ⊆ Metric.closedBall 0 r) {k : ℝ} (hk : 0 ≤ k)
    (t c : Fin (m+1)) : (boxPieces B w hw o β k t c).FibreIdentity B k w c := by
  classical
  intro i
  -- absolute diagonals of all gap symbols
  let G : (BoxCoord m → ℤ) → ℕ → ℝ := fun n q => ∑ j, ‖gapSymbol B w hw o β n k j q‖
  have hspare (n : BoxCoord m → ℤ) (j : Fin (m+1)) :=
    spare_mass_and_expansion hU hr hsub B (window w hw o β j) k
      (2 * Real.pi * n (Sum.inr j)) hk (ε := -1) (by simp)
  have hgs (n : BoxCoord m → ℤ) (j : Fin (m+1)) :
      Summable (fun q => ‖gapSymbol B w hw o β n k j q‖) := (hspare n j).1
  have hGs (n : BoxCoord m → ℤ) : Summable (G n) := summable_sum (fun j _ => hgs n j)
  have hG0 (n : BoxCoord m → ℤ) (q : ℕ) : 0 ≤ G n q :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hle (n : BoxCoord m → ℤ) (j : Fin (m+1)) (q : ℕ) :
      ‖gapSymbol B w hw o β n k j q‖ ≤ G n q :=
    Finset.single_le_sum (f := fun j => ‖gapSymbol B w hw o β n k j q‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  let K : ℝ := ∑ j : Fin (m+1), countingFactor ((12*r)^3) * ((1 + k + 2 * Real.pi)^3 * 4) *
    angularBound (window w hw o β j) 0 6
  have hC := countingFactor_nonneg (show 0 ≤ (12*r)^3 by positivity)
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg hC (by positivity)) (bound_nonneg _ _)
  have hH (n : BoxCoord m → ℤ) : ∑' q, G n q ≤ K * (1 + ‖integerFrequency n‖^2)^2 := by
    rw [show (∑' q, G n q) = ∑ j, ∑' q, ‖gapSymbol B w hw o β n k j q‖ from
      Summable.tsum_finsetSum (fun j _ => hgs n j), Finset.sum_mul]
    refine Finset.sum_le_sum (fun j _ => ?_)
    refine (hspare n j).2.1.trans ?_
    have h := cube_le hk (norm_nonneg (integerFrequency n)) (coordinate_le n (Sum.inr j))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hC)
      (bound_nonneg _ _)).trans (le_of_eq ?_)
    ring
  let z : (BoxCoord m → ℤ) → ℂ := fun n => (1/(2*Real.pi) : ℂ) * boxCoefficient w hw n
  let M : (BoxCoord m → ℤ) → (Fin (m+1) → ℕ) → ℂ := fun n ν =>
    ∏ j, ⟪B.basis (ν j), stepOp B w hw o β n k j (B.basis (ν (j-1)))⟫_ℂ
  have hMG (n : BoxCoord m → ℤ) (ν : Fin (m+1) → ℕ) : ‖M n ν‖ ≤ ∏ j, G n (ν j) := by
    rw [norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => ?_)
    rw [inner_stepOp, norm_mul]
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (hle n j (ν j))
    rw [← inner_scalarFactor B (contDiff_site w hw o β n j) (norm_site_le w hw o β n j)]
    exact norm_basisEntry_le B.basis _ (norm_markOp_le w hw o β n j) _ _
  -- joint summability of the mode series and the Fourier series
  let F : (BoxCoord m → ℤ) × (Fin (m+1) → ℕ) → ℂ := fun x =>
    if x.2 c = i then z x.1 * M x.1 x.2 else 0
  have hF : Summable F := by
    let E : (BoxCoord m → ℤ) × (Fin (m+1) → ℕ) → ℝ := fun x => ‖z x.1‖ * ∏ j, G x.1 (x.2 j)
    have hE0 : 0 ≤ E := fun x => mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ => hG0 _ _)
    have hE : Summable E := by
      refine (summable_prod_of_nonneg hE0).mpr ⟨fun n => ?_, ?_⟩
      · change Summable (fun ν : Fin (m+1) → ℕ => ‖z n‖ * ∏ j, G n (ν j))
        exact (prodModes (hG0 n) (hGs n) (m+1)).1.mul_left _
      · have hs := (summable_weighted w hw (2*(m+1))).mul_left
          (‖(1/(2*Real.pi) : ℂ)‖ * K^(m+1))
        refine .of_nonneg_of_le (fun n => tsum_nonneg fun ν => hE0 (n,ν)) (fun n => ?_) hs
        change (∑' ν : Fin (m+1) → ℕ, ‖z n‖ * ∏ j, G n (ν j)) ≤ _
        rw [tsum_mul_left]
        refine (mul_le_mul_of_nonneg_left (((prodModes (hG0 n) (hGs n) (m+1)).2).trans
          (pow_le_pow_left₀ (tsum_nonneg (hG0 n)) (hH n) (m+1)))
          (norm_nonneg _)).trans (le_of_eq ?_)
        simp only [z, norm_mul]
        rw [mul_pow, ← pow_mul]
        ring
    refine Summable.of_norm_bounded (f := F) hE (fun x => ?_)
    simp only [F]
    split
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hMG _ _) (norm_nonneg _)
    · rw [norm_zero]
      exact hE0 x
  have hrow (ν : Fin (m+1) → ℕ) : HasSum (fun n => F (n,ν))
      (if ν c = i then cyclicMode (eigenModes B) (eigenFrequency B) w k ν else 0) := by
    by_cases h : ν c = i
    · simp only [F, h, if_true]
      refine (hasSum_cyclicMode_box w hw o β (orthonormal_eigenModes B) (eigenFrequency B)
        k ν).congr_fun (fun n => ?_)
      rw [cyclicMode_modeTest]
      simp only [z, M]
      ring
    · simp only [F, h, if_false]
      exact hasSum_zero
  have hcol (n : BoxCoord m → ℤ) : HasSum (fun ν => F (n,ν))
      (z n * ∑' p, gapSymbol B w hw o β n k t p *
        cutEntry B.basis (stepOp B w hw o β n k) (markOp w hw o β n t) t c i p) := by
    have h := (hasSum_fibre B.basis (T := stepOp B w hw o β n k) (G := G n)
      (fun j p q => by
        rw [inner_stepOp, norm_mul]
        refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (hle n j q)
        rw [← inner_scalarFactor B (contDiff_site w hw o β n j) (norm_site_le w hw o β n j)]
        exact norm_basisEntry_le B.basis _ (norm_markOp_le w hw o β n j) _ _)
      (hG0 n) (hGs n) t c (markOp w hw o β n t) (fun p => gapSymbol B w hw o β n k t p)
      (fun p x => inner_diag B _ p _) i).mul_left (z n)
    refine h.congr_fun (fun ν => ?_)
    simp only [F, M]
    split
    · rfl
    · rw [mul_zero]
  have hsum1 := ((Equiv.prodComm _ _).hasSum_iff.mpr hF.hasSum).prod_fiberwise
    (fun ν => hrow ν)
  have hsum2 := hF.hasSum.prod_fiberwise hcol
  -- the double series over modes and spare eigenfunctions
  let d := boxPieces B w hw o β k t c
  let Φ : ℕ × ℕ → ℂ := fun p => d.symbol B k p.1 p.2 * d.entry p.1 i p.2
  have hΦ (u p : ℕ) : Φ (u,p) = z (modeIndex m u) *
      (gapSymbol B w hw o β (modeIndex m u) k t p *
        cutEntry B.basis (stepOp B w hw o β (modeIndex m u) k)
          (markOp w hw o β (modeIndex m u) t) t c i p) := by
    change gapSymbol B w hw o β (modeIndex m u) k t p * (z (modeIndex m u) * _) = _
    ring
  have hcut (u p : ℕ) : ‖cutEntry B.basis (stepOp B w hw o β (modeIndex m u) k)
      (markOp w hw o β (modeIndex m u) t) t c i p‖ ≤ wordBound w hw o β ^ m := by
    have h := (cutEntry_resolution B.basis
      (T := stepOp B w hw o β (modeIndex m u) k) (A := markOp w hw o β (modeIndex m u) t)
      (wordBound_nonneg w hw o β) (norm_stepOp_le B w hw o β (modeIndex m u) k)
      (norm_markOp_le w hw o β (modeIndex m u) t) t c p).1 (i+1)
    refine le_trans ?_ h
    exact Finset.single_le_sum (f := fun l => ‖cutEntry B.basis _ _ t c l p‖)
      (fun _ _ => norm_nonneg _) (Finset.self_mem_range_succ i)
  have hΦs : Summable Φ := by
    have hM := wordBound_nonneg w hw o β
    let E : ℕ × ℕ → ℝ := fun x => ‖z (modeIndex m x.1)‖ *
      (G (modeIndex m x.1) x.2 * wordBound w hw o β ^ m)
    have hE0 : 0 ≤ E := fun x => mul_nonneg (norm_nonneg _)
      (mul_nonneg (hG0 _ _) (pow_nonneg hM _))
    have hE : Summable E := by
      refine (summable_prod_of_nonneg hE0).mpr ⟨fun u => ?_, ?_⟩
      · change Summable (fun p => ‖z (modeIndex m u)‖ *
          (G (modeIndex m u) p * wordBound w hw o β ^ m))
        exact ((hGs (modeIndex m u)).mul_right _).mul_left _
      · have hs := ((summable_weighted w hw 2).comp_injective (modeIndex m).injective).mul_left
          (‖(1/(2*Real.pi) : ℂ)‖ * (K * wordBound w hw o β ^ m))
        refine .of_nonneg_of_le (fun u => tsum_nonneg fun p => hE0 (u,p)) (fun u => ?_) hs
        change (∑' p, ‖z (modeIndex m u)‖ *
          (G (modeIndex m u) p * wordBound w hw o β ^ m)) ≤ _
        rw [tsum_mul_left, tsum_mul_right]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hH _)
          (pow_nonneg hM _)) (norm_nonneg _)).trans (le_of_eq ?_)
        simp only [z, norm_mul, Function.comp_apply]
        ring
    refine Summable.of_norm_bounded (f := Φ) hE (fun x => ?_)
    obtain ⟨u, p⟩ := x
    rw [hΦ u p]
    change ‖z (modeIndex m u) * (gapSymbol B w hw o β (modeIndex m u) k t p *
        cutEntry B.basis (stepOp B w hw o β (modeIndex m u) k)
          (markOp w hw o β (modeIndex m u) t) t c i p)‖ ≤
      ‖z (modeIndex m u)‖ * (G (modeIndex m u) p * wordBound w hw o β ^ m)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul (hle (modeIndex m u) t p) (hcut u p) (norm_nonneg _) (hG0 _ _)
  have hsum3 := hΦs.hasSum.prod_fiberwise (g := fun u => z (modeIndex m u) *
      ∑' p, gapSymbol B w hw o β (modeIndex m u) k t p *
        cutEntry B.basis (stepOp B w hw o β (modeIndex m u) k)
          (markOp w hw o β (modeIndex m u) t) t c i p) (fun u => by
    have hinner : Summable (fun p => gapSymbol B w hw o β (modeIndex m u) k t p *
        cutEntry B.basis (stepOp B w hw o β (modeIndex m u) k)
          (markOp w hw o β (modeIndex m u) t) t c i p) := by
      refine .of_norm_bounded ((hGs (modeIndex m u)).mul_right (wordBound w hw o β ^ m))
        (fun p => ?_)
      rw [norm_mul]
      exact mul_le_mul (hle _ t _) (hcut _ _) (norm_nonneg _) (hG0 _ _)
    exact (hinner.hasSum.mul_left _).congr_fun (fun p => hΦ u p))
  have hsum4 := (modeIndex m).hasSum_iff.mpr hsum2
  change (∑' ν : Fin (m+1) → ℕ,
    if ν c = i then cyclicMode (eigenModes B) (eigenFrequency B) w k ν else 0) = ∑' p, Φ p
  rw [hsum1.tsum_eq, hsum3.unique hsum4]

/-- The complementary words are small at the chosen spare gap. The statement does not
mention the original cut. It is meant for a word that has been refined, with the
spare chosen away from a pair of incompatible flights. -/
def BoxBlockBound (k : ℝ) (t : Fin (m+1)) (r : ℝ) (N : ℕ) (b : ℝ) : Prop :=
  (∑' u, (countingFactor ((12*r)^3) *
      (1 + k + |2 * Real.pi * modeIndex m u (Sum.inr t)|)^3 *
      angularBound (window w hw o β t) 0 6) * ‖boxBlock B w hw o β k t u‖) * k^N ≤ b

theorem boxPieces_operatorBound {r k : ℝ} (hr : 0 < r) (hk : 0 ≤ k) (t c : Fin (m+1))
    {N : ℕ} {b : ℝ} (h : BoxBlockBound B w hw o β k t r N b) :
    (boxPieces B w hw o β k t c).OperatorBound r k N b := by
  have hs := boxPieces_summable_crude B w hw o β hr hk t c
  refine ⟨hs, ?_, h⟩
  have h0 (u : ℕ) : 0 ≤ (boxPieces B w hw o β k t c).cubic r k u :=
    mul_nonneg (mul_nonneg (countingFactor_nonneg (by positivity))
      (pow_nonneg (add_nonneg (add_nonneg zero_le_one hk) (abs_nonneg _)) _))
      (bound_nonneg _ _)
  exact .of_nonneg_of_le (fun u => mul_nonneg (h0 u) (ContinuousLinearMap.opNorm_nonneg _))
    (fun u => mul_le_mul_of_nonneg_left (boxPieces_norm_block_le B w hw o β k t c u) (h0 u)) hs

/-- The trace limit of a box test is controlled by the complementary words. -/
theorem box_trace_bound (hU : Bornology.IsBounded (U : Set Point)) {r : ℝ} (hr : 0 < r)
    (hsub : (U : Set Point) ⊆ Metric.closedBall 0 r) {k : ℝ} (hk : 1 ≤ k)
    (hs : Summable (cyclicMode (eigenModes B) (eigenFrequency B) w k))
    (t c : Fin (m+1)) {N : ℕ} {b : ℝ} (h : BoxBlockBound B w hw o β k t r N b) (T : ℂ)
    (hT : Tendsto (cutTrace (eigenModes B) (eigenFrequency B) w k c) atTop (𝓝 T)) :
    ‖T‖ * k^N ≤ b := by
  have hk0 : 0 ≤ k := le_trans zero_le_one hk
  exact (boxPieces B w hw o β k t c).limit_bound B k hr hU hsub hk w c N b hs
    (boxPieces_fibreIdentity B w hw o β hU hr hsub hk0 t c)
    (boxPieces_cutResolution B w hw o β k t c)
    (boxPieces_operatorBound B w hw o β hr hk0 t c h) T hT

end Pieces

end HearingTetrahedra.Wave.ForbiddenTrace.CutBox
