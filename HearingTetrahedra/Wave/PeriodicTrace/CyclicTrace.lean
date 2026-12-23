import HearingTetrahedra.Wave.HalfSeries
import HearingTetrahedra.Dirichlet.MinMax.Eigenvalues
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The marked cyclic trace with a joint weight

For a smooth compactly supported weight on the positions `x_0, …, x_m` and the delays
`s_0, …, s_m`, the cyclic product of half-wave groups `exp (-i s_j √Δ)`, multiplied by the
weight and integrated against `exp (i k (s_0 + … + s_m))`, is written in an orthonormal family
of modes. The series over all mode vectors converges absolutely, so the trace is linear in the
weight.
-/

noncomputable section

open Filter Complex MeasureTheory
open scoped Topology ContDiff ComplexConjugate
open HearingTetrahedra.TetraGram

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- Positions and delays of a cyclic word with `m + 1` marks. -/
abbrev MarkedPoint (m : ℕ) := (Fin (m + 1) → Point) × (Fin (m + 1) → ℝ)

/-- A smooth compactly supported joint weight. -/
def JointTest {m : ℕ} (w : MarkedPoint m → ℂ) : Prop :=
  ContDiff ℝ ∞ w ∧ HasCompactSupport w

/-- The spatial factor of one mode vector: a mode enters at one mark and leaves
at the next, cyclically. -/
def modeKernel {m : ℕ} (f : ℕ → Point → ℂ) (n : Fin (m + 1) → ℕ)
    (x : Fin (m + 1) → Point) : ℂ :=
  ∏ j, f (n j) (x (j + 1)) * conj (f (n j) (x j))

/-- The oscillation with one real frequency for each delay. -/
def delayPhase {m : ℕ} (l : Fin (m + 1) → ℝ) (s : Fin (m + 1) → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((∑ j, l j * s j : ℝ) : ℂ))

/-- One term of the marked cyclic trace. -/
def cyclicMode {m : ℕ} (f : ℕ → Point → ℂ) (freq : ℕ → ℝ) (w : MarkedPoint m → ℂ) (k : ℝ)
    (n : Fin (m + 1) → ℕ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ z : MarkedPoint m,
    w z * (modeKernel f n z.1 * delayPhase (fun j => k - freq (n j)) z.2)

/-- The marked cyclic trace of a family of modes with frequencies `freq`. -/
def cyclicTrace {m : ℕ} (f : ℕ → Point → ℂ) (freq : ℕ → ℝ) (w : MarkedPoint m → ℂ) (k : ℝ) : ℂ :=
  ∑' n : Fin (m + 1) → ℕ, cyclicMode f freq w k n

/-- Orthonormal square-integrable modes. -/
structure OrthonormalModes (f : ℕ → Point → ℂ) : Prop where
  /-- Square integrability. -/
  memLp : ∀ n, MemLp (f n) 2 volume
  /-- Orthonormality. -/
  orth : ∀ a b, ∫ x, f a x * conj (f b x) = if a = b then 1 else 0

variable {m : ℕ}

/-- The derivative of a joint weight in one delay. -/
def delayDeriv (j : Fin (m + 1)) (w : MarkedPoint m → ℂ) (z : MarkedPoint m) : ℂ :=
  fderiv ℝ w z (0, Pi.single j 1)

/-- Delay derivatives preserve joint tests. -/
theorem JointTest.delayDeriv {w : MarkedPoint m → ℂ} (h : JointTest w) (j : Fin (m + 1)) :
    JointTest (delayDeriv j w) :=
  ⟨(h.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    h.2.fderiv_apply (𝕜 := ℝ) _⟩

/-- Joint tests are closed under subtraction. -/
theorem JointTest.sub {w u : MarkedPoint m → ℂ} (h : JointTest w) (h' : JointTest u) :
    JointTest (fun z => w z - u z) := by
  refine ⟨h.1.sub h'.1, ?_⟩
  have := h.2.add (h'.2.neg)
  simpa [sub_eq_add_neg, Pi.add_def] using! this

/-- Joint tests are closed under addition. -/
theorem JointTest.add {w u : MarkedPoint m → ℂ} (h : JointTest w) (h' : JointTest u) :
    JointTest (fun z => w z + u z) :=
  ⟨h.1.add h'.1, h.2.add h'.2⟩

private theorem slice_zero {w : MarkedPoint m → ℂ} {x : Fin (m + 1) → Point}
    {s : Fin (m + 1) → ℝ} (hs : s ∉ Prod.snd '' tsupport w) : w (x, s) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => hs ⟨_, h, rfl⟩

private theorem slice_compact {w : MarkedPoint m → ℂ} (h : JointTest w)
    (x : Fin (m + 1) → Point) : HasCompactSupport (fun s => w (x, s)) :=
  HasCompactSupport.intro (h.2.isCompact.image continuous_snd) fun _ hs => slice_zero hs

private theorem slice_continuous {w : MarkedPoint m → ℂ} (h : JointTest w)
    (x : Fin (m + 1) → Point) : Continuous (fun s => w (x, s)) :=
  h.1.continuous.comp (by fun_prop)

private theorem phase_hasFDerivAt (l s : Fin (m + 1) → ℝ) :
    HasFDerivAt (delayPhase l) (delayPhase l s • (Complex.I • Complex.ofRealCLM.comp
      (∑ j, l j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j))) s := by
  let p : (Fin (m + 1) → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp
    (∑ j, l j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j)
  have h := ((p.hasFDerivAt (x := s)).const_mul Complex.I).cexp
  have hp (u) : p u = ((∑ j, l j * u j : ℝ) : ℂ) := by
    simp [p]
  have he : delayPhase l = fun u => Complex.exp (Complex.I * p u) := by
    funext u
    rw [hp, delayPhase]
  rw [he]
  exact h

private theorem phase_continuous (l : Fin (m + 1) → ℝ) : Continuous (delayPhase l) := by
  unfold delayPhase
  fun_prop

private theorem phase_fderiv (l s : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    fderiv ℝ (delayPhase l) s (Pi.single j 1) = Complex.I * l j * delayPhase l s := by
  rw [(phase_hasFDerivAt l s).fderiv]
  simp [Pi.single_apply]
  ring

private theorem norm_phase (l s : Fin (m + 1) → ℝ) : ‖delayPhase l s‖ = 1 := by
  rw [delayPhase, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The delay integral at fixed positions. -/
private def delayIntegral (w : MarkedPoint m → ℂ) (l : Fin (m + 1) → ℝ)
    (x : Fin (m + 1) → Point) : ℂ :=
  ∫ s, w (x, s) * delayPhase l s

private theorem slice_integrable {w : MarkedPoint m → ℂ} (h : JointTest w)
    (l : Fin (m + 1) → ℝ) (x : Fin (m + 1) → Point) :
    Integrable (fun s => w (x, s) * delayPhase l s) :=
  ((slice_continuous h x).mul (phase_continuous l)).integrable_of_hasCompactSupport
    (slice_compact h x).mul_right

private theorem delayIntegral_deriv {w : MarkedPoint m → ℂ} (h : JointTest w)
    (l : Fin (m + 1) → ℝ) (x : Fin (m + 1) → Point) (j : Fin (m + 1)) :
    delayIntegral (delayDeriv j w) l x = -(Complex.I * l j) * delayIntegral w l x := by
  have hd (s : Fin (m + 1) → ℝ) :
      HasFDerivAt (fun s => w (x, s)) ((fderiv ℝ w (x, s)).comp
        (ContinuousLinearMap.inr ℝ (Fin (m + 1) → Point) (Fin (m + 1) → ℝ))) s := by
    have h1 := ((h.1.differentiable (by simp)) (x, s)).hasFDerivAt
    exact h1.comp s (hasFDerivAt_prodMk_right x s)
  have hf (s : Fin (m + 1) → ℝ) : fderiv ℝ (fun s => w (x, s)) s (Pi.single j 1) =
      delayDeriv j w (x, s) := by
    rw [(hd s).fderiv]
    simp [delayDeriv]
  have h1 := slice_integrable (h.delayDeriv j) l x
  have h0 := slice_integrable h l x
  have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := delayPhase l) (g := fun s => w (x, s)) (v := Pi.single j 1)
    ((h0.const_mul (Complex.I * l j)).congr (.of_forall fun s => by
      simp only [phase_fderiv]
      ring))
    (h1.congr (.of_forall fun s => by
      simp only [hf]
      ring))
    (h0.congr (.of_forall fun s => mul_comm _ _))
    (fun s _ => (phase_hasFDerivAt l s).differentiableAt) (fun s _ => (hd s).differentiableAt)
  simp only [hf, phase_fderiv] at hb
  unfold delayIntegral
  rw [← integral_const_mul]
  calc
    _ = ∫ s, delayPhase l s * delayDeriv j w (x, s) := by
      congr 1
      funext s
      ring
    _ = _ := by
      rw [hb, ← integral_neg]
      congr 1
      funext s
      ring

private theorem delayIntegral_sharpen {w : MarkedPoint m → ℂ} (h : JointTest w)
    (l : Fin (m + 1) → ℝ) (x : Fin (m + 1) → Point) (j : Fin (m + 1)) :
    delayIntegral (fun z => w z - delayDeriv j (delayDeriv j w) z) l x =
      ((1 + l j ^ 2 : ℝ) : ℂ) * delayIntegral w l x := by
  have h1 := slice_integrable h l x
  have h2 := slice_integrable ((h.delayDeriv j).delayDeriv j) l x
  have h3 : delayIntegral (fun z => w z - delayDeriv j (delayDeriv j w) z) l x =
      delayIntegral w l x - delayIntegral (delayDeriv j (delayDeriv j w)) l x := by
    unfold delayIntegral
    rw [← integral_sub h1 h2]
    congr 1
    funext s
    ring
  rw [h3, delayIntegral_deriv (h.delayDeriv j), delayIntegral_deriv h]
  push_cast
  linear_combination (l j : ℂ) ^ 2 * delayIntegral w l x * (-Complex.I_sq)

private theorem exists_test_bound {w : MarkedPoint m → ℂ} (h : JointTest w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖w z‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.2.exists_bound_of_continuous h.1.continuous
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

private theorem delayIntegral_decay (L : List (Fin (m + 1))) : ∀ {w : MarkedPoint m → ℂ},
    JointTest w → ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Fin (m + 1) → ℝ) (x : Fin (m + 1) → Point),
      (L.map (fun j => 1 + l j ^ 2)).prod * ‖delayIntegral w l x‖ ≤ C := by
  induction L with
  | nil =>
    intro w h
    obtain ⟨M, hM, hb⟩ := exists_test_bound h
    let S : Set (Fin (m + 1) → ℝ) := Prod.snd '' tsupport w
    have hS : IsCompact S := h.2.isCompact.image continuous_snd
    refine ⟨M * volume.real S, by positivity, fun l x => ?_⟩
    rw [List.map_nil, List.prod_nil, one_mul, delayIntegral,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun s hs => by
        rw [slice_zero hs, zero_mul])]
    apply norm_setIntegral_le_of_norm_le_const hS.measure_lt_top
    intro s _
    rw [norm_mul, norm_phase, mul_one]
    exact hb _
  | cons j L ih =>
    intro w h
    obtain ⟨C, hC, hb⟩ := ih (h.sub ((h.delayDeriv j).delayDeriv j))
    refine ⟨C, hC, fun l x => ?_⟩
    have := hb l x
    rw [delayIntegral_sharpen h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at this
    rw [List.map_cons, List.prod_cons]
    linarith

/-- The factor of the mode kernel at one mark. -/
private def markFactor (f : ℕ → Point → ℂ) (n : Fin (m + 1) → ℕ) (i : Fin (m + 1))
    (x : Point) : ℂ :=
  f (n (i - 1)) x * conj (f (n i) x)

private theorem modeKernel_eq (f : ℕ → Point → ℂ) (n : Fin (m + 1) → ℕ)
    (x : Fin (m + 1) → Point) : modeKernel f n x = ∏ i, markFactor f n i (x i) := by
  simp only [modeKernel, markFactor, Finset.prod_mul_distrib]
  congr 1
  rw [← Equiv.prod_comp (Equiv.addRight (1 : Fin (m + 1))) (fun i => f (n (i - 1)) (x i))]
  simp

variable {f : ℕ → Point → ℂ}

private theorem markFactor_integrable (hf : OrthonormalModes f) (n : Fin (m + 1) → ℕ)
    (i : Fin (m + 1)) : Integrable (markFactor f n i) :=
  (hf.memLp _).integrable_mul (hf.memLp _).star

private theorem integral_norm_sq (hf : OrthonormalModes f) (a : ℕ) :
    ∫ x, ‖f a x‖ ^ 2 = 1 := by
  have h := hf.orth a a
  have he : (fun x => f a x * conj (f a x)) = fun x => ((‖f a x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [he, integral_complex_ofReal, if_pos rfl] at h
  exact_mod_cast h

private theorem integral_norm_markFactor (hf : OrthonormalModes f) (n : Fin (m + 1) → ℕ)
    (i : Fin (m + 1)) : ∫ x, ‖markFactor f n i x‖ ≤ 1 := by
  have h1 := (hf.memLp (n (i - 1))).integrable_norm_pow (by norm_num)
  have h2 := (hf.memLp (n i)).integrable_norm_pow (by norm_num)
  have h1' : Integrable (fun x => ‖f (n (i - 1)) x‖ ^ 2) := by simpa using h1
  have h2' : Integrable (fun x => ‖f (n i) x‖ ^ 2) := by simpa using h2
  calc
    _ ≤ ∫ x, (‖f (n (i - 1)) x‖ ^ 2 + ‖f (n i) x‖ ^ 2) / 2 := by
      apply integral_mono (markFactor_integrable hf n i).norm ((h1'.add h2').div_const 2)
      intro x
      change ‖markFactor f n i x‖ ≤ (‖f (n (i - 1)) x‖ ^ 2 + ‖f (n i) x‖ ^ 2) / 2
      simp only [markFactor, norm_mul, RCLike.norm_conj]
      nlinarith [sq_nonneg (‖f (n (i - 1)) x‖ - ‖f (n i) x‖)]
    _ = 1 := by
      rw [integral_div, integral_add h1' h2', integral_norm_sq hf, integral_norm_sq hf]
      norm_num

private theorem modeKernel_integrable (hf : OrthonormalModes f) (n : Fin (m + 1) → ℕ) :
    Integrable (modeKernel f n) := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin (m + 1) => (volume : Measure Point))
    (fun i => markFactor_integrable hf n i)
  exact h.congr (.of_forall fun x => (modeKernel_eq f n x).symm)

private theorem integral_norm_modeKernel (hf : OrthonormalModes f) (n : Fin (m + 1) → ℕ) :
    ∫ x, ‖modeKernel f n x‖ ≤ 1 := by
  simp only [modeKernel_eq, norm_prod]
  rw [integral_fintype_prod_volume_eq_prod (fun i x => ‖markFactor f n i x‖)]
  exact Finset.prod_le_one (fun i _ => integral_nonneg fun x => norm_nonneg _)
    (fun i _ => integral_norm_markFactor hf n i)

theorem mode_integrable (hf : OrthonormalModes f) {w : MarkedPoint m → ℂ}
    (h : JointTest w) (n : Fin (m + 1) → ℕ) (l : Fin (m + 1) → ℝ) :
    Integrable (fun z : MarkedPoint m => w z * (modeKernel f n z.1 * delayPhase l z.2)) := by
  obtain ⟨M, _, hb⟩ := exists_test_bound h
  let S : Set (Fin (m + 1) → ℝ) := Prod.snd '' tsupport w
  have hS : IsCompact S := h.2.isCompact.image continuous_snd
  have hi : Integrable (S.indicator (fun _ => (1 : ℂ))) :=
    (integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_lt_top.ne)
  have hH := (modeKernel_integrable hf n).mul_prod hi
  apply (hH.norm.const_mul M).mono'
  · exact h.1.continuous.aestronglyMeasurable.mul
      ((modeKernel_integrable hf n).aestronglyMeasurable.comp_fst.mul
        ((phase_continuous l).comp continuous_snd).aestronglyMeasurable)
  · refine .of_forall fun z => ?_
    by_cases hz : z.2 ∈ S
    · rw [Set.indicator_of_mem hz, mul_one, norm_mul, norm_mul, norm_phase, mul_one]
      exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)
    · rw [show w z = 0 from slice_zero (x := z.1) hz, zero_mul, norm_zero,
        Set.indicator_of_notMem hz]
      simp

private theorem cyclicMode_bound (hf : OrthonormalModes f) (freq : ℕ → ℝ)
    {w : MarkedPoint m → ℂ} (h : JointTest w) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ)
      (n : Fin (m + 1) → ℕ), ‖cyclicMode f freq w k n‖ ≤
        C * ∏ j, ((1 + (k - freq (n j)) ^ 2) ^ 3)⁻¹ := by
  let L := (Finset.univ : Finset (Fin (m + 1))).toList
  obtain ⟨C, hC, hb⟩ := delayIntegral_decay (L ++ (L ++ L)) h
  refine ⟨‖(1 / (2 * Real.pi) : ℂ)‖ * C, by positivity, fun k n => ?_⟩
  let l : Fin (m + 1) → ℝ := fun j => k - freq (n j)
  let P : ℝ := ∏ j, (1 + l j ^ 2) ^ 3
  have hP : 0 < P := Finset.prod_pos fun j _ => by positivity
  have hL : (((L ++ (L ++ L)).map (fun j => 1 + l j ^ 2)).prod : ℝ) = P := by
    rw [List.map_append, List.map_append, List.prod_append, List.prod_append]
    simp only [L, Finset.prod_map_toList, P, Finset.prod_pow]
    ring
  have hJ (x) : ‖delayIntegral w l x‖ ≤ C * P⁻¹ := by
    have := hb l x
    rw [hL] at this
    rw [← div_eq_mul_inv, le_div_iff₀ hP]
    linarith
  have hfub : (∫ z : MarkedPoint m, w z * (modeKernel f n z.1 * delayPhase l z.2)) =
      ∫ x, modeKernel f n x * delayIntegral w l x := by
    have hi := mode_integrable hf h n l
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [integral_prod _ hi]
    congr 1
    funext x
    rw [delayIntegral, ← integral_const_mul]
    congr 1
    funext s
    ring
  have hK := modeKernel_integrable hf n
  have hbound : ‖∫ x, modeKernel f n x * delayIntegral w l x‖ ≤ C * P⁻¹ := by
    calc
      _ ≤ ∫ x, ‖modeKernel f n x‖ * (C * P⁻¹) := by
        apply norm_integral_le_of_norm_le (hK.norm.mul_const _)
        exact .of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hJ x) (norm_nonneg _)
      _ = (∫ x, ‖modeKernel f n x‖) * (C * P⁻¹) := integral_mul_const _ _
      _ ≤ 1 * (C * P⁻¹) :=
        mul_le_mul_of_nonneg_right (integral_norm_modeKernel hf n) (by positivity)
      _ = _ := one_mul _
  rw [cyclicMode, norm_mul]
  change _ * ‖∫ z : MarkedPoint m, w z * (modeKernel f n z.1 * delayPhase l z.2)‖ ≤ _
  rw [hfub, mul_assoc, Finset.prod_inv_distrib]
  exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)

/-- Frequencies with at most cubic counting. -/
def CubicGrowth (freq : ℕ → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ n, 0 ≤ freq n ∧ (n : ℝ) ≤ A * freq n ^ 3

private theorem summable_weight {freq : ℕ → ℝ} (hg : CubicGrowth freq) (k : ℝ) :
    Summable (fun n => ((1 + (k - freq n) ^ 2) ^ 3)⁻¹) := by
  obtain ⟨A, hA, hg⟩ := hg
  have hs : Summable fun n : ℕ => 64 * A ^ 2 * (1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left _
  refine hs.of_norm_bounded_eventually_nat ?_
  have hl : ∀ᶠ n : ℕ in atTop, A * (2 * |k|) ^ 3 < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hl, eventually_gt_atTop 0] with n hn hn0
  obtain ⟨h0, h1⟩ := hg n
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hk : 2 * |k| < freq n :=
    lt_of_pow_lt_pow_left₀ 3 h0 (lt_of_mul_lt_mul_left (hn.trans_le h1) hA.le)
  have hq : freq n ^ 2 / 4 ≤ 1 + (k - freq n) ^ 2 := by
    have h2 := le_abs_self k
    have h3 : freq n / 2 ≤ freq n - k := by linarith
    nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one_div,
    inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    (n : ℝ) ^ 2 ≤ (A * freq n ^ 3) ^ 2 := by gcongr
    _ = 64 * A ^ 2 * (freq n ^ 2 / 4) ^ 3 := by ring
    _ ≤ _ := by gcongr

private theorem summable_prod_vector {h : ℕ → ℝ} (h0 : ∀ n, 0 ≤ h n) (hs : Summable h) :
    Summable (fun n : Fin (m + 1) → ℕ => ∏ j, h (n j)) := by
  classical
  apply summable_of_sum_le (c := ∏ _j : Fin (m + 1), ∑' n, h n)
  · exact fun n => Finset.prod_nonneg fun j _ => h0 _
  · intro T
    let U : Fin (m + 1) → Finset ℕ := fun j => T.image fun n => n j
    calc
      ∑ n ∈ T, ∏ j, h (n j) ≤ ∑ n ∈ Fintype.piFinset U, ∏ j, h (n j) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          exact Fintype.mem_piFinset.mpr fun j => Finset.mem_image_of_mem _ hn
        · exact fun n _ _ => Finset.prod_nonneg fun j _ => h0 _
      _ = ∏ j, ∑ i ∈ U j, h i := (Finset.prod_univ_sum _ _).symm
      _ ≤ _ := Finset.prod_le_prod (fun j _ => Finset.sum_nonneg fun i _ => h0 i)
        (fun j _ => hs.sum_le_tsum _ fun i _ => h0 i)

/-- The marked cyclic trace converges absolutely. -/
theorem summable_cyclicMode (hf : OrthonormalModes f) {freq : ℕ → ℝ} (hg : CubicGrowth freq)
    {w : MarkedPoint m → ℂ} (h : JointTest w) (k : ℝ) : Summable (cyclicMode f freq w k) := by
  obtain ⟨C, _, hb⟩ := cyclicMode_bound hf freq h
  exact ((summable_prod_vector (fun n => by positivity)
    (summable_weight hg k)).mul_left C).of_norm_bounded (hb k)

/-- The marked cyclic trace is additive in the joint weight. -/
theorem cyclicTrace_add (hf : OrthonormalModes f) {freq : ℕ → ℝ} (hg : CubicGrowth freq)
    {w u : MarkedPoint m → ℂ} (h : JointTest w) (h' : JointTest u) (k : ℝ) :
    cyclicTrace f freq (fun z => w z + u z) k = cyclicTrace f freq w k + cyclicTrace f freq u k := by
  rw [cyclicTrace, cyclicTrace, cyclicTrace,
    ← (summable_cyclicMode hf hg h k).tsum_add (summable_cyclicMode hf hg h' k)]
  congr 1
  funext n
  simp only [cyclicMode]
  rw [← mul_add, ← integral_add (mode_integrable hf h n _) (mode_integrable hf h' n _)]
  congr 2
  funext z
  ring

/-- The zero weight has zero trace. -/
theorem cyclicTrace_zero (f : ℕ → Point → ℂ) (freq : ℕ → ℝ) (k : ℝ) :
    cyclicTrace f freq (fun _ : MarkedPoint m => 0) k = 0 := by
  simp [cyclicTrace, cyclicMode]

/-- The marked cyclic trace of a finite sum of joint weights. -/
theorem cyclicTrace_sum (hf : OrthonormalModes f) {freq : ℕ → ℝ} (hg : CubicGrowth freq)
    {ι : Type*} (T : Finset ι) (w : ι → MarkedPoint m → ℂ) (h : ∀ i ∈ T, JointTest (w i))
    (k : ℝ) : JointTest (fun z => ∑ i ∈ T, w i z) ∧
      cyclicTrace f freq (fun z => ∑ i ∈ T, w i z) k = ∑ i ∈ T, cyclicTrace f freq (w i) k := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨contDiff_const, HasCompactSupport.zero⟩, cyclicTrace_zero f freq k⟩
  | @insert i T hi ih =>
    have h1 := h i (Finset.mem_insert_self i T)
    obtain ⟨h2, h3⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact ⟨h1.add h2, by rw [cyclicTrace_add hf hg h1 h2, h3]⟩

private theorem eq_const_of_step {n : Fin (m + 1) → ℕ} (h : ∀ i, n (i - 1) = n i) :
    n = fun _ => n 0 := by
  funext i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have := h i.succ
    rw [← Fin.coeSucc_eq_succ, add_sub_cancel_right] at this
    rw [← Fin.coeSucc_eq_succ, ← this, ih]

/-- The trace with full position weight is the windowed spectral sum of the
total delay. The spatial cutoff is one on the set `U` carrying the modes. -/
theorem cyclicTrace_product (hf : OrthonormalModes f) {freq : ℕ → ℝ} {U : Set Point}
    (hU : ∀ n, ∀ᵐ x : Point, x ∉ U → f n x = 0) {χ : Point → ℝ} (hχ : ∀ x ∈ U, χ x = 1)
    {θ : (Fin (m + 1) → ℝ) → ℝ} {ρ : ℝ → ℝ}
    (hθ : ∀ l : ℝ, (∫ s, (θ s : ℂ) * Complex.exp (Complex.I * ((l * ∑ j, s j : ℝ) : ℂ))) =
      ∫ t, (ρ t : ℂ) * Complex.exp (Complex.I * ((l * t : ℝ) : ℂ))) (k : ℝ) :
    cyclicTrace f freq (fun z : MarkedPoint m => (((∏ j, χ (z.1 j)) * θ z.2 : ℝ) : ℂ)) k =
      ∑' i, (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, Complex.exp (Complex.I * (((k - freq i) * t : ℝ) : ℂ)) * (ρ t : ℂ) := by
  have hmark (n : Fin (m + 1) → ℕ) (i : Fin (m + 1)) :
      (∫ x, (χ x : ℂ) * markFactor f n i x) = if n (i - 1) = n i then 1 else 0 := by
    rw [← hf.orth]
    apply integral_congr_ae
    filter_upwards [hU (n i)] with x hx
    by_cases h : x ∈ U
    · rw [hχ x h, Complex.ofReal_one, one_mul, markFactor]
    · rw [markFactor, hx h]
      simp
  have hmode (n : Fin (m + 1) → ℕ) :
      cyclicMode f freq (fun z : MarkedPoint m => (((∏ j, χ (z.1 j)) * θ z.2 : ℝ) : ℂ)) k n =
        (1 / (2 * Real.pi) : ℂ) * ((∏ i, if n (i - 1) = n i then (1 : ℂ) else 0) *
          ∫ s, (θ s : ℂ) * delayPhase (fun j => k - freq (n j)) s) := by
    rw [cyclicMode, ← Finset.prod_congr rfl (fun i _ => hmark n i),
      ← integral_fintype_prod_volume_eq_prod (fun i x => (χ x : ℂ) * markFactor f n i x),
      ← integral_prod_mul, ← Measure.volume_eq_prod]
    congr 2
    funext z
    rw [Finset.prod_mul_distrib, ← modeKernel_eq]
    push_cast
    ring
  let e : ℕ → (Fin (m + 1) → ℕ) := fun i _ => i
  have he : Function.Injective e := fun a b h => congrFun h 0
  have hsupp : Function.support (cyclicMode f freq
      (fun z : MarkedPoint m => (((∏ j, χ (z.1 j)) * θ z.2 : ℝ) : ℂ)) k) ⊆ Set.range e := by
    intro n hn
    by_contra hc
    apply hn
    have hx : ∃ i, n (i - 1) ≠ n i := by
      by_contra! hall
      exact hc ⟨n 0, (eq_const_of_step hall).symm⟩
    obtain ⟨i, hi⟩ := hx
    rw [hmode, Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
    simp
  rw [cyclicTrace, ← he.tsum_eq hsupp]
  congr 1
  funext i
  rw [hmode]
  simp only [e, if_true, Finset.prod_const_one, one_mul]
  congr 1
  have h1 := hθ (k - freq i)
  simp only [delayPhase, ← Finset.mul_sum]
  rw [h1]
  congr 1
  funext t
  exact mul_comm _ _

end HearingTetrahedra.Wave.PeriodicTrace
