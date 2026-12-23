import HearingTetrahedra.HeatTrace.GaussianKernel
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Kernels of the killed Gaussian walk

The Gaussian walk with step `s`, killed outside a set `U`, has after `n + 1` steps a kernel given
by integration over `n` intermediate points of `U`. The kernels are computed by doubling as well
as step by step. Their values decrease when the time step is halved, they are bounded by the free
Gaussian kernel, and the cyclic product of `2 ^ (j + 1)` steps integrates to the squared integral
of the kernel after `2 ^ j` steps. All kernels take values in the extended nonnegative reals.
-/

noncomputable section
namespace HearingTetrahedra.HeatTrace

open TetraGram hiding volume
open MeasureTheory Filter
open scoped ENNReal Topology

/-- The Gaussian transition density as an extended nonnegative real. -/
def stepKernel (s : ℝ) (x y : Point) : ℝ≥0∞ := ENNReal.ofReal (gaussian s (x - y))

/-- The transition density is jointly measurable. -/
theorem measurable_stepKernel (s : ℝ) : Measurable (Function.uncurry (stepKernel s)) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_gaussian s).comp (continuous_fst.sub continuous_snd)).measurable

/-- The transition density is symmetric. -/
theorem stepKernel_comm (s : ℝ) (x y : Point) : stepKernel s x y = stepKernel s y x := by
  rw [stepKernel, gaussian_sub_comm, stepKernel]

/-- Two free Gaussian steps of length `s` make one step of length `2 s`. -/
theorem lintegral_stepKernel_mul {s : ℝ} (hs : 0 < s) (x y : Point) :
    ∫⁻ z, stepKernel s x z * stepKernel s z y = stepKernel (2 * s) x y := by
  have h := integral_gaussian_mul_gaussian hs x y
  have hi : Integrable (fun z : Point => gaussian s (x - z) * gaussian s (z - y)) := by
    apply Integrable.of_integral_ne_zero
    rw [h]
    exact (gaussian_pos (by linarith) _).ne'
  rw [stepKernel, ← h, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z =>
    mul_nonneg (gaussian_pos hs _).le (gaussian_pos hs _).le)]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul (gaussian_pos hs _).le]
  rfl

/-- The composition of two kernels over a set. -/
def kernelComp (U : Set Point) (K L : Point → Point → ℝ≥0∞) (x y : Point) : ℝ≥0∞ :=
  ∫⁻ z in U, K x z * L z y

/-- The composition of measurable kernels is measurable. -/
theorem measurable_kernelComp (U : Set Point) {K L : Point → Point → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L)) :
    Measurable (Function.uncurry (kernelComp U K L)) := by
  have h : Measurable fun p : (Point × Point) × Point => K p.1.1 p.2 * L p.2 p.1.2 :=
    (hK.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hL.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact h.lintegral_prod_right'

/-- Composition of kernels is monotone. -/
theorem kernelComp_mono (U : Set Point) {K K' L L' : Point → Point → ℝ≥0∞}
    (hK : ∀ x y, K x y ≤ K' x y) (hL : ∀ x y, L x y ≤ L' x y) (x y : Point) :
    kernelComp U K L x y ≤ kernelComp U K' L' x y :=
  lintegral_mono fun z => mul_le_mul' (hK x z) (hL z y)

/-- Composition of measurable kernels is associative. -/
theorem kernelComp_assoc (U : Set Point) {K L M : Point → Point → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (hM : Measurable (Function.uncurry M)) (x y : Point) :
    kernelComp U K (kernelComp U L M) x y = kernelComp U (kernelComp U K L) M x y := by
  have h1 (w : Point) : K x w * kernelComp U L M w y = ∫⁻ z in U, K x w * (L w z * M z y) := by
    rw [kernelComp, lintegral_const_mul]
    exact (hL.comp (measurable_const.prodMk measurable_id)).mul
      (hM.comp (measurable_id.prodMk measurable_const))
  have h2 (z : Point) : kernelComp U K L x z * M z y = ∫⁻ w in U, K x w * (L w z * M z y) := by
    rw [kernelComp, ← lintegral_mul_const]
    · simp only [mul_assoc]
    · exact (hK.comp (measurable_const.prodMk measurable_id)).mul
        (hL.comp (measurable_id.prodMk measurable_const))
  change ∫⁻ w in U, K x w * kernelComp U L M w y = ∫⁻ z in U, kernelComp U K L x z * M z y
  simp only [h1, h2]
  apply lintegral_lintegral_swap
  exact ((hK.comp (measurable_const.prodMk measurable_fst)).mul
    ((hL.comp measurable_id).mul (hM.comp (measurable_snd.prodMk measurable_const)))).aemeasurable

/-- The kernel of `2 ^ i` steps of the killed walk, computed by doubling. -/
def dyadicKernel (U : Set Point) (s : ℝ) : ℕ → Point → Point → ℝ≥0∞
  | 0 => stepKernel s
  | i + 1 => kernelComp U (dyadicKernel U s i) (dyadicKernel U s i)

/-- The kernel of `n + 1` steps of the killed walk, computed step by step. -/
def walkKernel (U : Set Point) (s : ℝ) : ℕ → Point → Point → ℝ≥0∞
  | 0 => stepKernel s
  | n + 1 => kernelComp U (stepKernel s) (walkKernel U s n)

/-- The doubling kernels are measurable. -/
theorem measurable_dyadicKernel (U : Set Point) (s : ℝ) (i : ℕ) :
    Measurable (Function.uncurry (dyadicKernel U s i)) := by
  induction i with
  | zero => exact measurable_stepKernel s
  | succ i ih => exact measurable_kernelComp U ih ih

/-- The stepwise kernels are measurable. -/
theorem measurable_walkKernel (U : Set Point) (s : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (walkKernel U s n)) := by
  induction n with
  | zero => exact measurable_stepKernel s
  | succ n ih => exact measurable_kernelComp U (measurable_stepKernel s) ih

/-- The doubling kernels are symmetric. -/
theorem dyadicKernel_comm (U : Set Point) (s : ℝ) (i : ℕ) (x y : Point) :
    dyadicKernel U s i x y = dyadicKernel U s i y x := by
  induction i generalizing x y with
  | zero => exact stepKernel_comm s x y
  | succ i ih =>
    refine lintegral_congr fun z => ?_
    rw [ih x z, ih z y, mul_comm]

/-- The killed kernels are bounded by the free Gaussian kernel at the total time. -/
theorem dyadicKernel_le (U : Set Point) {s : ℝ} (hs : 0 < s) (i : ℕ) (x y : Point) :
    dyadicKernel U s i x y ≤ stepKernel (2 ^ i * s) x y := by
  induction i generalizing x y with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ i ih =>
    refine (kernelComp_mono U ih ih x y).trans ((setLIntegral_le_lintegral _ _).trans_eq ?_)
    rw [lintegral_stepKernel_mul (by positivity), pow_succ' (2 : ℝ), mul_assoc]

/-- Halving the time step decreases the killed kernel at a fixed total time. -/
theorem dyadicKernel_succ_le (U : Set Point) {s : ℝ} (hs : 0 < s) (i : ℕ) (x y : Point) :
    dyadicKernel U s (i + 1) x y ≤ dyadicKernel U (2 * s) i x y := by
  induction i generalizing x y with
  | zero => exact (setLIntegral_le_lintegral _ _).trans_eq (lintegral_stepKernel_mul hs x y)
  | succ i ih => exact kernelComp_mono U ih ih x y

/-- Walks compose. -/
theorem walkKernel_add (U : Set Point) (s : ℝ) (m n : ℕ) (x y : Point) :
    walkKernel U s (m + n + 1) x y =
      kernelComp U (walkKernel U s m) (walkKernel U s n) x y := by
  induction m generalizing x y with
  | zero => rw [zero_add]; rfl
  | succ m ih =>
    have h : m + 1 + n + 1 = (m + n + 1) + 1 := by omega
    rw [h]
    change kernelComp U (stepKernel s) (walkKernel U s (m + n + 1)) x y =
      kernelComp U (kernelComp U (stepKernel s) (walkKernel U s m)) (walkKernel U s n) x y
    rw [← kernelComp_assoc U (measurable_stepKernel s) (measurable_walkKernel U s m)
      (measurable_walkKernel U s n)]
    refine lintegral_congr fun z => ?_
    rw [ih]

/-- The doubling kernel is the stepwise kernel after `2 ^ i` steps. -/
theorem dyadicKernel_eq_walkKernel (U : Set Point) (s : ℝ) (i : ℕ) (x y : Point) :
    dyadicKernel U s i x y = walkKernel U s (2 ^ i - 1) x y := by
  induction i generalizing x y with
  | zero => rfl
  | succ i ih =>
    have h : 2 ^ (i + 1) - 1 = (2 ^ i - 1) + (2 ^ i - 1) + 1 := by
      have := Nat.one_le_two_pow (n := i)
      rw [pow_succ]
      omega
    rw [h, walkKernel_add]
    refine lintegral_congr fun z => ?_
    rw [ih, ih]

/-- Integration over a nonempty finite power, separating the first coordinate. -/
theorem lintegral_pi_succ (ν : Measure Point) [SigmaFinite ν] {n : ℕ}
    {F : (Fin (n + 1) → Point) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂(Measure.pi fun _ => ν) =
      ∫⁻ a, ∫⁻ z, F (Fin.cons a z) ∂(Measure.pi fun _ : Fin n => ν) ∂ν := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
  rw [← h.lintegral_comp hF, lintegral_prod
    (fun p => F ((MeasurableEquiv.piFinSuccAbove (fun _ => Point) 0).symm p))
    (hF.comp h.measurable).aemeasurable]
  refine lintegral_congr fun a => lintegral_congr fun z => ?_
  congr 1
  exact Fin.insertNth_zero' a z

/-- The product of transition densities along a finite path is measurable. -/
theorem measurable_prod_stepKernel (s : ℝ) {ι κ : Type*} [Fintype ι]
    [MeasurableSpace κ] {f g : ι → κ → Point} (hf : ∀ i, Measurable (f i))
    (hg : ∀ i, Measurable (g i)) : Measurable fun z => ∏ i, stepKernel s (f i z) (g i z) := by
  have h (i : ι) : Measurable fun z => stepKernel s (f i z) (g i z) := by
    have hi : Measurable fun z => (f i z, g i z) := (hf i).prodMk (hg i)
    have hc := (measurable_stepKernel s).comp hi
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using hc
  exact Finset.measurable_fun_prod Finset.univ fun i _ => h i

/-- Integrating the transition densities over the intermediate points of an open path gives the
kernel of the walk. -/
theorem lintegral_open_path (U : Set Point) (s : ℝ) (n : ℕ) (x y : Point) :
    ∫⁻ z : Fin n → Point, ∏ i : Fin (n + 1),
      stepKernel s ((Fin.cons x z : Fin (n + 1) → Point) i)
        ((Fin.snoc z y : Fin (n + 1) → Point) i)
        ∂(Measure.pi fun _ => volume.restrict U) = walkKernel U s n x y := by
  induction n generalizing x with
  | zero =>
    rw [Measure.pi_of_empty, lintegral_dirac]
    simp [walkKernel, Fin.snoc]
  | succ n ih =>
    have hm (x : Point) (n : ℕ) : Measurable fun z : Fin n → Point => ∏ i : Fin (n + 1),
        stepKernel s ((Fin.cons x z : Fin (n + 1) → Point) i)
          ((Fin.snoc z y : Fin (n + 1) → Point) i) := by
      apply measurable_prod_stepKernel
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]; exact measurable_const
        · simp only [Fin.cons_succ]; exact measurable_pi_apply j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]; exact measurable_const
        · simp only [Fin.snoc_castSucc]; exact measurable_pi_apply j
    rw [lintegral_pi_succ _ (hm x (n + 1))]
    change _ = ∫⁻ a in U, stepKernel s x a * walkKernel U s n a y
    refine lintegral_congr fun a => ?_
    rw [← ih a, ← lintegral_const_mul _ (hm a n)]
    refine lintegral_congr fun z => ?_
    rw [Fin.prod_univ_succ]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.cons_succ, ← Fin.cons_snoc_eq_snoc_cons, Fin.cons_succ]

/-- Integrating the cyclic product of transition densities over `N ≥ 1` points gives the diagonal
integral of the kernel of `N` steps. -/
theorem lintegral_cyclic_path (U : Set Point) (s : ℝ) {N : ℕ} (hN : 0 < N) :
    ∫⁻ x : Fin N → Point, ∏ i, stepKernel s (x i) (x (finRotate N i))
        ∂(Measure.pi fun _ => volume.restrict U) = ∫⁻ a in U, walkKernel U s (N - 1) a a := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [lintegral_pi_succ _ (measurable_prod_stepKernel s (fun i => measurable_pi_apply i)
    (fun i => measurable_pi_apply _)), Nat.add_sub_cancel]
  refine lintegral_congr fun a => ?_
  rw [← lintegral_open_path]
  refine lintegral_congr fun z => Finset.prod_congr rfl fun i _ => ?_
  congr 1
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [finRotate_last, Fin.cons_zero, Fin.snoc_last]
  · rw [finRotate_apply, Fin.coeSucc_eq_succ, Fin.cons_succ, Fin.snoc_castSucc]

/-- The cyclic product of `2 ^ (j + 1)` transition densities integrates to the squared integral of
the kernel of `2 ^ j` steps. -/
theorem lintegral_cyclic_dyadic (U : Set Point) (s : ℝ) (j : ℕ) :
    ∫⁻ x : Fin (2 ^ (j + 1)) → Point, ∏ i, stepKernel s (x i) (x (finRotate (2 ^ (j + 1)) i))
        ∂(Measure.pi fun _ => volume.restrict U) =
      ∫⁻ a in U, ∫⁻ z in U, dyadicKernel U s j a z ^ 2 := by
  rw [lintegral_cyclic_path U s (by positivity)]
  refine lintegral_congr fun a => ?_
  rw [← dyadicKernel_eq_walkKernel]
  refine lintegral_congr fun z => ?_
  rw [dyadicKernel_comm U s j z a, sq]

/-- The kernels at total time `τ` along the dyadic time steps `τ / 2 ^ j`. -/
def refinedKernel (U : Set Point) (τ : ℝ) (j : ℕ) : Point → Point → ℝ≥0∞ :=
  dyadicKernel U (τ / 2 ^ j) j

/-- The refined kernels decrease. -/
theorem antitone_refinedKernel (U : Set Point) {τ : ℝ} (hτ : 0 < τ) (x y : Point) :
    Antitone fun j => refinedKernel U τ j x y := by
  refine antitone_nat_of_succ_le fun j => ?_
  have h := dyadicKernel_succ_le U (s := τ / 2 ^ (j + 1)) (by positivity) j x y
  have he : 2 * (τ / 2 ^ (j + 1)) = τ / 2 ^ j := by rw [pow_succ]; field_simp
  rwa [he] at h

/-- The refined kernels are bounded by the free Gaussian kernel at time `τ`. -/
theorem refinedKernel_le (U : Set Point) {τ : ℝ} (hτ : 0 < τ) (j : ℕ) (x y : Point) :
    refinedKernel U τ j x y ≤ stepKernel τ x y := by
  have h := dyadicKernel_le U (s := τ / 2 ^ j) (by positivity) j x y
  rwa [mul_div_cancel₀ _ (by positivity)] at h

/-- The limit of the refined kernels. -/
def limitKernel (U : Set Point) (τ : ℝ) (x y : Point) : ℝ≥0∞ := ⨅ j, refinedKernel U τ j x y

/-- The refined kernels converge pointwise to the limit kernel. -/
theorem tendsto_refinedKernel (U : Set Point) {τ : ℝ} (hτ : 0 < τ) (x y : Point) :
    Tendsto (fun j => refinedKernel U τ j x y) atTop (𝓝 (limitKernel U τ x y)) :=
  tendsto_atTop_iInf (antitone_refinedKernel U hτ x y)

/-- The limit kernel is measurable. -/
theorem measurable_limitKernel (U : Set Point) (τ : ℝ) :
    Measurable (Function.uncurry (limitKernel U τ)) :=
  Measurable.iInf fun j => measurable_dyadicKernel U _ j

/-- On a set of finite volume, the squared integrals of the refined kernels converge. -/
theorem tendsto_lintegral_refinedKernel_sq {U : Set Point} (hU : volume U ≠ ⊤) {τ : ℝ}
    (hτ : 0 < τ) :
    Tendsto (fun j => ∫⁻ a in U, ∫⁻ z in U, refinedKernel U τ j a z ^ 2) atTop
      (𝓝 (∫⁻ a in U, ∫⁻ z in U, limitKernel U τ a z ^ 2)) := by
  let ν : Measure (Point × Point) := (volume.restrict U).prod (volume.restrict U)
  have hm (j : ℕ) : Measurable fun p : Point × Point => refinedKernel U τ j p.1 p.2 ^ 2 :=
    (measurable_dyadicKernel U _ j).pow_const 2
  have hm' : Measurable fun p : Point × Point => limitKernel U τ p.1 p.2 ^ 2 :=
    (measurable_limitKernel U τ).pow_const 2
  have h1 (j : ℕ) : ∫⁻ a in U, ∫⁻ z in U, refinedKernel U τ j a z ^ 2 =
      ∫⁻ p, refinedKernel U τ j p.1 p.2 ^ 2 ∂ν := (lintegral_prod _ (hm j).aemeasurable).symm
  have h2 : ∫⁻ a in U, ∫⁻ z in U, limitKernel U τ a z ^ 2 =
      ∫⁻ p, limitKernel U τ p.1 p.2 ^ 2 ∂ν := (lintegral_prod _ hm'.aemeasurable).symm
  simp only [h1]
  rw [h2]
  let C : ℝ≥0∞ := ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(3 / 2) : ℝ)) ^ 2
  apply tendsto_lintegral_of_dominated_convergence (fun _ => C) hm
  · intro j
    filter_upwards with p
    exact pow_le_pow_left' ((refinedKernel_le U hτ j p.1 p.2).trans
      (ENNReal.ofReal_le_ofReal (gaussian_le hτ _))) 2
  · rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top hU hU)
  · filter_upwards with p
    exact ((ENNReal.continuous_pow 2).tendsto _).comp (tendsto_refinedKernel U hτ p.1 p.2)

end HearingTetrahedra.HeatTrace
