import HearingTetrahedra.BridgeGerm.LatticeSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complete expansions of lattice sums

Iterating the comparison of a lattice sum with the integral gives an expansion in powers of the mesh
to every order.  The coefficients do not depend on the shift of the lattice in the coordinates which
run over a full line.
-/

noncomputable section

open Filter MeasureTheory MvPolynomial
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

variable {d : ℕ}

/-- The uniform measure on shifts and interpolation parameters. -/
def shiftMeasure (d : ℕ) : Measure ((Fin d → ℝ) × ℝ) :=
  (volume.restrict (unitCube d)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))

instance : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩

instance : IsProbabilityMeasure (shiftMeasure d) := by
  unfold shiftMeasure
  infer_instance

/-- The point between two shifts. -/
def interpolate (s : Fin d → ℝ) (w : (Fin d → ℝ) × ℝ) (i : Fin d) : ℝ :=
  s i + w.2 * (w.1 i - s i)

/-- Points between shifts in the closed cube stay in the closed cube. -/
theorem interpolate_mem {s : Fin d → ℝ} (hs : s ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    ∀ᵐ w ∂shiftMeasure d, interpolate s w ∈ Set.Icc (0 : Fin d → ℝ) 1 ∧ ∀ i, |w.1 i - s i| ≤ 1 := by
  have h1 : ∀ᵐ w ∂shiftMeasure d, w.1 ∈ unitCube d :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_unitCube)
  have h2 : ∀ᵐ w ∂shiftMeasure d, w.2 ∈ Set.Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h1, h2] with w k1 k2
  have k3 (i : Fin d) := k1 i trivial
  have k4 (i : Fin d) : 0 ≤ s i := hs.1 i
  have k5 (i : Fin d) : s i ≤ 1 := hs.2 i
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i => abs_le.mpr ⟨by linarith [(k3 i).1, k5 i],
    by linarith [(k3 i).2, k4 i]⟩⟩
  · change 0 ≤ s i + w.2 * (w.1 i - s i)
    nlinarith [k4 i, (k3 i).1, k2.1, k2.2, mul_nonneg k2.1.le (k3 i).1,
      mul_nonneg (sub_nonneg.mpr k2.2) (k4 i)]
  · change s i + w.2 * (w.1 i - s i) ≤ 1
    nlinarith [k5 i, (k3 i).2, k2.1, k2.2, mul_nonneg k2.1.le (sub_nonneg.mpr (k3 i).2.le),
      mul_nonneg (sub_nonneg.mpr k2.2) (sub_nonneg.mpr (k5 i))]

/-- The interpolation is jointly measurable. -/
theorem measurable_interpolate {α : Type*} [MeasurableSpace α] {s : α → Fin d → ℝ}
    {w : α → (Fin d → ℝ) × ℝ} (hs : Measurable s) (hw : Measurable w) :
    Measurable fun z => interpolate (s z) (w z) := by
  refine measurable_pi_lambda _ fun i => ?_
  have h1 : Measurable fun z => s z i := (measurable_pi_apply i).comp hs
  have h2 : Measurable fun z => (w z).1 i := (measurable_pi_apply i).comp (measurable_fst.comp hw)
  exact h1.add ((measurable_snd.comp hw).mul (h2.sub h1))

/-- The average of the directional increments of a family of functions of the shift. -/
def shiftAverage (Φ : Fin d → (Fin d → ℝ) → ℝ) (s : Fin d → ℝ) : ℝ :=
  ∫ w, ∑ i, (w.1 i - s i) * Φ i (interpolate s w) ∂shiftMeasure d

/-- Functions of the shift that are measurable and bounded on the closed cube. -/
def ShiftBounded (φ : (Fin d → ℝ) → ℝ) (C : ℝ) : Prop :=
  Measurable φ ∧ 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : Fin d → ℝ) 1, |φ s| ≤ C

/-- The integrand of the average is measurable. -/
theorem measurable_shiftIntegrand {Φ : Fin d → (Fin d → ℝ) → ℝ} (h : ∀ i, Measurable (Φ i)) :
    Measurable (Function.uncurry fun (s : Fin d → ℝ) (w : (Fin d → ℝ) × ℝ) =>
      ∑ i, (w.1 i - s i) * Φ i (interpolate s w)) := by
  refine Finset.measurable_fun_sum _ fun i _ => Measurable.mul ?_ ?_
  · exact ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).sub
      ((measurable_pi_apply i).comp measurable_fst)
  · exact (h i).comp (measurable_interpolate measurable_fst measurable_snd)

/-- The integrand of the average is bounded. -/
theorem ae_shiftIntegrand_le {Φ : Fin d → (Fin d → ℝ) → ℝ} {C : Fin d → ℝ}
    (h : ∀ i, ShiftBounded (Φ i) (C i)) {s : Fin d → ℝ} (hs : s ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    ∀ᵐ w ∂shiftMeasure d, ‖∑ i, (w.1 i - s i) * Φ i (interpolate s w)‖ ≤ ∑ i, C i := by
  filter_upwards [interpolate_mem hs] with w hw
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hw.2 i) ((h i).2.2 _ hw.1) (abs_nonneg _) zero_le_one).trans
    (one_mul _).le

/-- The integrand of the average is integrable. -/
theorem integrable_shiftIntegrand {Φ : Fin d → (Fin d → ℝ) → ℝ} {C : Fin d → ℝ}
    (h : ∀ i, ShiftBounded (Φ i) (C i)) {s : Fin d → ℝ} (hs : s ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    Integrable (fun w => ∑ i, (w.1 i - s i) * Φ i (interpolate s w)) (shiftMeasure d) :=
  Integrable.of_bound ((measurable_shiftIntegrand fun i => (h i).1).comp
    measurable_prodMk_left).aestronglyMeasurable _ (ae_shiftIntegrand_le h hs)

/-- Averages of bounded functions are bounded. -/
theorem shiftBounded_shiftAverage {Φ : Fin d → (Fin d → ℝ) → ℝ} {C : Fin d → ℝ}
    (h : ∀ i, ShiftBounded (Φ i) (C i)) : ShiftBounded (shiftAverage Φ) (∑ i, C i) := by
  refine ⟨((measurable_shiftIntegrand fun i => (h i).1).stronglyMeasurable.integral_prod_right
    (ν := shiftMeasure d)).measurable, Finset.sum_nonneg fun i _ => (h i).2.1, fun s hs => ?_⟩
  have h1 := norm_integral_le_of_norm_le_const (ae_shiftIntegrand_le h hs)
  simpa [shiftAverage] using h1

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The lattice sums are bounded functions of the shift. -/
theorem exists_shiftBounded_latticeSum {b : Fin d → V} (hb : LinearIndependent ℝ b)
    (H : Finset (Fin d)) (p : MvPolynomial (Fin d) ℝ) :
    ∃ C, ∀ x ∈ Set.Ioc (0 : ℝ) 1, ShiftBounded (fun s => latticeSum b H x s p) C := by
  obtain ⟨C, hC, h⟩ := exists_latticeSum_le hb H p
  exact ⟨C, fun x hx => ⟨measurable_latticeSum b H x p, hC, h x hx⟩⟩

/-- The difference of two shifted sums is an integral of sums of derivatives. -/
theorem latticeSum_sub {b : Fin d → V} (hb : LinearIndependent ℝ b) (H : Finset (Fin d))
    (p : MvPolynomial (Fin d) ℝ) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) {s θ : Fin d → ℝ}
    (hs : s ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hθ : ∀ t ∈ Set.Ioc (0 : ℝ) 1, interpolate s (θ, t) ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hθ' : θ ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    latticeSum b H x θ p - latticeSum b H x s p = x * ∫ t in Set.Ioc (0 : ℝ) 1,
      ∑ i, (θ i - s i) * latticeSum b H x (interpolate s (θ, t)) (gaussDeriv b i p) := by
  obtain ⟨κ, hκ, h⟩ := exists_summand_bound hb
  obtain ⟨h2, -⟩ := integrable_meshWeight (d := d) hκ hx.1
  have hint (q : MvPolynomial (Fin d) ℝ) {r : Fin d → ℝ} (hr : r ∈ Set.Icc (0 : Fin d → ℝ) 1) :
      Integrable (fun v => x ^ d * polyGauss b q fun i => x * (⌊v i⌋ + r i))
        (volume.restrict (orthant H)) := by
    obtain ⟨C, _, h1⟩ := h q
    exact Integrable.mono' (h2.integrableOn.const_mul C)
      (measurable_summand b q x measurable_id measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun v => h1 x hx r hr v)
  have hprod (i : Fin d) : Integrable (Function.uncurry fun (t : ℝ) (v : Fin d → ℝ) =>
      x ^ d * polyGauss b (gaussDeriv b i p) fun j => x * (⌊v j⌋ + interpolate s (θ, t) j))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (orthant H))) := by
    obtain ⟨C, _, h1⟩ := h (gaussDeriv b i p)
    refine Integrable.mono' ((h2.integrableOn.const_mul C).comp_snd _)
      (measurable_summand b _ x measurable_snd (measurable_interpolate measurable_const
        (measurable_const.prodMk measurable_fst))).aestronglyMeasurable ?_
    have h4 : ∀ᵐ w ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (orthant H))),
        w.1 ∈ Set.Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    exact h4.mono fun w hw => h1 x hx _ (hθ _ hw) _
  have hpoint (v : Fin d → ℝ) : x ^ d * polyGauss b p (fun i => x * (⌊v i⌋ + θ i)) -
      x ^ d * polyGauss b p (fun i => x * (⌊v i⌋ + s i)) = ∫ t in Set.Ioc (0 : ℝ) 1,
        ∑ i, x * (θ i - s i) * (x ^ d * polyGauss b (gaussDeriv b i p)
          fun j => x * (⌊v j⌋ + interpolate s (θ, t) j)) := by
    have h3 (t : ℝ) (j : Fin d) : x * (⌊v j⌋ + interpolate s (θ, t) j) =
        x * (⌊v j⌋ + s j) + t * (x * (θ j - s j)) := by
      simp only [interpolate]
      ring
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => polyGauss b p fun j => x * (⌊v j⌋ + s j) + t * (x * (θ j - s j)))
      (a := 0) (b := 1) (fun t _ => hasDerivAt_polyGauss_line b p _ _ t)
      ((continuous_finsetSum _ fun i _ => continuous_const.mul
        ((continuous_polyGauss b _).comp (by fun_prop))).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le zero_le_one] at h4
    have h5 (j : Fin d) : x * (⌊v j⌋ + s j) + 1 * (x * (θ j - s j)) = x * (⌊v j⌋ + θ j) := by ring
    simp only [h5, zero_mul, add_zero] at h4
    rw [← mul_sub, ← h4, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [h3]
    ring
  rw [latticeSum, latticeSum, ← integral_sub (hint p hθ') (hint p hs)]
  simp_rw [hpoint]
  have hswap := integral_integral_swap (f := fun (t : ℝ) (v : Fin d → ℝ) =>
    ∑ i, x * (θ i - s i) * (x ^ d * polyGauss b (gaussDeriv b i p)
      fun j => x * (⌊v j⌋ + interpolate s (θ, t) j)))
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (ν := volume.restrict (orthant H))
    (integrable_finsetSum _ fun i _ => (hprod i).const_mul _)
  rw [← hswap, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [integral_finsetSum _ fun i _ => (hint _ (hθ t ht)).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, latticeSum, mul_assoc]

/-- **Comparison with the integral.**  The error is the mesh times an average of lattice sums of
derivatives. -/
theorem latticeSum_eq {b : Fin d → V} (hb : LinearIndependent ℝ b) (H : Finset (Fin d))
    (p : MvPolynomial (Fin d) ℝ) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) {s : Fin d → ℝ}
    (hs : s ∈ Set.Icc (0 : Fin d → ℝ) 1) : latticeSum b H x s p = coneIntegral b H p -
      x * shiftAverage (fun i r => latticeSum b H x r (gaussDeriv b i p)) s := by
  have hcube : ∀ θ ∈ unitCube d, θ ∈ Set.Icc (0 : Fin d → ℝ) 1 := fun θ hθ =>
    ⟨fun i => (hθ i trivial).1, fun i => (hθ i trivial).2.le⟩
  choose C hC using fun i => exists_shiftBounded_latticeSum hb H (gaussDeriv b i p)
  obtain ⟨C₀, hC₀⟩ := exists_shiftBounded_latticeSum hb H p
  have h0 : Integrable (fun θ => latticeSum b H x θ p) (volume.restrict (unitCube d)) :=
    Integrable.of_bound (hC₀ x hx).1.aestronglyMeasurable C₀
      ((ae_restrict_mem measurableSet_unitCube).mono fun θ hθ => (hC₀ x hx).2.2 θ (hcube θ hθ))
  have h1 : ∫ θ in unitCube d, (latticeSum b H x θ p - latticeSum b H x s p) =
      coneIntegral b H p - latticeSum b H x s p := by
    rw [integral_sub h0 (integrable_const _), integral_latticeSum hb H p hx]
    simp
  have h2 := integral_prod _ (integrable_shiftIntegrand (fun i => hC i x hx) hs)
  have h3 : ∫ θ in unitCube d, (latticeSum b H x θ p - latticeSum b H x s p) =
      x * shiftAverage (fun i r => latticeSum b H x r (gaussDeriv b i p)) s := by
    rw [shiftAverage, shiftMeasure, h2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_unitCube fun θ hθ => ?_
    refine latticeSum_sub hb H p hx hs (fun t ht => ⟨fun i => ?_, fun i => ?_⟩) (hcube θ hθ)
    · have k1 := hθ i trivial
      have k2 : 0 ≤ s i := hs.1 i
      change 0 ≤ s i + t * (θ i - s i)
      nlinarith [mul_nonneg ht.1.le k1.1, mul_nonneg (sub_nonneg.mpr ht.2) k2]
    · have k1 := hθ i trivial
      have k2 : s i ≤ 1 := hs.2 i
      change s i + t * (θ i - s i) ≤ 1
      nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr k1.2.le),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr k2)]
  linarith

/-- The coefficients of the expansion of a lattice sum in the mesh. -/
def latticeCoeff (b : Fin d → V) (H : Finset (Fin d)) :
    ℕ → MvPolynomial (Fin d) ℝ → (Fin d → ℝ) → ℝ
  | 0, p, _ => coneIntegral b H p
  | j + 1, p, s => -shiftAverage (fun i => latticeCoeff b H j (gaussDeriv b i p)) s

/-- The coefficients are bounded functions of the shift. -/
theorem exists_shiftBounded_latticeCoeff (b : Fin d → V) (H : Finset (Fin d)) (j : ℕ)
    (p : MvPolynomial (Fin d) ℝ) : ∃ C, ShiftBounded (latticeCoeff b H j p) C := by
  induction j generalizing p with
  | zero => exact ⟨|coneIntegral b H p|, measurable_const, abs_nonneg _, fun _ _ => le_rfl⟩
  | succ j ih =>
    choose C hC using fun i => ih (gaussDeriv b i p)
    obtain ⟨h1, h2, h3⟩ := shiftBounded_shiftAverage hC
    refine ⟨∑ i, C i, h1.neg, h2, fun s hs => ?_⟩
    rw [latticeCoeff, abs_neg]
    exact h3 s hs

/-- The expansion of a lattice sum through every order, uniformly in the shift. -/
theorem exists_latticeSum_expansion {b : Fin d → V} (hb : LinearIndependent ℝ b)
    (H : Finset (Fin d)) (m : ℕ) (p : MvPolynomial (Fin d) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : Fin d → ℝ) 1,
      |latticeSum b H x s p - ∑ j ∈ Finset.range m, latticeCoeff b H j p s * x ^ j| ≤
        C * x ^ m := by
  induction m generalizing p with
  | zero =>
    obtain ⟨C, hC, h⟩ := exists_latticeSum_le hb H p
    exact ⟨C, hC, fun x hx s hs => by simpa using h x hx s hs⟩
  | succ m ih =>
    choose C hC hCle using fun i => ih (gaussDeriv b i p)
    choose A hA using fun i => exists_shiftBounded_latticeSum hb H (gaussDeriv b i p)
    choose B hB using fun i j => exists_shiftBounded_latticeCoeff b H j (gaussDeriv b i p)
    refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, fun x hx s hs => ?_⟩
    have hx0 : 0 < x := hx.1
    have h1 (i : Fin d) : ShiftBounded (fun r => latticeSum b H x r (gaussDeriv b i p) -
        ∑ j ∈ Finset.range m, latticeCoeff b H j (gaussDeriv b i p) r * x ^ j) (C i * x ^ m) :=
      ⟨(hA i x hx).1.sub (Finset.measurable_fun_sum _ fun j _ => (hB i j).1.mul_const _),
        mul_nonneg (hC i) (pow_nonneg hx0.le m), fun r hr => hCle i x hx r hr⟩
    have h2 := (shiftBounded_shiftAverage h1).2.2 s hs
    have hI (j : ℕ) := integrable_shiftIntegrand (fun i => hB i j) hs
    have h3 : shiftAverage (fun i r => latticeSum b H x r (gaussDeriv b i p) -
        ∑ j ∈ Finset.range m, latticeCoeff b H j (gaussDeriv b i p) r * x ^ j) s =
          shiftAverage (fun i r => latticeSum b H x r (gaussDeriv b i p)) s -
            ∑ j ∈ Finset.range m,
              shiftAverage (fun i => latticeCoeff b H j (gaussDeriv b i p)) s * x ^ j := by
      simp only [shiftAverage]
      simp_rw [← integral_mul_const]
      rw [← integral_finsetSum _ fun j _ => (hI j).mul_const _,
        ← integral_sub (integrable_shiftIntegrand (fun i => hA i x hx) hs)
          (integrable_finsetSum _ fun j _ => (hI j).mul_const _)]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      beta_reduce
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h3, ← Finset.sum_mul] at h2
    rw [latticeSum_eq hb H p hx hs, Finset.sum_range_succ']
    simp only [latticeCoeff, pow_zero, mul_one]
    have h4 : coneIntegral b H p -
        x * shiftAverage (fun i r => latticeSum b H x r (gaussDeriv b i p)) s -
        (∑ j ∈ Finset.range m, -shiftAverage (fun i => latticeCoeff b H j (gaussDeriv b i p)) s *
          x ^ (j + 1) + coneIntegral b H p) = -(x * (shiftAverage (fun i r =>
            latticeSum b H x r (gaussDeriv b i p)) s - ∑ j ∈ Finset.range m,
              shiftAverage (fun i => latticeCoeff b H j (gaussDeriv b i p)) s * x ^ j)) := by
      rw [mul_sub, Finset.mul_sum]
      have h5 : ∑ j ∈ Finset.range m, -shiftAverage (fun i => latticeCoeff b H j
          (gaussDeriv b i p)) s * x ^ (j + 1) = -∑ j ∈ Finset.range m,
            x * (shiftAverage (fun i => latticeCoeff b H j (gaussDeriv b i p)) s * x ^ j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h5]
      ring
    rw [h4, abs_neg, abs_mul, abs_of_pos hx0, pow_succ]
    calc x * |_| ≤ x * ((∑ i, C i) * x ^ m) := mul_le_mul_of_nonneg_left h2 hx0.le
      _ = _ := by ring

end HearingTetrahedra.BridgeGerm
