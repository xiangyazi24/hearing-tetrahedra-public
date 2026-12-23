import HearingTetrahedra.InsertionGerm.ParityApprox
import HearingTetrahedra.BridgeGerm.ExponentLattice
import HearingTetrahedra.BridgeGerm.GoodGaps

/-!
# Reflected lattice sums

The coefficients of a lattice sum over a product of lines and half-lines change by a sign if the
shift is reflected.  Hence the sum over the region and its reflection has a definite parity.
-/

noncomputable section

open Finset MeasureTheory MvPolynomial
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm

variable {d : ℕ}

/-- The reflection of the shifts preserves the measure. -/
theorem measurePreserving_reflectShift : MeasurePreserving
    (fun w : (Fin d → ℝ) × ℝ => ((1 : Fin d → ℝ) - w.1, w.2)) (shiftMeasure d)
      (shiftMeasure d) := by
  have h1 := (Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) 1).restrict_preimage
    (measurableSet_unitCube (d := d))
  have h2 : (fun t : Fin d → ℝ => 1 - t) ⁻¹' unitCube d =ᵐ[volume] unitCube d := by
    have h3 : (fun t : Fin d → ℝ => 1 - t) ⁻¹' unitCube d =
        Set.pi Set.univ fun _ => Set.Ioc (0 : ℝ) 1 := by
      ext t
      simp only [unitCube, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico,
        Set.mem_Ioc, Pi.sub_apply, Pi.one_apply]
      exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    rw [h3]
    exact (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))).trans
      (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))).symm
  rw [Measure.restrict_congr_set h2] at h1
  exact h1.prod (MeasurePreserving.id _)

/-- Averages of reflected functions. -/
theorem shiftAverage_reflect {Φ Ψ : Fin d → (Fin d → ℝ) → ℝ} {c : ℝ}
    (h : ∀ i s, Φ i (1 - s) = c * Ψ i s) {C : Fin d → ℝ} (hΦ : ∀ i, ShiftBounded (Φ i) (C i))
    (s : Fin d → ℝ) : shiftAverage Φ (1 - s) = -c * shiftAverage Ψ s := by
  have h1 := measurePreserving_reflectShift (d := d)
  have hm : AEStronglyMeasurable (fun w : (Fin d → ℝ) × ℝ =>
      ∑ i, (w.1 i - (1 - s) i) * Φ i (interpolate (1 - s) w)) (shiftMeasure d) :=
    ((measurable_shiftIntegrand fun i => (hΦ i).1).comp
      measurable_prodMk_left).aestronglyMeasurable
  rw [shiftAverage, shiftAverage, ← h1.map_eq, integral_map h1.measurable.aemeasurable
    (by rwa [h1.map_eq]), h1.map_eq, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : interpolate (1 - s) ((1 : Fin d → ℝ) - w.1, w.2) = 1 - interpolate s w := by
    funext i
    simp only [interpolate, Pi.sub_apply, Pi.one_apply]
    ring
  rw [h2, h]
  simp only [Pi.sub_apply, Pi.one_apply]
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The coefficients of a lattice sum at the reflected shift.** -/
theorem latticeCoeff_reflect (b : Fin d → V) (H : Finset (Fin d)) (j : ℕ)
    (p : MvPolynomial (Fin d) ℝ) (s : Fin d → ℝ) :
    latticeCoeff b H j p (1 - s) = (-1) ^ j * latticeCoeff b H j p s := by
  induction j generalizing p s with
  | zero => simp [latticeCoeff]
  | succ j ih =>
    choose C hC using fun i => exists_shiftBounded_latticeCoeff b H j (gaussDeriv b i p)
    rw [latticeCoeff, latticeCoeff, shiftAverage_reflect (fun i s => ih (gaussDeriv b i p) s) hC,
      pow_succ]
    ring

/-- The sum of a function over the lattice points of a box in a region and, with a sign, over the
reflected region. -/
def boxPair (δ : ℕ) (H : Finset (Fin d)) (x : ℝ) (r : Fin d → ℝ) (L : ℝ)
    (f : (Fin d → ℝ) → ℝ) : ℝ :=
  x ^ d * (∑ g ∈ boxPoints x r L H, f (fun i => x * (g i + r i)) +
    (-1) ^ δ * ∑ g ∈ boxPoints x (1 - r) L H, f fun i => -(x * (g i + (1 - r) i)))

/-- Sums of functions. -/
theorem boxPair_sum {ι : Type*} (s : Finset ι) (δ : ℕ) (H : Finset (Fin d)) (x : ℝ) (r : Fin d → ℝ)
    (L : ℝ) (c : ι → ℝ) (f : ι → (Fin d → ℝ) → ℝ) :
    boxPair δ H x r L (fun y => ∑ i ∈ s, c i * f i y) = ∑ i ∈ s, c i * boxPair δ H x r L (f i) := by
  simp only [boxPair]
  rw [Finset.sum_comm, Finset.sum_comm (s := boxPoints x (1 - r) L H)]
  simp only [← Finset.mul_sum]
  rw [Finset.mul_sum s, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Multiples of functions. -/
theorem boxPair_const_mul (δ : ℕ) (H : Finset (Fin d)) (x : ℝ) (r : Fin d → ℝ) (L c : ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    boxPair δ H x r L (fun y => c * f y) = c * boxPair δ H x r L f := by
  simp only [boxPair, ← Finset.mul_sum]
  ring

/-- Differences of functions. -/
theorem boxPair_sub (δ : ℕ) (H : Finset (Fin d)) (x : ℝ) (r : Fin d → ℝ) (L : ℝ)
    (f f' : (Fin d → ℝ) → ℝ) :
    boxPair δ H x r L (fun y => f y - f' y) = boxPair δ H x r L f - boxPair δ H x r L f' := by
  simp only [boxPair, Finset.sum_sub_distrib]
  ring

/-- Domination by a nonnegative function. -/
theorem abs_boxPair_le {δ : ℕ} {H : Finset (Fin d)} {x : ℝ} (hx : 0 < x) {r : Fin d → ℝ} {L c : ℝ}
    {f f' : (Fin d → ℝ) → ℝ} (h : ∀ y, (∀ i, |y i| ≤ L) → |f y| ≤ c * f' y) :
    |boxPair δ H x r L f| ≤ c * boxPair 0 H x r L f' := by
  have h1 : |∑ g ∈ boxPoints x r L H, f (fun i => x * (g i + r i))| ≤
      c * ∑ g ∈ boxPoints x r L H, f' fun i => x * (g i + r i) := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg =>
      h _ ((mem_boxPoints hx _ _ _ _).mp hg).1)
  have h2 : |∑ g ∈ boxPoints x (1 - r) L H, f (fun i => -(x * (g i + (1 - r) i)))| ≤
      c * ∑ g ∈ boxPoints x (1 - r) L H, f' fun i => -(x * (g i + (1 - r) i)) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg => h _ fun i => ?_)
    rw [abs_neg]
    exact ((mem_boxPoints hx _ _ _ _).mp hg).1 i
  rw [boxPair, boxPair, abs_mul, abs_of_pos (pow_pos hx d), pow_zero, one_mul, mul_left_comm,
    mul_add c]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 ?_)) (pow_pos hx d).le
  rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- **Parity of a lattice sum over a region and its reflection.** -/
theorem exists_parityApprox_lattice {b : Fin d → V} (hb : LinearIndependent ℝ b)
    (H : Finset (Fin d)) (J : ℕ) (p : MvPolynomial (Fin d) ℝ) (ε : ℕ)
    (hp : ∀ y : Fin d → ℝ, eval (fun i => -y i) p = (-1) ^ ε * eval y p) : ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (δ m : ℕ) (r : ℕ → Fin d → ℝ), (∀ N, r N ∈ Set.Icc (0 : Fin d → ℝ) 1) →
        (∀ N, ∀ i ∈ H, r N i = 0) →
          ParityApprox (δ + ε) J m Λ fun N => boxPair δ H (mesh N) (r N) m (polyGauss b p) := by
  obtain ⟨c, hc, htail⟩ := exists_finite_sum_error hb H
  obtain ⟨C₁, hC₁, h1⟩ := htail p
  obtain ⟨C₂, hC₂, h2⟩ := exists_latticeSum_expansion hb H (J + 1) p
  obtain ⟨C₃, hC₃, h3⟩ := exists_tail_le J 0 hc
  let q : ℕ → ℝ := fun j => latticeCoeff b H j p 0
  refine ⟨2 * (∑ j ∈ range (J + 1), |q j| + (C₁ * C₃ + C₂)), by positivity, fun δ m r hr hr0 =>
    ⟨fun j => (1 + (-1) ^ (δ + ε + j)) * q j, fun j hj => ?_, fun j hj => ?_, fun N hN => ?_⟩⟩
  · have h4 := Finset.single_le_sum (f := fun j => |q j|) (fun j _ => abs_nonneg _) hj
    have h5 : |(1 : ℝ) + (-1) ^ (δ + ε + j)| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_pow, abs_neg, abs_one, one_pow]
      norm_num
    rw [abs_mul]
    refine mul_le_mul h5 ?_ (abs_nonneg _) zero_le_two
    exact h4.trans (le_add_of_nonneg_right (by positivity))
  · beta_reduce
    rw [add_comm, Odd.neg_one_pow (by rwa [add_comm]), neg_add_cancel, zero_mul]
  · have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
    have hx : mesh N ∈ Set.Ioc (0 : ℝ) 1 := ⟨mesh_pos hN0, mesh_le_one N⟩
    have hr' : 1 - r N ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
      ⟨sub_nonneg.mpr (hr N).2, sub_le_self _ (hr N).1⟩
    have k3 := h3 m N hN
    rw [pow_zero, mul_one] at k3
    have hx' := pow_nonneg hx.1.le (J + 1)
    have hone (s : Fin d → ℝ) (hs : s ∈ Set.Icc (0 : Fin d → ℝ) 1) :
        |mesh N ^ d * ∑ g ∈ boxPoints (mesh N) s m H, polyGauss b p (fun i =>
          mesh N * (g i + s i)) - ∑ j ∈ range (J + 1), latticeCoeff b H j p s * mesh N ^ j| ≤
            (C₁ * C₃ + C₂) * mesh N ^ (J + 1) := by
      have k1 := h1 _ hx _ hs m (boxPoints (mesh N) s m H) m.cast_nonneg
        (fun g hg => ((mem_boxPoints hx.1 _ _ _ _).mp hg).2) fun g hg hg' =>
          (mem_boxPoints hx.1 _ _ _ _).mpr ⟨hg', hg⟩
      have k2 := h2 _ hx _ hs
      refine (abs_sub_le _ _ _).trans ((add_le_add k1 k2).trans ?_)
      rw [add_mul, mul_assoc C₁]
      exact add_le_add_left (mul_le_mul_of_nonneg_left k3 hC₁) _
    have hplus := hone (r N) (hr N)
    have hminus := hone (1 - r N) hr'
    have k4 (j : ℕ) : latticeCoeff b H j p (r N) = q j :=
      latticeCoeff_congr hb j p fun i hi => hr0 N i hi
    simp only [latticeCoeff_reflect, k4] at hplus hminus
    have hneg (y : Fin d → ℝ) : polyGauss b p (fun i => -y i) = (-1) ^ ε * polyGauss b p y := by
      rw [polyGauss, polyGauss, hp]
      simp only [neg_smul, Finset.sum_neg_distrib, norm_neg]
      ring
    have k5 : boxPair δ H (mesh N) (r N) m (polyGauss b p) -
        ∑ j ∈ range (J + 1), (1 + (-1) ^ (δ + ε + j)) * q j * mesh N ^ j =
        (mesh N ^ d * ∑ g ∈ boxPoints (mesh N) (r N) m H, polyGauss b p (fun i =>
          mesh N * (g i + r N i)) - ∑ j ∈ range (J + 1), q j * mesh N ^ j) + (-1) ^ (δ + ε) *
        (mesh N ^ d * ∑ g ∈ boxPoints (mesh N) (1 - r N) m H, polyGauss b p (fun i =>
          mesh N * (g i + (1 - r N) i)) -
            ∑ j ∈ range (J + 1), (-1) ^ j * q j * mesh N ^ j) := by
      rw [boxPair]
      simp only [hneg]
      rw [← Finset.mul_sum, mul_sub, Finset.mul_sum (range (J + 1)) _ ((-1 : ℝ) ^ (δ + ε))]
      have k6 : ∑ j ∈ range (J + 1), (1 + (-1) ^ (δ + ε + j)) * q j * mesh N ^ j =
          ∑ j ∈ range (J + 1), q j * mesh N ^ j +
            ∑ j ∈ range (J + 1), (-1) ^ (δ + ε) * ((-1) ^ j * q j * mesh N ^ j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add _ (δ + ε)]
        ring
      rw [k6, pow_add (-1 : ℝ) δ ε]
      ring
    rw [k5]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine (add_le_add hplus hminus).trans ?_
    have h6 : 0 ≤ ∑ j ∈ range (J + 1), |q j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    nlinarith [mul_nonneg h6 hx']

end HearingTetrahedra.InsertionGerm
