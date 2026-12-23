import HearingTetrahedra.BridgeGerm.LatticeExpansion

/-!
# Shifts along full lines, and finite sums

The coefficients of the expansion of a lattice sum do not depend on the shift in the coordinates
that run over a full line.  A finite sum over the lattice points in a large box differs from the
complete lattice sum by a Gaussian tail.
-/

noncomputable section

open Filter MeasureTheory MvPolynomial
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Polynomials times the Gaussian of independent directions are integrable. -/
theorem integrable_polyGauss {b : Fin d → V} (hb : LinearIndependent ℝ b)
    (p : MvPolynomial (Fin d) ℝ) : Integrable (polyGauss b p) := by
  obtain ⟨κ, hκ, h⟩ := exists_polyGauss_decay hb
  obtain ⟨C, _, h1⟩ := h p
  exact Integrable.mono' ((integrable_exp_neg_sum_sq hκ).const_mul C)
    (continuous_polyGauss b p).aestronglyMeasurable (Eventually.of_forall h1)

/-- The integral over a region is unchanged by a translation along a full line. -/
theorem setIntegral_orthant_shift {H : Finset (Fin d)} {i : Fin d} (hi : i ∉ H)
    (f : (Fin d → ℝ) → ℝ) (t : ℝ) :
    ∫ y in orthant H, f (fun j => y j + t * (Pi.single i 1 : Fin d → ℝ) j) =
      ∫ y in orthant H, f y := by
  rw [← integral_indicator (measurableSet_orthant H), ← integral_indicator (measurableSet_orthant H),
    ← integral_add_right_eq_self ((orthant H).indicator f)
      (fun j => t * (Pi.single i 1 : Fin d → ℝ) j)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  have h : y + (fun j => t * (Pi.single i 1 : Fin d → ℝ) j) ∈ orthant H ↔ y ∈ orthant H := by
    refine forall₂_congr fun j hj => ?_
    have hij : j ≠ i := fun h => hi (h ▸ hj)
    simp [hij]
  by_cases hy : y ∈ orthant H
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (h.mpr hy)]
    rfl
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem fun k => hy (h.mp k)]

/-- The integral of a derivative along a full line vanishes. -/
theorem coneIntegral_gaussDeriv {b : Fin d → V} (hb : LinearIndependent ℝ b)
    {H : Finset (Fin d)} {i : Fin d} (hi : i ∉ H) (p : MvPolynomial (Fin d) ℝ) :
    coneIntegral b H (gaussDeriv b i p) = 0 := by
  let e : Fin d → ℝ := Pi.single i 1
  let q := gaussDeriv b i p
  have hline (y : Fin d → ℝ) (t : ℝ) : HasDerivAt (fun t => polyGauss b p fun j => y j + t * e j)
      (polyGauss b q fun j => y j + t * e j) t := by
    refine (hasDerivAt_polyGauss_line b p y e t).congr_deriv ?_
    rw [Finset.sum_eq_single i]
    · simp [e, q]
    · intro j _ hj
      simp [e, hj]
    · exact fun h => absurd (Finset.mem_univ i) h
  have hcont (r : MvPolynomial (Fin d) ℝ) : Continuous fun w : ℝ × (Fin d → ℝ) =>
      polyGauss b r fun j => w.2 j + w.1 * e j :=
    (continuous_polyGauss b r).comp (by fun_prop)
  have hFTC (y : Fin d → ℝ) : (polyGauss b p fun j => y j + 1 * e j) - polyGauss b p y =
      ∫ t in Set.Ioc (0 : ℝ) 1, polyGauss b q fun j => y j + t * e j := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ => hline y t)
      (((hcont q).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    simp only [zero_mul, add_zero] at h
    exact h.symm
  have hshift (r : MvPolynomial (Fin d) ℝ) (t : ℝ) :
      Integrable fun y : Fin d → ℝ => polyGauss b r fun j => y j + t * e j :=
    (integrable_polyGauss hb r).comp_add_right (fun j => t * e j)
  have h0 : ∫ y in orthant H, ((polyGauss b p fun j => y j + 1 * e j) - polyGauss b p y) = 0 := by
    rw [integral_sub (hshift p 1).integrableOn (integrable_polyGauss hb p).integrableOn,
      setIntegral_orthant_shift hi, sub_self]
  obtain ⟨κ, hκ, hdecay⟩ := exists_polyGauss_decay hb
  obtain ⟨C, hC, hq⟩ := hdecay q
  have hprod : Integrable (Function.uncurry fun (y : Fin d → ℝ) (t : ℝ) =>
      polyGauss b q fun j => y j + t * e j)
      ((volume.restrict (orthant H)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    refine Integrable.mono' (g := fun w => C * Real.exp κ *
      Real.exp (-(κ / 2 * ∑ j, w.1 j ^ 2)))
      (((integrable_exp_neg_sum_sq (half_pos hκ)).integrableOn.const_mul _).comp_fst _)
      ((hcont q).comp continuous_swap).aestronglyMeasurable ?_
    have h4 : ∀ᵐ w ∂((volume.restrict (orthant H)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))),
        w.2 ∈ Set.Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    refine h4.mono fun w hw => (hq _).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    have h5 : ∑ j, w.1 j ^ 2 ≤ ∑ j, (2 * (w.1 j + w.2 * e j) ^ 2 + 2 * e j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rcases eq_or_ne j i with rfl | hj
      · simp only [e, Pi.single_eq_same, mul_one]
        nlinarith [hw.1, hw.2, sq_nonneg (w.1 j + 2 * w.2)]
      · simp only [e, Pi.single_eq_of_ne hj, mul_zero, add_zero]
        nlinarith [sq_nonneg (w.1 j)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h5
    have h6 : ∑ j, e j = 1 := by simp [e]
    rw [h6] at h5
    nlinarith
  simp_rw [hFTC] at h0
  rw [integral_integral_swap hprod] at h0
  simp_rw [e, setIntegral_orthant_shift hi] at h0
  simpa [coneIntegral, q] using h0

/-- The coefficients of a derivative along a full line vanish. -/
theorem latticeCoeff_gaussDeriv {b : Fin d → V} (hb : LinearIndependent ℝ b)
    {H : Finset (Fin d)} {i : Fin d} (hi : i ∉ H) (j : ℕ) (p : MvPolynomial (Fin d) ℝ)
    (s : Fin d → ℝ) : latticeCoeff b H j (gaussDeriv b i p) s = 0 := by
  induction j generalizing p s with
  | zero => exact coneIntegral_gaussDeriv hb hi p
  | succ j ih =>
    rw [latticeCoeff, shiftAverage]
    simp_rw [fun l => gaussDeriv_comm b l i p, ih]
    simp

/-- **The coefficients do not depend on the shift along full lines.** -/
theorem latticeCoeff_congr {b : Fin d → V} (hb : LinearIndependent ℝ b) {H : Finset (Fin d)}
    (j : ℕ) (p : MvPolynomial (Fin d) ℝ) {s s' : Fin d → ℝ} (h : ∀ i ∈ H, s i = s' i) :
    latticeCoeff b H j p s = latticeCoeff b H j p s' := by
  induction j generalizing p s s' with
  | zero => rfl
  | succ j ih =>
    rw [latticeCoeff, latticeCoeff, shiftAverage, shiftAverage]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ H
    · rw [h i hi, ih (s' := interpolate s' w)]
      intro l hl
      simp only [interpolate, h l hl]
    · rw [latticeCoeff_gaussDeriv hb hi, latticeCoeff_gaussDeriv hb hi, mul_zero, mul_zero]

/-- The points with given integer parts. -/
def floorCell (g : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i => Set.Ico (g i : ℝ) (g i + 1)

/-- Points of a cell have the given integer parts. -/
theorem mem_floorCell {g : Fin d → ℤ} {v : Fin d → ℝ} : v ∈ floorCell g ↔ ∀ i, ⌊v i⌋ = g i := by
  simp [floorCell, Int.floor_eq_iff]

/-- Lattice points of the region. -/
def InOrthant (H : Finset (Fin d)) (g : Fin d → ℤ) : Prop := ∀ i ∈ H, 0 ≤ g i

/-- **Finite sums.**  A sum over a finite set of lattice points of the region which contains all
points of a box differs from the complete sum by a Gaussian tail. -/
theorem exists_finite_sum_error {b : Fin d → V} (hb : LinearIndependent ℝ b)
    (H : Finset (Fin d)) : ∃ c : ℝ, 0 < c ∧ ∀ p : MvPolynomial (Fin d) ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ (L : ℝ) (G : Finset (Fin d → ℤ)),
        0 ≤ L → (∀ g ∈ G, InOrthant H g) →
          (∀ g, InOrthant H g → (∀ i, |x * (g i + s i)| ≤ L) → g ∈ G) →
            |x ^ d * ∑ g ∈ G, polyGauss b p (fun i => x * (g i + s i)) - latticeSum b H x s p| ≤
              C * Real.exp (-(c * L ^ 2)) := by
  classical
  obtain ⟨κ, hκ, hcoer⟩ := exists_coercive hb
  let r : ℝ := √(1 / 2)
  have hr : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hb' : LinearIndependent ℝ fun i => r • b i :=
    hb.units_smul fun _ => Units.mk0 r hr0
  obtain ⟨κ', hκ', hdom⟩ := exists_summand_bound hb'
  have hsplit (p : MvPolynomial (Fin d) ℝ) (y : Fin d → ℝ) : polyGauss b p y =
      polyGauss (fun i => r • b i) p y * Real.exp (-(‖∑ j, y j • b j‖ ^ 2 / 2)) := by
    have h1 : ∑ j, y j • r • b j = r • ∑ j, y j • b j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    rw [polyGauss, polyGauss, h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hr, mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  refine ⟨κ / 2, half_pos hκ, fun p => ?_⟩
  obtain ⟨C, hC, h1⟩ := hdom p
  refine ⟨C * ∫ y : Fin d → ℝ, Real.exp (-(κ' * ∑ i, y i ^ 2)),
    mul_nonneg hC (integral_nonneg fun _ => (Real.exp_pos _).le),
    fun x hx s hs L G hL hG hbox => ?_⟩
  obtain ⟨hint, hval⟩ := integrable_meshWeight (d := d) hκ' hx.1
  let f : (Fin d → ℝ) → ℝ := fun v => x ^ d * polyGauss b p fun i => x * (⌊v i⌋ + s i)
  have hfm : Measurable f := measurable_summand b p x measurable_id measurable_const
  have hf1 (v : Fin d → ℝ) : |f v| ≤ C * meshWeight κ' x v *
      Real.exp (-(‖∑ j, (x * (⌊v j⌋ + s j)) • b j‖ ^ 2 / 2)) := by
    simp only [f]
    rw [hsplit, ← mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (h1 x hx s hs v) (Real.exp_pos _).le
  have hw0 (v : Fin d → ℝ) : 0 ≤ C * meshWeight κ' x v :=
    mul_nonneg hC (meshWeight_nonneg hx.1.le v)
  have hfint : Integrable f := Integrable.mono' (hint.const_mul C) hfm.aestronglyMeasurable
    (Eventually.of_forall fun v => (hf1 v).trans (mul_le_of_le_one_right (hw0 v)
      (Real.exp_le_one_iff.mpr (by have := sq_nonneg ‖∑ j, (x * (⌊v j⌋ + s j)) • b j‖; linarith))))
  let T : Set (Fin d → ℝ) := ⋃ g ∈ G, floorCell g
  have hcell (g : Fin d → ℤ) : MeasurableSet (floorCell g) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hT : MeasurableSet T := Finset.measurableSet_biUnion G fun g _ => hcell g
  have hTsub : T ⊆ orthant H := by
    intro v hv i hi
    obtain ⟨g, hg, hvg⟩ := Set.mem_iUnion₂.mp hv
    have h2 := hG g hg i hi
    rw [← mem_floorCell.mp hvg i] at h2
    exact Int.floor_nonneg.mp h2
  have hsum : ∫ v in T, f v = x ^ d * ∑ g ∈ G, polyGauss b p fun i => x * (g i + s i) := by
    rw [integral_biUnion_finset G (fun g _ => hcell g) ?_ fun g _ => hfint.integrableOn,
      Finset.mul_sum]
    · refine Finset.sum_congr rfl fun g _ => ?_
      have h2 : ∀ v ∈ floorCell g, f v = x ^ d * polyGauss b p fun i => x * (g i + s i) := by
        intro v hv
        simp only [f, mem_floorCell.mp hv]
      rw [setIntegral_congr_fun (hcell g) h2, setIntegral_const]
      have h3 : (volume : Measure (Fin d → ℝ)).real (floorCell g) = 1 := by
        rw [Measure.real, floorCell, volume_pi_pi]
        simp
      rw [h3, one_smul]
    · intro g _ g' _ hne
      refine Set.disjoint_left.mpr fun v h2 h3 => hne (funext fun i => ?_)
      rw [← mem_floorCell.mp h2 i, mem_floorCell.mp h3 i]
  have hdiff : ∫ v in orthant H \ T, f v = latticeSum b H x s p - ∫ v in T, f v :=
    setIntegral_sdiff hT hfint.integrableOn hTsub
  rw [← hsum, abs_sub_comm, ← hdiff, ← hval, ← integral_const_mul, ← integral_mul_const]
  have hbound : ∀ᵐ v ∂(volume.restrict (orthant H \ T)), ‖f v‖ ≤
      C * meshWeight κ' x v * Real.exp (-(κ / 2 * L ^ 2)) := by
    refine (ae_restrict_mem ((measurableSet_orthant H).diff hT)).mono fun v hv => ?_
    refine (hf1 v).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hw0 v))
    have h2 : ∃ i, L < |x * (⌊v i⌋ + s i)| := by
      by_contra h
      push Not at h
      refine hv.2 (Set.mem_iUnion₂.mpr ⟨fun i => ⌊v i⌋, hbox _ (fun i hi => ?_) h,
        mem_floorCell.mpr fun i => rfl⟩)
      exact Int.floor_nonneg.mpr (hv.1 i hi)
    obtain ⟨i, hi⟩ := h2
    have h3 := hcoer fun j => x * (⌊v j⌋ + s j)
    have h4 : (x * (⌊v i⌋ + s i)) ^ 2 ≤ ∑ j, (x * (⌊v j⌋ + s j)) ^ 2 :=
      Finset.single_le_sum (f := fun j => (x * (⌊v j⌋ + s j)) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    have h5 : L ^ 2 ≤ (x * (⌊v i⌋ + s i)) ^ 2 := by
      rw [← sq_abs (x * _)]
      exact pow_le_pow_left₀ hL hi.le 2
    nlinarith [mul_le_mul_of_nonneg_left (h5.trans h4) hκ.le]
  exact (norm_integral_le_of_norm_le ((hint.const_mul C).mul_const _).integrableOn hbound).trans
    (setIntegral_le_integral ((hint.const_mul C).mul_const _)
      (Eventually.of_forall fun v => mul_nonneg (hw0 v) (Real.exp_pos _).le))

end HearingTetrahedra.BridgeGerm
