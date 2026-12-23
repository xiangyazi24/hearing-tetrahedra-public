import HearingTetrahedra.BridgeLaw.Kernel
import HearingTetrahedra.BridgeLaw.PiSlices
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cyclic Gaussian integrals and random loops

A cyclic product of heat kernels is the density of a closed random walk.  The
walk is obtained from independent Gaussian increments by subtracting the
linear interpolation of its endpoint.  Integrating over the starting point turns
the cyclic integral over a set `U` into the mean volume of the set of starting
points whose translated loop stays in `U`.
-/

noncomputable section

open MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The closed loop made from `n` increments: partial sums minus the linear
interpolation of the total sum. The first position is the origin. -/
def loop {n : ℕ} (d : Fin n → V) (j : Fin n) : V :=
  Fin.partialSum d j.castSucc - ((j : ℝ) / n) • Fin.partialSum d (Fin.last n)

/-- The closed loop with first position zero and the remaining positions `y`. -/
def based {m : ℕ} (y : Fin m → V) : Fin (m + 1) → V := Fin.cons 0 y

/-- The starting points whose translated positions all lie in `U`. -/
def survivors {n : ℕ} (U : Set V) (z : Fin n → V) : Set V := {x | ∀ j, x + z j ∈ U}

/-- The linear drift added to the positions after the first. -/
def drift (m : ℕ) (q : V) (k : Fin m) : V := (((k : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) • q

omit [InnerProductSpace ℝ V] in
/-- The first position of a based loop. -/
@[simp] theorem based_zero {m : ℕ} (y : Fin m → V) : based y 0 = 0 := rfl

omit [InnerProductSpace ℝ V] in
/-- The later positions of a based loop. -/
@[simp] theorem based_succ {m : ℕ} (y : Fin m → V) (k : Fin m) : based y k.succ = y k := rfl

/-- Drifted positions at the start of each step. -/
theorem drifted_castSucc {m : ℕ} (y : Fin m → V) (q : V) (i : Fin (m + 1)) :
    (Fin.cons 0 (Fin.snoc (α := fun _ => V) (y + drift m q) q) : Fin (m + 2) → V) i.castSucc =
      based y i + ((i : ℝ) / ((m + 1 : ℕ) : ℝ)) • q := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc, based_succ, Pi.add_apply, drift,
      Fin.val_succ, Nat.cast_add (k : ℕ) 1, Nat.cast_one]

/-- Drifted positions at the end of each step. -/
theorem drifted_succ {m : ℕ} (y : Fin m → V) (q : V) (i : Fin (m + 1)) :
    (Fin.cons 0 (Fin.snoc (α := fun _ => V) (y + drift m q) q) : Fin (m + 2) → V) i.succ =
      based y (finRotate (m + 1) i) + (((i : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) • q := by
  rw [Fin.cons_succ]
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [Fin.snoc_last, finRotate_last, based_zero, zero_add, Fin.val_last, Nat.cast_add,
      Nat.cast_one, div_self (by positivity), one_smul]
  · rw [Fin.snoc_castSucc, finRotate_apply, Fin.coeSucc_eq_succ, based_succ, Pi.add_apply,
      drift, Fin.val_castSucc]

omit [InnerProductSpace ℝ V] in
/-- The increments of a based loop add up to zero. -/
theorem sum_based_increments {m : ℕ} (y : Fin m → V) :
    ∑ i, (based y (finRotate (m + 1) i) - based y i) = 0 := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate (m + 1)) (based y), sub_self]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- A based loop depends measurably on its free positions. -/
@[fun_prop]
theorem measurable_based {m : ℕ} : Measurable (based (V := V) (m := m)) := measurable_cons m 0

/-- The loop depends measurably on its increments. -/
@[fun_prop]
theorem measurable_loop {n : ℕ} : Measurable (loop (V := V) (n := n)) := by
  refine measurable_pi_iff.mpr fun j => ?_
  exact (measurable_partialSum _).sub ((measurable_partialSum _).const_smul _)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The volume of the surviving starting points is measurable in the loop. -/
theorem measurable_volume_survivors [SecondCountableTopology V] {n : ℕ} (μ : Measure V)
    [SFinite μ] {U : Set V} (hU : MeasurableSet U) :
    Measurable fun z : Fin n → V => μ (survivors U z) := by
  have hs : MeasurableSet {p : (Fin n → V) × V | ∀ j, p.2 + p.1 j ∈ U} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      (measurable_snd.add ((measurable_pi_apply j).comp measurable_fst)) hU
  exact measurable_measure_prodMk_left hs

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The kernel factors of the drifted positions separate from the endpoint. -/
theorem prod_density_drifted {m : ℕ} {s : ℝ} (hs : 0 < s) (y : Fin m → V) (q : V) :
    ∏ i : Fin (m + 1), gaussDensity s
        ((Fin.cons 0 (Fin.snoc (α := fun _ => V) (y + drift m q) q) : Fin (m + 2) → V) i.succ -
          (Fin.cons 0 (Fin.snoc (α := fun _ => V) (y + drift m q) q) : Fin (m + 2) → V)
            i.castSucc) =
      (∏ i, gaussDensity s (based y (finRotate (m + 1) i) - based y i)) *
        ENNReal.ofReal (Real.exp (-‖q‖ ^ 2 / (4 * ((m + 1 : ℕ) * s)))) := by
  have he (i : Fin (m + 1)) :
      (Fin.cons 0 (Fin.snoc (α := fun _ => V) (y + drift m q) q) : Fin (m + 2) → V) i.succ -
        (Fin.cons 0 (Fin.snoc (α := fun _ => V) (y + drift m q) q) : Fin (m + 2) → V)
          i.castSucc =
      (based y (finRotate (m + 1) i) - based y i) + (((m + 1 : ℕ) : ℝ))⁻¹ • q := by
    rw [drifted_succ, drifted_castSucc, add_div, add_smul, one_div]
    abel
  simp_rw [he]
  unfold gaussDensity
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => gaussKernel_nonneg hs _,
    ← ENNReal.ofReal_prod_of_nonneg fun i _ => gaussKernel_nonneg hs _,
    prod_gaussKernel_drift (Nat.succ_ne_zero m) hs _ (sum_based_increments y),
    ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => gaussKernel_nonneg hs _)]

/-- Integration over independent increments equals, up to the free return
density, integration against the cyclic product over based loops. -/
theorem lintegral_loop {m : ℕ} {s : ℝ} (hs : 0 < s) {F : (Fin (m + 1) → V) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ d : Fin (m + 1) → V, (∏ i, gaussDensity s (d i)) * F (loop d) =
      ENNReal.ofReal ((4 * Real.pi * ((m + 1 : ℕ) * s)) ^ ((finrank ℝ V : ℝ) / 2)) *
        ∫⁻ y : Fin m → V,
          (∏ i, gaussDensity s (based y (finRotate (m + 1) i) - based y i)) * F (based y) := by
  let pos (w : Fin (m + 1) → V) : Fin (m + 2) → V := Fin.cons 0 w
  let H (w : Fin (m + 1) → V) : ℝ≥0∞ :=
    (∏ i : Fin (m + 1), gaussDensity s (pos w i.succ - pos w i.castSucc)) *
      F (fun j => pos w j.castSucc - ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) • pos w (Fin.last (m + 1)))
  have hpos : Measurable pos := measurable_cons (m + 1) 0
  have hposi (i : Fin (m + 2)) : Measurable fun w => pos w i := (measurable_pi_apply i).comp hpos
  have hH : Measurable H := by
    refine Measurable.mul ?_ (hF.comp ?_)
    · exact Finset.measurable_prod _ fun i _ =>
        (measurable_gaussDensity s).comp ((hposi _).sub (hposi _))
    · exact measurable_pi_iff.mpr fun j => (hposi _).sub ((hposi _).const_smul _)
  have hsum (d : Fin (m + 1) → V) (i : Fin (m + 2)) :
      pos (fun j => 0 + Fin.partialSum d j.succ) i = Fin.partialSum d i := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [pos]
    · simp [pos]
  have h1 (d : Fin (m + 1) → V) : (∏ i, gaussDensity s (d i)) * F (loop d) =
      H (fun j => 0 + Fin.partialSum d j.succ) := by
    simp only [H, hsum]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.partialSum_succ, add_sub_cancel_left]
  simp_rw [h1]
  have h2 := lintegral_partialSum (volume : Measure V) (m + 1) 0 hH
  have h3 := lintegral_pi_snoc (volume : Measure V) hH
  rw [volume_pi, volume_pi, h2, h3]
  have hdrift (q : V) (y : Fin m → V) :
      H (Fin.snoc (α := fun _ => V) (y + drift m q) q) =
        ((∏ i, gaussDensity s (based y (finRotate (m + 1) i) - based y i)) * F (based y)) *
          ENNReal.ofReal (Real.exp (-‖q‖ ^ 2 / (4 * ((m + 1 : ℕ) * s)))) := by
    simp only [H, pos]
    rw [prod_density_drifted hs, mul_right_comm]
    congr 3
    funext j
    rw [drifted_castSucc, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last, add_sub_cancel_right]
  have hm : Measurable fun y : Fin m → V =>
      (∏ i, gaussDensity s (based y (finRotate (m + 1) i) - based y i)) * F (based y) := by
    fun_prop
  have h4 (q : V) : ∫⁻ w : Fin m → V, H (Fin.snoc (α := fun _ => V) w q)
        ∂Measure.pi (fun _ => volume) =
      (∫⁻ y : Fin m → V, (∏ i, gaussDensity s (based y (finRotate (m + 1) i) - based y i)) *
        F (based y) ∂Measure.pi (fun _ => volume)) *
        ENNReal.ofReal (Real.exp (-‖q‖ ^ 2 / (4 * ((m + 1 : ℕ) * s)))) := by
    rw [← lintegral_add_right_eq_self _ (drift m q)]
    simp_rw [hdrift q]
    exact lintegral_mul_const _ hm
  simp_rw [h4]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_sq (by positivity), mul_comm]

/-- A cyclic integral over the positions, separated into a based loop and its
starting point. -/
theorem lintegral_cyclic {m : ℕ} (s : ℝ) {U : Set V} (hU : MeasurableSet U) :
    ∫⁻ x in Set.univ.pi (fun _ : Fin (m + 1) => U),
        ∏ i, gaussDensity s (x (finRotate (m + 1) i) - x i) =
      ∫⁻ y : Fin m → V, (∏ i, gaussDensity s (based y (finRotate (m + 1) i) - based y i)) *
        volume (survivors U (based y)) := by
  have hR : MeasurableSet (Set.univ.pi fun _ : Fin (m + 1) => U) :=
    MeasurableSet.univ_pi fun _ => hU
  let P (x : Fin (m + 1) → V) : ℝ≥0∞ := ∏ i, gaussDensity s (x (finRotate (m + 1) i) - x i)
  have hP : Measurable P := by
    simp only [P]
    fun_prop
  rw [← lintegral_indicator hR, volume_pi, lintegral_pi_cons _ (hP.indicator hR)]
  have hcons (a : V) (y : Fin m → V) :
      (Fin.cons a (y + fun _ => a) : Fin (m + 1) → V) = fun j => a + based y j := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simp [add_comm]
  have hshift (a : V) : ∫⁻ y : Fin m → V, (Set.univ.pi fun _ : Fin (m + 1) => U).indicator P
        (Fin.cons a y) ∂Measure.pi (fun _ => volume) =
      ∫⁻ y : Fin m → V, P (based y) * (survivors U (based y)).indicator 1 a
        ∂Measure.pi (fun _ => volume) := by
    rw [← lintegral_add_right_eq_self _ (fun _ : Fin m => a)]
    refine lintegral_congr fun y => ?_
    rw [hcons]
    by_cases h : ∀ j, a + based y j ∈ U
    · rw [Set.indicator_of_mem (by simpa using h), Set.indicator_of_mem (show a ∈ survivors U (based y) from h), Pi.one_apply, mul_one]
      simp [P]
    · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_notMem (show a ∉ survivors U (based y) from h), mul_zero]
  simp_rw [hshift]
  have hset : MeasurableSet {p : V × (Fin m → V) | p.1 ∈ survivors U (based p.2)} := by
    have : {p : V × (Fin m → V) | p.1 ∈ survivors U (based p.2)} =
        ⋂ j, {p : V × (Fin m → V) | p.1 + based p.2 j ∈ U} := by
      ext p
      simp [survivors]
    rw [this]
    exact MeasurableSet.iInter fun j => (measurable_fst.add
      ((measurable_pi_apply j).comp (measurable_based.comp measurable_snd))) hU
  have hind : Measurable fun p : V × (Fin m → V) =>
      (survivors U (based p.2)).indicator (1 : V → ℝ≥0∞) p.1 :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator hset
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun y => ?_
    have hy : MeasurableSet (survivors U (based y)) := measurable_prodMk_right hset
    rw [lintegral_const_mul _ (measurable_one.indicator hy), lintegral_indicator_one hy]
  · exact ((hP.comp (measurable_based.comp measurable_snd)).mul hind).aemeasurable

/-- The cyclic Gaussian integral over a measurable set is the mean volume of
starting points for which the translated Gaussian loop stays in the set. -/
theorem cyclic_eq_survival {n : ℕ} (hn : n ≠ 0) {s : ℝ} (hs : 0 < s) {U : Set V}
    (hU : MeasurableSet U) :
    ENNReal.ofReal ((4 * Real.pi * (n * s)) ^ ((finrank ℝ V : ℝ) / 2)) *
        ∫⁻ x in Set.univ.pi (fun _ : Fin n => U),
          ∏ i, gaussDensity s (x (finRotate n i) - x i) =
      ∫⁻ d, volume (survivors U (loop d)) ∂Measure.pi (fun _ : Fin n => gaussMeasure V s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have : IsProbabilityMeasure ((volume : Measure V).withDensity (gaussDensity s)) :=
    isProbabilityMeasure_gaussMeasure hs
  have hF := measurable_volume_survivors (n := m + 1) (volume : Measure V) hU
  have hw := lintegral_pi_withDensity (volume : Measure V) (measurable_gaussDensity s)
    (fun _ => ENNReal.ofReal_lt_top) (m + 1) (hF.comp measurable_loop)
  rw [Nat.succ_eq_add_one, lintegral_cyclic s hU, ← lintegral_loop hs hF]
  exact hw.symm

end HearingTetrahedra.BridgeLaw
