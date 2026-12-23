import HearingTetrahedra.BridgeGerm.LatticeIntegral
import HearingTetrahedra.BridgeGerm.PolyGaussian

/-!
# Lattice sums of polynomials times a Gaussian

A sum of a rapidly decaying function over the points of a shifted lattice in a product of lines and
half-lines is written as an integral over the integer parts.  The difference from the integral is
an average, over the shifts, of lattice sums of derivatives with one additional power of the mesh.
-/

noncomputable section

open Filter MeasureTheory MvPolynomial
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

variable {d : ℕ}

/-- The half-open unit cube. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Ico 0 1

/-- The unit cube is measurable. -/
theorem measurableSet_unitCube : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- The unit cube has volume one. -/
instance : IsProbabilityMeasure ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) :=
  ⟨by simp [unitCube, volume_pi_pi]⟩

/-- Points of the cube have vanishing integer parts. -/
theorem mem_unitCube_iff {θ : Fin d → ℝ} : θ ∈ unitCube d ↔ ∀ i, ⌊θ i⌋ = 0 := by
  simp [unitCube, Int.floor_eq_iff]

/-- The product of half-lines in the given coordinates and of lines in the others. -/
def orthant (H : Finset (Fin d)) : Set (Fin d → ℝ) := {y | ∀ i ∈ H, 0 ≤ y i}

/-- The product of lines and half-lines is measurable. -/
theorem measurableSet_orthant (H : Finset (Fin d)) : MeasurableSet (orthant H) := by
  have h : orthant H = ⋂ i ∈ H, {y | 0 ≤ y i} := by
    ext y
    simp [orthant]
  rw [h]
  exact Finset.measurableSet_biInter H fun i _ =>
    measurableSet_le measurable_const (measurable_pi_apply i)

/-- A random point splits into its integer parts and a uniform point of the cube. -/
theorem measurePreserving_floor_add :
    MeasurePreserving (fun w : (Fin d → ℝ) × (Fin d → ℝ) => fun i => (⌊w.1 i⌋ : ℝ) + w.2 i)
      ((volume : Measure (Fin d → ℝ)).prod (volume.restrict (unitCube d))) volume := by
  have hm : Measurable fun w : (Fin d → ℝ) × (Fin d → ℝ) => fun i => (⌊w.1 i⌋ : ℝ) + w.2 i :=
    measurable_pi_lambda _ fun i => ((measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp
      (Int.measurable_floor.comp ((measurable_pi_apply i).comp measurable_fst))).add
        ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨hm, Measure.ext fun A hA => ?_⟩
  let F : (Fin d → ℝ) → ℝ≥0∞ := A.indicator 1
  have hF : Measurable F := measurable_one.indicator hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one (μ := volume) hA,
    lintegral_map hF hm]
  change ∫⁻ w, (F ∘ fun w : (Fin d → ℝ) × (Fin d → ℝ) => fun i => (⌊w.1 i⌋ : ℝ) + w.2 i) w
    ∂((volume : Measure (Fin d → ℝ)).prod (volume.restrict (unitCube d))) = _
  rw [lintegral_prod _ (hF.comp hm).aemeasurable]
  have h1 := tsum_eq_lintegral_floor fun g : Fin d → ℤ =>
    ∫⁻ θ in unitCube d, F fun i => (g i : ℝ) + θ i
  refine h1.symm.trans ?_
  have hfl (g : Fin d → ℤ) : MeasurableSet {u : Fin d → ℝ | ∀ i, ⌊u i⌋ = g i} := by
    have h2 : {u : Fin d → ℝ | ∀ i, ⌊u i⌋ = g i} = ⋂ i, {u | ⌊u i⌋ = g i} := by
      ext u
      simp
    rw [h2]
    exact MeasurableSet.iInter fun i => (Int.measurable_floor.comp (measurable_pi_apply i))
      (measurableSet_singleton _)
  have h3 (g : Fin d → ℤ) : ∫⁻ θ in unitCube d, F (fun i => (g i : ℝ) + θ i) =
      ∫⁻ u, {u : Fin d → ℝ | ∀ i, ⌊u i⌋ = g i}.indicator F u := by
    rw [← lintegral_indicator measurableSet_unitCube,
      ← lintegral_add_left_eq_self ({u : Fin d → ℝ | ∀ i, ⌊u i⌋ = g i}.indicator F)
        fun i => (g i : ℝ)]
    refine lintegral_congr fun θ => ?_
    have h4 : (fun i => (g i : ℝ)) + θ ∈ {u : Fin d → ℝ | ∀ i, ⌊u i⌋ = g i} ↔ θ ∈ unitCube d := by
      rw [mem_unitCube_iff, Set.mem_ofPred_eq]
      simp only [Pi.add_apply, Int.floor_intCast_add, add_eq_left]
    by_cases h5 : θ ∈ unitCube d
    · rw [Set.indicator_of_mem h5, Set.indicator_of_mem (h4.mpr h5)]
      rfl
    · rw [Set.indicator_of_notMem h5, Set.indicator_of_notMem fun h => h5 (h4.mp h)]
  simp_rw [h3]
  rw [← lintegral_tsum fun g => (hF.indicator (hfl g)).aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [tsum_eq_single fun i => ⌊u i⌋]
  · exact Set.indicator_of_mem (s := {v : Fin d → ℝ | ∀ i, ⌊v i⌋ = ⌊u i⌋}) (fun i => rfl) _
  · intro g hg
    exact Set.indicator_of_notMem (fun h => hg (_root_.funext fun i => (h i).symm)) _

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The normalized sum over the shifted lattice, as an integral over integer parts. -/
def latticeSum (b : Fin d → V) (H : Finset (Fin d)) (x : ℝ) (s : Fin d → ℝ)
    (p : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∫ v in orthant H, x ^ d * polyGauss b p fun i => x * (⌊v i⌋ + s i)

/-- The integral over the product of lines and half-lines. -/
def coneIntegral (b : Fin d → V) (H : Finset (Fin d)) (p : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∫ y in orthant H, polyGauss b p y

/-- The Gaussian weight at the scale of the mesh. -/
def meshWeight (κ x : ℝ) (v : Fin d → ℝ) : ℝ := x ^ d * Real.exp (-(κ * ∑ i, (x * v i) ^ 2))

/-- The weight at the scale of the mesh is nonnegative. -/
theorem meshWeight_nonneg {κ x : ℝ} (hx : 0 ≤ x) (v : Fin d → ℝ) : 0 ≤ meshWeight κ x v := by
  unfold meshWeight
  positivity

/-- The weight is integrable and its integral does not depend on the mesh. -/
theorem integrable_meshWeight {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) :
    Integrable (meshWeight κ x : (Fin d → ℝ) → ℝ) ∧
      ∫ v : Fin d → ℝ, meshWeight κ x v = ∫ y : Fin d → ℝ, Real.exp (-(κ * ∑ i, y i ^ 2)) := by
  have h := integrable_exp_neg_sum_sq (d := d) hκ
  constructor
  · exact ((integrable_comp_smul_iff volume _ hx.ne').mpr h).const_mul (x ^ d)
  · have h1 := Measure.integral_comp_smul (volume : Measure (Fin d → ℝ))
      (fun y => Real.exp (-(κ * ∑ i, y i ^ 2))) x
    rw [Module.finrank_fin_fun, abs_of_pos (by positivity), smul_eq_mul] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    simp only [meshWeight]
    rw [integral_const_mul, h1, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- The summands are dominated by the weight, uniformly in the shift. -/
theorem exists_summand_bound {b : Fin d → V} (hb : LinearIndependent ℝ b) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ p : MvPolynomial (Fin d) ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ v : Fin d → ℝ,
        |x ^ d * polyGauss b p (fun i => x * (⌊v i⌋ + s i))| ≤ C * meshWeight κ x v := by
  obtain ⟨κ, hκ, h⟩ := exists_polyGauss_decay hb
  refine ⟨κ / 2, half_pos hκ, fun p => ?_⟩
  obtain ⟨C, hC, h1⟩ := h p
  refine ⟨C * Real.exp (κ * d), by positivity, fun x hx s hs v => ?_⟩
  have hx0 : 0 < x := hx.1
  rw [abs_mul, abs_of_pos (pow_pos hx0 d), meshWeight]
  have h2 : κ / 2 * ∑ i, (x * v i) ^ 2 ≤
      κ * ∑ i, (x * (⌊v i⌋ + s i)) ^ 2 + κ * d := by
    have h3 : ∑ i, (x * v i) ^ 2 ≤ ∑ i, (2 * (x * (⌊v i⌋ + s i)) ^ 2 + 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h4 := Int.floor_le (v i)
      have h5 := Int.lt_floor_add_one (v i)
      have h6 : 0 ≤ s i := hs.1 i
      have h7 : s i ≤ 1 := hs.2 i
      have h8 : |v i - (⌊v i⌋ + s i)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h9 : (x * (v i - (⌊v i⌋ + s i))) ^ 2 ≤ 1 := by
        rw [← sq_abs, abs_mul, abs_of_pos hx0]
        exact pow_le_one₀ (by positivity) (mul_le_one₀ hx.2 (abs_nonneg _) h8)
      nlinarith [sq_nonneg (x * (⌊v i⌋ + s i) - x * (v i - (⌊v i⌋ + s i)))]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    nlinarith
  calc x ^ d * |polyGauss b p fun i => x * (⌊v i⌋ + s i)| ≤
        x ^ d * (C * Real.exp (-(κ * ∑ i, (x * (⌊v i⌋ + s i)) ^ 2))) :=
        mul_le_mul_of_nonneg_left (h1 _) (by positivity)
    _ ≤ x ^ d * (C * (Real.exp (κ * d) * Real.exp (-(κ / 2 * ∑ i, (x * v i) ^ 2)))) := by
        rw [← Real.exp_add]
        gcongr
        linarith
    _ = _ := by ring

/-- The summands are jointly measurable in all parameters. -/
theorem measurable_summand (b : Fin d → V) (p : MvPolynomial (Fin d) ℝ) (x : ℝ) {α : Type*}
    [MeasurableSpace α] {v s : α → Fin d → ℝ} (hv : Measurable v) (hs : Measurable s) :
    Measurable fun w => x ^ d * polyGauss b p fun i => x * (⌊v w i⌋ + s w i) := by
  refine ((continuous_polyGauss b p).measurable.comp (measurable_pi_lambda _ fun i => ?_)).const_mul _
  refine Measurable.const_mul (Measurable.add ?_ ((measurable_pi_apply i).comp hs)) x
  exact (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp
    (Int.measurable_floor.comp ((measurable_pi_apply i).comp hv))

/-- Lattice sums are measurable in the shift. -/
theorem measurable_latticeSum (b : Fin d → V) (H : Finset (Fin d)) (x : ℝ)
    (p : MvPolynomial (Fin d) ℝ) : Measurable fun s => latticeSum b H x s p := by
  have h : StronglyMeasurable (Function.uncurry fun (s v : Fin d → ℝ) =>
      x ^ d * polyGauss b p fun i => x * (⌊v i⌋ + s i)) :=
    (measurable_summand b p x measurable_snd measurable_fst).stronglyMeasurable
  exact (h.integral_prod_right (ν := volume.restrict (orthant H))).measurable

/-- Lattice sums are bounded uniformly in the mesh and the shift. -/
theorem exists_latticeSum_le {b : Fin d → V} (hb : LinearIndependent ℝ b) (H : Finset (Fin d))
    (p : MvPolynomial (Fin d) ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      ∀ s ∈ Set.Icc (0 : Fin d → ℝ) 1, |latticeSum b H x s p| ≤ C := by
  obtain ⟨κ, hκ, h⟩ := exists_summand_bound hb
  obtain ⟨C, hC, h1⟩ := h p
  refine ⟨C * ∫ y : Fin d → ℝ, Real.exp (-(κ * ∑ i, y i ^ 2)),
    mul_nonneg hC (integral_nonneg fun _ => (Real.exp_pos _).le), fun x hx s hs => ?_⟩
  obtain ⟨h2, h3⟩ := integrable_meshWeight (d := d) hκ hx.1
  rw [← h3, ← integral_const_mul, latticeSum]
  calc |∫ v in orthant H, x ^ d * polyGauss b p fun i => x * (⌊v i⌋ + s i)| ≤ ∫ v in orthant H, C * meshWeight κ x v :=
        (Real.norm_eq_abs _).symm.le.trans (norm_integral_le_of_norm_le
          (h2.const_mul C).integrableOn (Eventually.of_forall fun v => h1 x hx s hs v))
    _ ≤ _ := setIntegral_le_integral (h2.const_mul C)
        (Eventually.of_forall fun v => mul_nonneg hC (meshWeight_nonneg hx.1.le v))

/-- The integral is the average of the lattice sums over all shifts. -/
theorem integral_latticeSum {b : Fin d → V} (hb : LinearIndependent ℝ b) (H : Finset (Fin d))
    (p : MvPolynomial (Fin d) ℝ) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ θ in unitCube d, latticeSum b H x θ p = coneIntegral b H p := by
  obtain ⟨κ, hκ, h⟩ := exists_summand_bound hb
  obtain ⟨C, hC, h1⟩ := h p
  obtain ⟨h2, -⟩ := integrable_meshWeight (d := d) hκ hx.1
  have hx0 : 0 < x := hx.1
  let f : (Fin d → ℝ) → ℝ := (orthant H).indicator (polyGauss b p)
  have hf : Measurable f :=
    (continuous_polyGauss b p).measurable.indicator (measurableSet_orthant H)
  have hscale : coneIntegral b H p = ∫ v, x ^ d * f (x • v) := by
    rw [integral_const_mul, Measure.integral_comp_smul, Module.finrank_fin_fun,
      abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity),
      one_mul, coneIntegral, integral_indicator (measurableSet_orthant H)]
  have hcube : ∀ θ ∈ unitCube d, θ ∈ Set.Icc (0 : Fin d → ℝ) 1 := fun θ hθ =>
    ⟨fun i => (hθ i trivial).1, fun i => (hθ i trivial).2.le⟩
  have hfm : AEStronglyMeasurable (fun v => x ^ d * f (x • v))
      ((volume.prod (volume.restrict (unitCube d))).map
        fun w : (Fin d → ℝ) × (Fin d → ℝ) => fun i => (⌊w.1 i⌋ : ℝ) + w.2 i) :=
    ((hf.comp (measurable_const_smul x)).const_mul _).aestronglyMeasurable
  have h3 := integral_map measurePreserving_floor_add.measurable.aemeasurable hfm
  rw [measurePreserving_floor_add.map_eq] at h3
  have hint : Integrable (Function.uncurry fun v θ : Fin d → ℝ =>
      x ^ d * polyGauss b p fun i => x * (⌊v i⌋ + θ i))
      ((volume.restrict (orthant H)).prod (volume.restrict (unitCube d))) := by
    refine Integrable.mono' ((h2.integrableOn.const_mul C).comp_fst _)
      (measurable_summand b p x measurable_fst measurable_snd).aestronglyMeasurable ?_
    have h4 : ∀ᵐ w ∂((volume.restrict (orthant H)).prod (volume.restrict (unitCube d))),
        w.2 ∈ unitCube d :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_unitCube)
    exact h4.mono fun w hw => h1 x hx _ (hcube _ hw) _
  have h5 : ∀ᵐ w ∂((volume : Measure (Fin d → ℝ)).prod (volume.restrict (unitCube d))),
      x ^ d * f (x • fun i => (⌊w.1 i⌋ : ℝ) + w.2 i) = (orthant H ×ˢ Set.univ).indicator
        (Function.uncurry fun v θ : Fin d → ℝ =>
          x ^ d * polyGauss b p fun i => x * (⌊v i⌋ + θ i)) w := by
    have h4 : ∀ᵐ w ∂((volume : Measure (Fin d → ℝ)).prod (volume.restrict (unitCube d))),
        w.2 ∈ unitCube d :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_unitCube)
    refine h4.mono fun w hw => ?_
    have h6 : (x • fun i => (⌊w.1 i⌋ : ℝ) + w.2 i) ∈ orthant H ↔ w.1 ∈ orthant H := by
      refine forall₂_congr fun i _ => ?_
      have h7 := hw i trivial
      rw [Pi.smul_apply, smul_eq_mul, mul_nonneg_iff_of_pos_left hx0]
      constructor
      · intro h8
        have h9 : (-1 : ℝ) < ⌊w.1 i⌋ := by linarith [h7.2]
        have h10 : (0 : ℤ) ≤ ⌊w.1 i⌋ := by
          have : (-1 : ℤ) < ⌊w.1 i⌋ := by exact_mod_cast h9
          omega
        exact Int.floor_nonneg.mp h10
      · intro h8
        have : (0 : ℝ) ≤ ⌊w.1 i⌋ := by exact_mod_cast Int.floor_nonneg.mpr h8
        linarith [h7.1]
    by_cases h8 : w.1 ∈ orthant H
    · rw [Set.indicator_of_mem (Set.mk_mem_prod h8 (Set.mem_univ _))]
      simp only [f]
      rw [Set.indicator_of_mem (h6.mpr h8)]
      rfl
    · rw [Set.indicator_of_notMem fun h => h8 h.1]
      simp only [f]
      rw [Set.indicator_of_notMem fun h => h8 (h6.mp h), mul_zero]
  rw [hscale, h3, integral_congr_ae h5,
    integral_indicator ((measurableSet_orthant H).prod MeasurableSet.univ),
    ← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hint]
  rfl

end HearingTetrahedra.BridgeGerm
