import HearingTetrahedra.BridgeGerm.ConfigExpansion

/-!
# The closed form of one configuration

The density of a short path inside the bridge and the Gaussian of the
displacement combine to one Gaussian, centered at half of the total increment
of the short path in units of the mesh.
-/

noncomputable section

open MeasureTheory Module
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- Half of the total increment of the short path. -/
def halfTotal (P : ℕ) (ω : BridgeSpace V) : V :=
  ∑ c, (√(P / 2 : ℝ) * total P ω c) • stdOrthonormalBasis ℝ V c

theorem inner_halfTotal (P : ℕ) (ω : BridgeSpace V) (c : Fin (finrank ℝ V)) :
    ⟪stdOrthonormalBasis ℝ V c, halfTotal P ω⟫ = √(P / 2 : ℝ) * total P ω c := by
  rw [halfTotal, inner_sum]
  simp only [real_inner_smul_right]
  rw [Finset.sum_eq_single c]
  · rw [real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ V).orthonormal.1 c]
    ring
  · intro c' _ h
    rw [(stdOrthonormalBasis ℝ V).orthonormal.2 h.symm, mul_zero]
  · exact fun h => absurd (Finset.mem_univ c) h

/-- The norm of half of the total increment. -/
theorem norm_sq_halfTotal (P : ℕ) (ω : BridgeSpace V) :
    ‖halfTotal P ω‖ ^ 2 = P / 2 * ∑ c, total P ω c ^ 2 := by
  rw [← sum_sq_coords, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coords, inner_halfTotal, mul_pow, Real.sq_sqrt (by positivity)]

theorem measurable_halfTotal [MeasurableSpace V] [BorelSpace V] (P : ℕ) :
    Measurable (halfTotal (V := V) P) :=
  Finset.measurable_fun_sum _ fun c _ => ((measurable_total P c).const_mul _).smul_const _

/-- **The closed form of one configuration.** -/
theorem configValue_gaussian {K P N : ℕ} (a : I → V) (S : I → ℕ) (θ : V)
    (hPN : P * mesh N ^ 2 ≤ 1 / 2) (hfin : ∀ᵐ ω ∂bridgeProb V, shortRecord K a S θ ω < ⊤) (z : V) :
    configValue K a S θ P N z = normFactor P N ^ finrank ℝ V *
      ∫ ω, Real.exp (-(normFactor P N ^ 2 * ‖z - mesh N • halfTotal P ω‖ ^ 2)) *
        (shortRecord K a S θ ω).toReal ∂bridgeProb V := by
  set x := mesh N with hx
  set s := normFactor P N ^ 2 with hsdef
  have hm := measurable_shortRecord K a S θ
  have hd : Measurable (pathDensity (V := V) P N (x • z)) := by
    unfold pathDensity
    exact Finset.measurable_fun_prod _ fun c _ =>
      (measurable_tiltDensity _ _).comp (measurable_noise _ _)
  have hd0 (ω) : 0 ≤ pathDensity (V := V) P N (x • z) ω :=
    Finset.prod_nonneg fun c _ => tiltDensity_nonneg _ _ _
  have h1 : (shortAmplitude K a S θ P N (x • z)).toReal = ∫ ω, pathDensity P N (x • z) ω *
      (shortRecord K a S θ ω).toReal ∂bridgeProb V := by
    have hp : Measurable fun ω => ENNReal.ofReal (pathDensity P N (x • z) ω) *
        shortRecord K a S θ ω := hd.ennreal_ofReal.mul hm
    rw [shortAmplitude, ← integral_toReal hp.aemeasurable]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      beta_reduce
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hd0 ω)]
    · filter_upwards [hfin] with ω hω
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω
  have hl : (P / N : ℝ) = P * x ^ 2 := by rw [mesh_sq, div_eq_mul_inv]
  have hs : s * (1 - P * x ^ 2) = 1 := normFactor_sq hPN
  have hne : 1 - P * x ^ 2 ≠ 0 := right_ne_zero_of_mul (hs.symm ▸ one_ne_zero)
  have hr : √(2 * P : ℝ) ^ 2 = 2 * P := Real.sq_sqrt (by positivity)
  have hr' : √(P / 2 : ℝ) = √(2 * P : ℝ) / 2 := by
    rw [show (P / 2 : ℝ) = 2 * P / 2 ^ 2 by ring, Real.sqrt_div (by positivity),
      Real.sqrt_sq zero_le_two]
  have hpoint (ω : BridgeSpace V) : Real.exp (-‖z‖ ^ 2) * pathDensity P N (x • z) ω =
      normFactor P N ^ finrank ℝ V *
        Real.exp (-(s * ‖z - x • halfTotal P ω‖ ^ 2)) := by
    rw [pathDensity]
    simp only [tiltDensity, hl]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, mul_left_comm, ← Real.exp_add, ← sum_sq_coords z,
      ← sum_sq_coords (z - x • halfTotal P ω)]
    change normFactor P N ^ finrank ℝ V * _ = _
    congr 2
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [coords, inner_sub_right, real_inner_smul_right, inner_halfTotal, hr']
    change -⟪stdOrthonormalBasis ℝ V c, z⟫ ^ 2 + (total P ω c ^ 2 / 2 -
      (total P ω c - √(2 * P) * (x * ⟪stdOrthonormalBasis ℝ V c, z⟫)) ^ 2 /
        (2 * (1 - P * x ^ 2))) = _
    generalize ⟪stdOrthonormalBasis ℝ V c, z⟫ = y
    generalize total P ω c = t
    generalize √(2 * P : ℝ) = r at hr
    have hs' (A : ℝ) : A / (2 * (1 - P * x ^ 2)) = A * s / 2 := by
      rw [div_eq_div_iff (mul_ne_zero two_ne_zero hne) two_ne_zero]
      linear_combination (-(2 * A)) * hs
    rw [hs']
    linear_combination (-(t ^ 2 / 2) + y ^ 2) * hs - (s * x ^ 2 / 2 * (y ^ 2 - t ^ 2 / 2)) * hr
  rw [configValue, h1, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  beta_reduce
  rw [← mul_assoc, hpoint]
  ring

end HearingTetrahedra.LowContactFormula
