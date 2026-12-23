import HearingTetrahedra.GermFormula.BlockMirrorLimit
import HearingTetrahedra.GermFormula.BlockSingletonLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import HearingTetrahedra.GermFormula.BlockFiniteBarrier

/-!
# The free-endpoint limit in physical units

The finite Gaussian grid uses time step `t/n`. This version keeps
that time step, with no Brownian scaling assumption.
-/

noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real Filter Set MeasureTheory ProbabilityTheory BridgeLaw
open scoped ENNReal Topology

/-- Scalar generator-Delta kernel in the Gaussian PDF normalization. -/
theorem physical_free {t : ℝ} (ht : 0 < t) (x : ℝ) :
    gaussKernel t x = gaussianPDFReal 0 (endVar t) x := by
  unfold gaussKernel
  simp only [gaussianPDFReal_def,endVar,Real.coe_toNNReal _ (by positivity : 0 ≤ 2*t),
    Module.finrank_self,Nat.cast_one,Real.norm_eq_abs,sq_abs,sub_zero]
  rw [neg_div,Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow]
  congr 2 <;> ring_nf

/-- Exact increase of the peak density when refining one spatial dimension. -/
theorem physical_peak {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : n ≠ 0) :
    gaussKernel (t/n) (0:ℝ) = sqrt n * gaussKernel t (0:ℝ) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [physical_free (div_pos ht hp),physical_free ht]
  simp only [gaussianPDFReal_def,endVar,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 2*(t/n)),Real.coe_toNNReal _ (by positivity : 0 ≤ 2*t),
    sub_zero]
  rw [show 2*π*(2*(t/n)) = (2*π*(2*t))/n by ring, sqrt_div (by positivity)]
  field_simp
  simp

/-- Unnormalized endpoint PDF in the unpinned grid. -/
def physicalK (t b x : ℝ) (n : ℕ) : ℝ :=
  (halfLine b (t/n) (n-1) x).toReal

private theorem gauss_toReal {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (gaussDensity t x).toReal = gaussKernel t x :=
  ENNReal.toReal_ofReal (gaussKernel_nonneg ht x)

private theorem mesh_lower {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    gaussKernel t x ≤ physicalK t b x n + gaussKernel t (2*b-x) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hh : 0 < t/((m+1:ℕ):ℝ) := by positivity
  have hd : ((m+1:ℕ):ℝ)*(t/((m+1:ℕ):ℝ)) = t := by field_simp
  have h := density_le_halfLine_add hb hh m x
  rw [hd] at h
  have hf : halfLine b (t/(m+1:ℕ)) m x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (halfLine_le_free b hh m x)
  have hc := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add hf ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (gaussKernel_nonneg ht _), gauss_toReal ht] at hc
  exact hc

private theorem mesh_upper {t b e x : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hx : x ≤ b) {n : ℕ} (hn : n ≠ 0) :
    physicalK t b x n+gaussKernel t (2*(b+e)-x) ≤ gaussKernel t x +
      gaussKernel t (0:ℝ)*(n*(sqrt n*exp (-(e^2/(4*t)*(n:ℝ))))) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hh : 0 < t/((m+1:ℕ):ℝ) := by positivity
  have hd : ((m+1:ℕ):ℝ)*(t/((m+1:ℕ):ℝ)) = t := by field_simp
  have h := halfLine_add_le hb hh he m x hx
  rw [hd] at h
  have hf : halfLine b (t/(m+1:ℕ)) m x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (halfLine_le_free b hh m x)
  have hr : gaussDensity t x + (m+1:ℕ) *
      (gaussDensity (t/(m+1:ℕ)) (0:ℝ)*ENNReal.ofReal (exp (-(e^2/(4*(t/(m+1:ℕ))))))) ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)⟩
  have hc := ENNReal.toReal_mono hr h
  have heq : e^2/(4*(t/(m+1:ℕ))) = e^2/(4*t)*((m+1:ℕ):ℝ) := by field_simp
  rw [ENNReal.toReal_add hf
        (show gaussDensity t (2*(b+e)-x) ≠ ⊤ from ENNReal.ofReal_ne_top),
      ENNReal.toReal_add (show gaussDensity t x ≠ ⊤ from ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          (ENNReal.mul_ne_top (show gaussDensity (t/(m+1:ℕ)) (0:ℝ) ≠ ⊤ from ENNReal.ofReal_ne_top)
            ENNReal.ofReal_ne_top)),
      gauss_toReal ht,gauss_toReal ht,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_natCast,gauss_toReal hh,
      ENNReal.toReal_ofReal (exp_nonneg _),physical_peak ht (n := m+1) (by omega),heq] at hc
  simpa [physicalK,mul_assoc,mul_comm,mul_left_comm] using hc

/-- Pointwise mirror law at the true physical endpoint and time. -/
theorem physicalK_limit {t b x : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (hx : x ≤ b) :
    Tendsto (fun k : ℕ => physicalK t b x (2^k)) atTop
      (𝓝 (gaussKernel t x-gaussKernel t (2*b-x))) := by
  refine tendsto_order.mpr ⟨fun r hr => ?_,fun r hr => ?_⟩
  · exact Eventually.of_forall fun k => by
      linarith [mesh_lower ht hb x (pow_ne_zero k two_ne_zero)]
  · have hcont : Continuous fun e : ℝ => gaussKernel t x-gaussKernel t (2*(b+e)-x) :=
      continuous_const.sub ((continuous_gaussKernel t).comp (by fun_prop))
    have hlim : Tendsto (fun e : ℝ => gaussKernel t x-gaussKernel t (2*(b+e)-x))
          (𝓝[>] 0) (𝓝 (gaussKernel t x-gaussKernel t (2*b-x))) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨e,he,hpos⟩ := ((hlim.eventually (gt_mem_nhds hr)).and self_mem_nhdsWithin).exists
    have hep : 0 < e := hpos
    have hq := (tendsto_grid_error (c := e^2/(4*t)) (by positivity)).const_mul (gaussKernel t (0:ℝ))
    rw [mul_zero] at hq
    filter_upwards [hq.eventually (gt_mem_nhds (sub_pos.mpr he))] with k hk
    linarith [mesh_upper ht hb hep.le hx (pow_ne_zero k two_ne_zero)]

/-- Integrating the finite tilted paths against their terminal likelihood
converges to the difference of the two explicit drifted densities. -/
theorem physical_grid_integral {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) :
    Tendsto (fun k : ℕ => ∫ x in Iic b,
      physicalK t b x (2^k)*exp (-x/2-t/4)) atTop
      (𝓝 (∫ x in Iic b, minusPdf t x-exp (-b)*plusPdf t (2*b-x))) := by
  apply tendsto_integral_of_dominated_convergence (minusPdf t)
  · intro k
    exact ((measurable_halfLine _ _ _).ennreal_toReal.mul (by fun_prop)).aestronglyMeasurable
  · exact (integrable_gaussianPDFReal (-t) (endVar t)).integrableOn
  · intro k
    refine ae_of_all _ fun x => ?_
    let n := 2^k
    have hn : n ≠ 0 := pow_ne_zero k two_ne_zero
    have hpos : 0 < t/(n:ℝ) := div_pos ht (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    have hle := halfLine_le_free b hpos (n-1) x
    have hd : ((((n-1)+1:ℕ):ℝ)*(t/(n:ℝ))) = t := by rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]; field_simp
    rw [hd] at hle
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (gaussKernel_nonneg ht x),physical_free ht x] at hl
    change ‖(halfLine b (t/(n:ℝ)) (n-1) x).toReal * exp (-x/2-t/4)‖ ≤ minusPdf t x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (exp_nonneg _)),
      ← drifted_direct ht x,mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_right hl (exp_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have h := (physicalK_limit ht hb hx).mul_const (exp (-x/2-t/4))
    rw [sub_mul,physical_free ht x,physical_free ht (2*b-x),
      mul_comm _ (exp _), drifted_direct ht x, mul_comm _ (exp _),drifted_image ht b x] at h
    exact h

end HearingTetrahedra.GermFormula.BlockAmplitude

