import HearingTetrahedra.BridgeReading.LineLaw

/-! # Off-diagonal reflected density of a single absorbing wall

The time is arbitrary, and the two positive normal distances can differ.
All finite integrals here are on the Gaussian grid. The image
estimate is used before sending the outward buffer to zero. -/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Filter Set MeasureTheory Real Module
open BridgeLaw
open scoped ENNReal Topology

/-- Forgetting all constraints on intermediate positions bounds the killed
walk by the free density at the same endpoint. -/
theorem halfLine_le_free_any (b : ℝ) {h : ℝ} (hh : 0<h) (k : ℕ) (x : ℝ) :
    halfLine b h k x ≤ gaussDensity ((k+1:ℕ)*h) x := by
  induction k generalizing x with
  | zero => simp [halfLine]
  | succ k ih =>
    have hp : 0<((k+1:ℕ):ℝ)*h := by positivity
    have ht : ((k+1+1:ℕ):ℝ)*h=h+((k+1:ℕ):ℝ)*h := by push_cast; ring
    rw [halfLine,ht,← lintegral_density_mul hh hp x]
    exact (setLIntegral_le_lintegral _ _).trans
      (lintegral_mono (fun y => mul_le_mul_right (ih y) _))

/-- Absolute normalization of the one-dimensional free density at zero. -/
theorem kernel_zero_mesh {T m : ℝ} (hT : 0<T) (hm : 0 < m) :
    gaussKernel (T/m) (0:ℝ)=sqrt m * gaussKernel T (0:ℝ) := by
  simp only [gaussKernel,finrank_self,Nat.cast_one,norm_zero,
    zero_pow (by decide : 2≠0),neg_zero,zero_div,exp_zero,mul_one]
  have he : 4*Real.pi*(T/m)=(4*Real.pi*T)*m⁻¹ := by ring
  rw [he,Real.mul_rpow (by positivity) (inv_nonneg.mpr hm.le),
    Real.inv_rpow hm.le,← Real.rpow_neg hm.le,Real.sqrt_eq_rpow]
  norm_num; ring

/-- One grid value at finite positive time, after translating the terminal
point to zero. The input distances are those to the physical wall. -/
def wallGrid (T a b : ℝ) (m : ℕ) :=
  (halfLine b (T/m) (m-1) (b-a)).toReal

/-- The two mesh inequalities, in physical units. The upper error pays for
exactly one Gaussian overshoot on each of the `m` steps. -/
theorem wallGrid_sandwich {T a b e : ℝ} (hT : 0<T) (ha : 0≤a) (hb : 0≤b)
    (he : 0≤e) {m : ℕ} (hm : m≠0) :
    gaussKernel T (b-a) ≤ wallGrid T a b m + gaussKernel T (a+b) ∧
    wallGrid T a b m + gaussKernel T (a+b+2*e) ≤ gaussKernel T (b-a) +
      gaussKernel T (0:ℝ)*((m:ℝ)*(sqrt m*exp (-((e^2/(4*T))*(m:ℝ))))) := by
  have hmp : (0:ℝ)<m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hh := div_pos hT hmp
  have hm1 : m-1+1=m := by omega
  have ht : (m:ℝ)*(T/m)=T := by field_simp
  have h0 := halfLine_le_free_any b hh (m-1) (b-a)
  rw [hm1,ht] at h0
  have hf : halfLine b (T/m) (m-1) (b-a) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0
  have hl := density_le_halfLine_add hb hh (m-1) (b-a)
  have hu := halfLine_add_le hb hh he (m-1) (b-a) (by linarith)
  rw [hm1,ht,show 2*b-(b-a)=a+b by ring] at hl
  rw [hm1,ht,show 2*(b+e)-(b-a)=a+b+2*e by ring] at hu
  have hE : (m:ℝ≥0∞) *
      (gaussDensity (T/m) (0:ℝ)*ENNReal.ofReal (exp (-(e^2/(4*(T/m)))))) ≠ ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,ENNReal.ofReal_ne_top⟩) hl
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hE⟩) hu
  rw [ENNReal.toReal_add hf ENNReal.ofReal_ne_top] at h1
  rw [ENNReal.toReal_add hf
    (show gaussDensity T (a+b+2*e) ≠ ⊤ from ENNReal.ofReal_ne_top)] at h2
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hE] at h2
  have hej : e^2/(4*(T/(m:ℝ)))=(e^2/(4*T))*(m:ℝ) := by field_simp
  simp only [gaussDensity, ENNReal.toReal_mul, ENNReal.toReal_ofReal (gaussKernel_nonneg hT _),
    ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_natCast,hej,kernel_zero_mesh hT hmp] at h1 h2
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (gaussKernel_nonneg hT _))] at h2
  exact ⟨h1, h2.trans_eq (by ring)⟩

/-- Exact off-diagonal wall image, as the limit of the dyadic
Gaussian walk density at a free endpoint. -/
theorem wallGrid_tendsto_reflection {T a b : ℝ} (hT : 0<T) (ha : 0≤a) (hb : 0≤b) :
    Tendsto (fun k:ℕ => wallGrid T a b (2^k)) atTop
      (𝓝 (gaussKernel T (b-a)-gaussKernel T (a+b))) := by
  refine tendsto_order.mpr ⟨fun r hr => ?_, fun r hr => ?_⟩
  · refine Eventually.of_forall (fun k => ?_)
    linarith [(wallGrid_sandwich hT ha hb (e:=0) le_rfl (pow_ne_zero k two_ne_zero)).1]
  · have hc : Continuous (fun e:ℝ => gaussKernel T (b-a)-gaussKernel T (a+b+2*e)) :=
      continuous_const.sub ((continuous_gaussKernel T).comp (by fun_prop))
    have hl : Tendsto (fun e:ℝ => gaussKernel T (b-a)-gaussKernel T (a+b+2*e))
          (𝓝[>] 0) (𝓝 (gaussKernel T (b-a)-gaussKernel T (a+b))) := by
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨e,heq,hep⟩ := ((hl.eventually (gt_mem_nhds hr)).and self_mem_nhdsWithin).exists
    have hep' : 0<e := hep
    have herr := (tendsto_grid_error (c:=e^2/(4*T)) (by positivity)).const_mul
      (gaussKernel T (0:ℝ))
    rw [mul_zero] at herr
    filter_upwards [herr.eventually (gt_mem_nhds (sub_pos.mpr heq))] with k hk
    linarith [(wallGrid_sandwich hT ha hb hep'.le (pow_ne_zero k two_ne_zero)).2]

end HearingTetrahedra.GermFormula.BlockAmplitude
