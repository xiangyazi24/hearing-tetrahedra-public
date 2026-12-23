import HearingTetrahedra.Wave.FirstArrival.FiniteExpansion
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # The analytic even angular sum and its half-integer Gamma normalization -/

noncomputable section

open Filter Complex MeasureTheory
open scoped Topology BigOperators
open HearingTetrahedra.ActiveRow

namespace HearingTetrahedra.Wave.WedgeAngular

/-- A complex extension of arctangent on a neighborhood of the real line. -/
def arctanC (z : ℂ) : ℂ :=
  (Complex.log (1 + I*z) - Complex.log (1 - I*z)) / (2*I)

private theorem norm_one_add_I_real (x : ℝ) :
    ‖(1 : ℂ) + I*(x : ℂ)‖ = Real.sqrt (1 + x^2) := by
  rw [Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]

private theorem log_one_add_I_real (x : ℝ) :
    Complex.log ((1 : ℂ) + I*(x : ℂ)) =
      (Real.log (Real.sqrt (1+x^2)) : ℂ) + (Real.arctan x : ℂ)*I := by
  have hre : ((1 : ℂ) + I*(x : ℂ)).re = 1 := by simp [Complex.mul_re]
  have him : ((1 : ℂ) + I*(x : ℂ)).im = x := by simp [Complex.mul_im]
  rw [Complex.log, norm_one_add_I_real, Complex.arg_of_re_nonneg (by rw [hre]; positivity)]
  rw [him, norm_one_add_I_real, ← Real.arctan_eq_arcsin]

/-- On the real line the two logs give exactly the real arctangent. -/
theorem arctanC_ofReal (x : ℝ) : arctanC (x : ℂ) = (Real.arctan x : ℂ) := by
  have hn : (1 : ℂ) - I*(x : ℂ) = 1 + I*((-x : ℝ) : ℂ) := by push_cast; ring
  rw [arctanC, hn, log_one_add_I_real, log_one_add_I_real, Real.arctan_neg, neg_sq]
  push_cast
  field_simp [Complex.I_ne_zero]
  ring

/-- The two logarithms are evaluated in the positive-real-part domain at the center. -/
theorem arctanC_analyticAt_real (x : ℝ) : AnalyticAt ℂ arctanC (x : ℂ) := by
  have ha : AnalyticAt ℂ (fun z : ℂ => 1 + I*z) (x : ℂ) := by fun_prop
  have hb : AnalyticAt ℂ (fun z : ℂ => 1 - I*z) (x : ℂ) := by fun_prop
  have h₁ : (1 + I*(x : ℂ)) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact Or.inl (by simp [Complex.mul_re])
  have h₂ : (1 - I*(x : ℂ)) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact Or.inl (by simp [Complex.mul_re])
  exact ((ha.clog h₁).sub (hb.clog h₂)).div
    analyticAt_const (by simp [Complex.I_ne_zero])

/-- The holomorphic extension of the nonoptical angular denominator. -/
def denC (K : Key) (z : ℂ) : ℂ :=
  Complex.cos (2 * (K.nu : ℂ) * arctanC z) - (Real.cos (Real.pi * K.nu) : ℂ)

/-- The complex and real denominators agree on the real axis. -/
theorem denC_ofReal (K : Key) (t : ℝ) : denC K (t : ℂ) = (K.den t : ℂ) := by
  simp only [denC, arctanC_ofReal, Key.den, Complex.ofReal_sub, Complex.ofReal_cos,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- The principal square root is used only under a sign-symmetric sum. -/
def root (z : ℂ) : ℂ := z ^ (1/2 : ℂ)

private theorem root_sq (z : ℂ) : root z ^ 2 = z := by
  unfold root
  rw [← Complex.cpow_nat_mul]
  norm_num

/-- Descend the sign-symmetric two-term average through squaring. -/
def evenDescend (F : ℂ → ℂ) (z : ℂ) : ℂ := (F (root z) + F (-root z)) / 2

/-- Either choice of square root of the argument gives the same even value. -/
theorem evenDescend_of_sq (F : ℂ → ℂ) {z w : ℂ} (hw : w^2 = z) :
    evenDescend F z = (F w + F (-w))/2 := by
  have hs : (root z - w) * (root z + w) = 0 := by
    calc
      _ = root z ^ 2 - w^2 := by ring
      _ = 0 := by rw [root_sq, hw, sub_self]
  rcases mul_eq_zero.mp hs with h | h
  · rw [evenDescend, sub_eq_zero.mp h]
  · have he : root z = -w := eq_neg_of_add_eq_zero_left h
    rw [evenDescend, he, neg_neg, add_comm]

/-- A holomorphic input gives a holomorphic even germ, including at the branch point.
The proof uses a local root at each nonzero argument and removable singularity at zero. -/
theorem evenDescend_analyticAt {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    AnalyticAt ℂ (evenDescend F) 0 := by
  have hroot : ContinuousAt root 0 := by
    have h := (Complex.continuousAt_cpow_zero_of_re_pos (z := (1/2 : ℂ)) (by norm_num)).comp
      (x := (0 : ℂ)) (f := fun z : ℂ => (z, (1/2 : ℂ)))
      (continuousAt_id.prodMk continuousAt_const)
    exact h
  have hroot0 : root 0 = 0 := by simp [root]
  have hf : ∀ᶠ w : ℂ in 𝓝 0, AnalyticAt ℂ F w := hF.eventually_analyticAt
  have hp : ∀ᶠ z : ℂ in 𝓝 0, AnalyticAt ℂ F (root z) := by
    exact (show Tendsto root (𝓝 0) (𝓝 0) by simpa [hroot0] using hroot.tendsto).eventually hf
  have hn : ∀ᶠ z : ℂ in 𝓝 0, AnalyticAt ℂ F (-root z) := by
    have h : Tendsto (fun z => -root z) (𝓝 0) (𝓝 0) := by
      have h := hroot.tendsto.neg
      rw [hroot0, neg_zero] at h
      exact h
    exact h.eventually hf
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [hp.filter_mono nhdsWithin_le_nhds, hn.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz₁ hz₂ hz
    have hz0 : z ≠ 0 := hz
    let w (u : ℂ) : ℂ := root z * root (u/z)
    have hw : w z = root z := by simp [w, root, hz0]
    have ha : AnalyticAt ℂ w z := by
      have ha₀ : AnalyticAt ℂ (fun u : ℂ => u/z) z := by fun_prop
      have hs : z / z ∈ Complex.slitPlane := by simp [hz0]
      exact analyticAt_const.mul (ha₀.cpow analyticAt_const hs)
    have hW (u : ℂ) : w u ^ 2 = u := by
      simp only [w, mul_pow, root_sq]
      field_simp [hz0]
    have hfa : AnalyticAt ℂ (fun u => (F (w u) + F (-w u))/2) z := by
      have hpos : AnalyticAt ℂ F (w z) := by rw [hw]; exact hz₁
      have hneg : AnalyticAt ℂ F (-w z) := by rw [hw]; exact hz₂
      exact ((hpos.comp ha).add (AnalyticAt.comp (g := F) (f := fun u => -w u) (x := z) hneg ha.neg)).div analyticAt_const (by norm_num)
    exact (hfa.congr (Eventually.of_forall (fun u => (evenDescend_of_sq F (hW u)).symm))).differentiableAt
  · have ha : ContinuousAt (F ∘ root) 0 := hF.continuousAt.comp_of_eq hroot hroot0
    have hb : ContinuousAt (fun z => F (-root z)) 0 :=
      hF.continuousAt.comp_of_eq hroot.neg (by simp [hroot0])
    exact (ha.add hb).div_const _

end HearingTetrahedra.Wave.WedgeAngular
