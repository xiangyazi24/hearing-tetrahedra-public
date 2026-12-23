import HearingTetrahedra.Wave.KeySeparationAsymptotics
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The complex wedge kernel on a horizontal strip

The complex arctangent is analytic away from the two vertical cuts `{i y : 1 ≤ |y|}`. Hence the
reciprocal wedge denominator is meromorphic there. A meromorphic function on a strip that
vanishes at small positive real numbers vanishes near every point of the strip, apart possibly
from the point itself.
-/

noncomputable section

open Filter Topology

namespace HearingTetrahedra.Wave.KeySeparation

/-- The complex arctangent is analytic off its two vertical cuts. -/
theorem analyticAt_arctan {z : ℂ} (h : z.re ≠ 0 ∨ |z.im| < 1) :
    AnalyticAt ℂ Complex.arctan z := by
  have hne : 1 - z * Complex.I ≠ 0 := by
    intro h0
    have hr := congrArg Complex.re h0
    have hi := congrArg Complex.im h0
    simp at hr hi
    rcases h with h | h
    · exact h hi
    · have := (abs_lt.mp h).1
      linarith
  have hN : 0 < Complex.normSq (1 - z * Complex.I) := Complex.normSq_pos.mpr hne
  have hslit : (1 + z * Complex.I) / (1 - z * Complex.I) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases hz : z.re = 0
    · left
      have him := abs_lt.mp (h.resolve_left (not_not.mpr hz))
      rw [Complex.div_re, ← add_div]
      apply div_pos _ hN
      simp [hz]
      exact mul_pos (by linarith) (by linarith)
    · right
      rw [Complex.div_im, ← sub_div]
      apply div_ne_zero _ hN.ne'
      have : (1 + z * Complex.I).im * (1 - z * Complex.I).re -
          (1 + z * Complex.I).re * (1 - z * Complex.I).im = 2 * z.re := by
        simp
        ring
      rw [this]
      exact mul_ne_zero two_ne_zero hz
  have hd : AnalyticAt ℂ (fun w : ℂ => (1 + w * Complex.I) / (1 - w * Complex.I)) z :=
    (by fun_prop : AnalyticAt ℂ (fun w : ℂ => 1 + w * Complex.I) z).div (by fun_prop) hne
  exact analyticAt_const.mul (hd.clog hslit)

/-- The reciprocal wedge denominator at a real argument. -/
def reciprocalDen (ν t : ℝ) : ℝ :=
  (Real.cos (2 * ν * Real.arctan t) - Real.cos (Real.pi * ν))⁻¹

/-- The reciprocal wedge denominator at a complex argument. -/
def reciprocalDenC (ν : ℝ) (z : ℂ) : ℂ :=
  (Complex.cos (2 * ν * Complex.arctan z) - (Real.cos (Real.pi * ν) : ℝ))⁻¹

/-- The complex kernel extends the real one. -/
theorem reciprocalDenC_ofReal (ν t : ℝ) :
    reciprocalDenC ν (t : ℂ) = (reciprocalDen ν t : ℝ) := by
  simp [reciprocalDenC, reciprocalDen, Complex.ofReal_arctan]

/-- The real kernel is even. -/
theorem reciprocalDen_neg (ν t : ℝ) : reciprocalDen ν (-t) = reciprocalDen ν t := by
  simp [reciprocalDen, Real.arctan_neg]

/-- The kernel along an affine map is meromorphic wherever the argument avoids the cuts. -/
theorem meromorphicAt_reciprocalDenC (ν a m : ℝ) {s : ℂ}
    (h : a + m * s.re ≠ 0 ∨ |m * s.im| < 1) :
    MeromorphicAt (fun w : ℂ => reciprocalDenC ν (a + m * w)) s := by
  have ha : AnalyticAt ℂ (fun w : ℂ => Complex.arctan (a + m * w)) s := by
    apply AnalyticAt.fun_comp (g := Complex.arctan) _ (by fun_prop)
    apply analyticAt_arctan
    simpa using h
  have hc : AnalyticAt ℂ (fun w : ℂ => Complex.cos (2 * ν * Complex.arctan (a + m * w)) -
      (Real.cos (Real.pi * ν) : ℝ)) s :=
    by
    refine AnalyticAt.fun_sub ?_ analyticAt_const
    exact Complex.analyticAt_cos.fun_comp (analyticAt_const.fun_mul ha)
  exact hc.meromorphicAt.inv

/-- The exact kernel value on the segment below the branch point `i`. -/
theorem reciprocalDenC_branch (ν : ℝ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 2) :
    reciprocalDenC ν (Complex.I * (1 - ε)) =
      (branchProfile ν (Real.cos (Real.pi * ν)) ε : ℝ) := by
  have h2 : 0 < 2 - ε := by linarith
  have hq : (1 + Complex.I * (1 - (ε : ℂ)) * Complex.I) /
      (1 - Complex.I * (1 - (ε : ℂ)) * Complex.I) = ((ε / (2 - ε) : ℝ) : ℂ) := by
    push_cast
    congr 1
    · linear_combination (1 - (ε : ℂ)) * Complex.I_mul_I
    · linear_combination -(1 - (ε : ℂ)) * Complex.I_mul_I
  have hat : 2 * (ν : ℂ) * Complex.arctan (Complex.I * (1 - ε)) =
      ((-(ν * Real.log (ε / (2 - ε))) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.arctan, hq, ← Complex.ofReal_log (div_pos h0 h2).le]
    push_cast
    ring
  rw [reciprocalDenC, hat, Complex.cos_mul_I, ← Complex.ofReal_cosh, Real.cosh_neg,
    branchProfile]
  push_cast
  rfl

/-- Vanishing at small positive real numbers propagates through a horizontal strip. -/
theorem eventually_zero_on_strip {F : ℂ → ℂ} {h : ℝ} (hh : 0 < h)
    (hF : ∀ s : ℂ, |s.im| < h → MeromorphicAt F s)
    (h0 : ∀ᶠ s : ℝ in 𝓝[>] 0, F s = 0) {u : ℂ} (hu : |u.im| < h) :
    ∀ᶠ z in 𝓝[≠] u, F z = 0 := by
  have hconv : Convex ℝ {s : ℂ | |s.im| < h} := by
    have : {s : ℂ | |s.im| < h} = {s : ℂ | -h < s.im} ∩ {s : ℂ | s.im < h} := by
      ext s
      change |s.im| < h ↔ -h < s.im ∧ s.im < h
      exact abs_lt
    rw [this]
    exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  have hzero : (0 : ℂ) ∈ {s : ℂ | |s.im| < h} := by simpa using hh
  have hmer : MeromorphicOn F {s : ℂ | |s.im| < h} := fun s hs => hF s hs
  rw [← meromorphicOrderAt_eq_top_iff]
  by_contra hne
  have h1 := hmer.meromorphicOrderAt_ne_top_of_isPreconnected hconv.isPreconnected hu hzero hne
  have h2 := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hF 0 hzero)).mp h1
  have hp : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
    simpa using tendsto_segment 0 one_ne_zero 0 (Set.Ioi 0) (by simp)
  obtain ⟨s, hs, hs'⟩ := (h0.and (hp.eventually h2)).exists
  exact hs' hs

/-- If a function vanishes near every interior point of a segment, apart possibly from the
point itself, then it vanishes at points of the segment arbitrarily near the endpoint. -/
theorem frequently_zero_on_segment {F : ℂ → ℂ} {z₀ c : ℂ} (hc : c ≠ 0)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ z in 𝓝[≠] (z₀ + c * ε), F z = 0) :
    ∃ᶠ ε : ℝ in 𝓝[>] 0, F (z₀ + c * ε) = 0 := by
  intro hn
  obtain ⟨ε, ⟨h1, h2⟩, h3⟩ :=
    ((h.and (eventually_eventually_nhdsWithin.mpr hn)).and self_mem_nhdsWithin).exists
  rw [IsOpen.nhdsWithin_eq isOpen_Ioi h3] at h2
  have h4 := (tendsto_segment z₀ hc ε {ε}ᶜ (by simp)).eventually h1
  obtain ⟨t, ht, ht'⟩ := (h4.and (h2.filter_mono nhdsWithin_le_nhds)).exists
  exact ht' ht

end HearingTetrahedra.Wave.KeySeparation
