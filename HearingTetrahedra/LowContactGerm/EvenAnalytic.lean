import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Even and odd parts of an analytic germ

An even analytic germ at the origin is an analytic germ in the square of the
variable. Hence every analytic germ `e` splits as `h (z²) + z k (z²)`.
-/

noncomputable section

namespace HearingTetrahedra.LowContactGerm

open Filter
open scoped Topology

/-- A square root of a complex number, with value zero at zero. -/
private def root (x : ℂ) : ℂ := x ^ ((1 : ℂ) / 2)

private theorem root_sq (x : ℂ) : root x ^ 2 = x := by
  rw [root, ← Complex.cpow_nat_mul]
  norm_num

private theorem root_tendsto : Tendsto root (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt root 0 := by
    unfold root
    exact (Complex.continuousAt_cpow_const_of_re_pos (by simp) (by norm_num))
  simpa [root] using h.tendsto

/-- An even analytic germ is an analytic germ in the square of the variable. -/
theorem exists_square_germ {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), g (-z) = g z) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 = g 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), g z = h (z ^ 2) := by
  have hroots {z w : ℂ} (h : z ^ 2 = w ^ 2) (hw : g (-w) = g w) : g z = g w := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · rw [h]
    · rw [h, hw]
  have hall := hg.eventually_analyticAt.and he
  have h0 : root 0 = 0 := by simp [root]
  refine ⟨fun x => g (root x), ?_, by simp only [h0], ?_⟩
  · apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · have h1 : ∀ᶠ x in 𝓝 (0 : ℂ), AnalyticAt ℂ g (root x) ∧ g (-root x) = g (root x) :=
        root_tendsto.eventually hall
      have hlin : Tendsto (fun x : ℂ => Complex.I * root (-x)) (𝓝 0) (𝓝 0) := by
        have h3 : Tendsto (fun x : ℂ => -x) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_neg (G := ℂ)).tendsto 0
        simpa using (root_tendsto.comp h3).const_mul Complex.I
      have h2 : ∀ᶠ x in 𝓝 (0 : ℂ), AnalyticAt ℂ g (Complex.I * root (-x)) ∧
          g (-(Complex.I * root (-x))) = g (Complex.I * root (-x)) := hlin.eventually hall
      have h2' := h2.eventually_nhds
      rw [eventually_nhdsWithin_iff]
      filter_upwards [h1, h2'] with x hx1 hx2 hx0
      have hx0' : x ≠ 0 := hx0
      by_cases hs : x ∈ Complex.slitPlane
      · have hd : DifferentiableAt ℂ root x :=
          (differentiableAt_id.cpow_const (c := (1 : ℂ) / 2) hs)
        exact hx1.1.differentiableAt.comp x hd
      · have hs' : -x ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff] at hs ⊢
          push Not at hs
          left
          rw [Complex.neg_re, neg_pos]
          refine lt_of_le_of_ne hs.1 fun h => hx0' (Complex.ext h hs.2)
        have hd : DifferentiableAt ℂ (fun x => Complex.I * root (-x)) x :=
          ((differentiableAt_id.neg.cpow_const (c := (1 : ℂ) / 2) hs')).const_mul _
        have hc := hx2.self_of_nhds.1.differentiableAt.comp x hd
        refine hc.congr_of_eventuallyEq ?_
        filter_upwards [hx2] with y hy
        apply hroots _ hy.2
        rw [mul_pow, root_sq, root_sq, Complex.I_sq]
        ring
    · have := hg.continuousAt.tendsto.comp root_tendsto
      rw [ContinuousAt, h0]
      exact this
  · filter_upwards [he] with z hz
    exact (hroots (root_sq (z ^ 2)) hz).symm

/-- Every analytic germ at the origin splits as `h (z²) + z k (z²)`. -/
theorem exists_even_odd {e : ℂ → ℂ} (he : AnalyticAt ℂ e 0) :
    ∃ h k : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ AnalyticAt ℂ k 0 ∧ h 0 = e 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), e z = h (z ^ 2) + z * k (z ^ 2)) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), h (z ^ 2) = (e z + e (-z)) / 2 := by
  have hneg : AnalyticAt ℂ (fun z => e (-z)) 0 := by
    have h1 : AnalyticAt ℂ (fun z : ℂ => -z) 0 := analyticAt_id.neg
    exact AnalyticAt.comp (g := e) (by simpa using he) h1
  have hodd : AnalyticAt ℂ (fun z => (e z - e (-z)) / 2) 0 := by
    exact (he.sub hneg).div_const
  have hsl : AnalyticAt ℂ (dslope (fun z => (e z - e (-z)) / 2) 0) 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [hodd.eventually_analyticAt] with z hz hne
      exact (differentiableAt_dslope_of_ne hne).mpr hz.differentiableAt
    · exact continuousAt_dslope_same.mpr hodd.differentiableAt
  obtain ⟨h, hh, h0, eh⟩ := exists_square_germ (g := fun z => (e z + e (-z)) / 2)
    ((he.add hneg).div_const) (Eventually.of_forall fun z => by rw [neg_neg, add_comm])
  obtain ⟨k, hk, -, ek⟩ := exists_square_germ hsl (Eventually.of_forall fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [neg_zero]
    · rw [dslope_of_ne _ (neg_ne_zero.mpr hz), dslope_of_ne _ hz, slope_def_field, slope_def_field]
      simp only [neg_neg, neg_zero, sub_self, zero_div, sub_zero]
      field_simp
      ring)
  refine ⟨h, k, hh, hk, by rw [h0]; simp, ?_, ?_⟩
  · filter_upwards [eh, ek] with z h1 h2
    rw [← h1, ← h2]
    have h3 := sub_smul_dslope (fun z => (e z - e (-z)) / 2) 0 z
    simp only [sub_zero, smul_eq_mul, neg_zero, sub_self, zero_div] at h3
    rw [h3]
    ring
  · filter_upwards [eh] with z h1 using h1.symm

end HearingTetrahedra.LowContactGerm
