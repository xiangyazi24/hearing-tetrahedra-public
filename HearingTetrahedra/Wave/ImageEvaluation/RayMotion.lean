import HearingTetrahedra.Wave.PeriodicTrace.Carriers
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Topology.DiscreteSubset

/-!
# The motion of periodic rays

Except at countably many times a normalized compressed ray has one characteristic lift, and
invariant tests are differentiable along it. A closed ray meets every face: if it missed the face
opposite to a vertex, the radial momentum about this vertex would be an invariant function that
grows with unit rate along a closed ray.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {Γ : ℝ → Phase v}

private theorem punctured_lift (z : Shell v) : punctured z.val := fun h =>
  z.property.2.1 (congrArg Prod.snd h)

private theorem exists_lift (p : Phase v) : ∃ z : Shell v, z ∈ fiber p := by
  induction p using Quotient.inductionOn with
  | _ z => exact ⟨z, rfl⟩

/-- A normalized ray is continuous in the phase space. -/
private theorem continuous_of_normalized (h : Normalized v Γ) : Continuous Γ := by
  have h1 : Continuous fun s : ℝ => Γ (-2 * s) := continuousOn_univ.mp h.2.2.1
  have h2 : Γ = (fun s : ℝ => Γ (-2 * s)) ∘ fun u => -u / 2 := by
    funext u
    simp only [Function.comp]
    congr 1
    ring
  rw [h2]
  exact h1.comp (by fun_prop)

/-- Invariant tests are continuous on the phase space. -/
private theorem continuous_down (F : Test v) : Continuous F.down := by
  refine Continuous.quotient_lift ?_ _
  exact continuous_iff_continuousAt.mpr fun z =>
    ((F.smooth z.val z.property.1 (punctured_lift z)).continuousAt).comp
      continuous_subtype_val.continuousAt

/-- The ray has several lifts only at countably many times. -/
private theorem countable_hyperbolic (h : Normalized v Γ) : {u | Hyperbolic (Γ u)}.Countable := by
  have h1 (J : Finset (Fin 4)) :
      {s : ℝ | Hyperbolic (Γ (-2 * s)) ∧ faces v (space (Γ (-2 * s))) = J}.Countable := by
    have hd : DiscreteTopology
        {s : ℝ | Hyperbolic (Γ (-2 * s)) ∧ faces v (space (Γ (-2 * s))) = J} := by
      refine discreteTopology_subtype_iff.mpr fun s hs => ?_
      have h2 := h.2.2.2.2.1 s (mem_univ s) hs.1
      rw [nhdsWithin_univ] at h2
      rw [← eventually_false_iff_eq_bot, eventually_inf_principal, eventually_nhdsWithin_iff]
      filter_upwards [h2] with u hu hne hm
      rcases hu with hu | hu
      · exact hne hu
      · exact hu (hm.2.trans hs.2.symm)
    exact countable_coe_iff.mp countable_of_Lindelof_of_discrete
  have h2 : {s : ℝ | Hyperbolic (Γ (-2 * s))}.Countable := by
    refine Set.Countable.mono ?_ (countable_iUnion h1)
    intro s hs
    exact mem_iUnion.mpr ⟨faces v (space (Γ (-2 * s))), And.intro hs rfl⟩
  refine Set.Countable.mono ?_ (h2.image fun s => -2 * s)
  intro u hu
  have h3 : -2 * (-u / 2) = u := by ring
  refine (mem_image _ _ _).mpr (Exists.intro (-u / 2) (And.intro ?_ h3))
  change Hyperbolic (Γ (-2 * (-u / 2)))
  rwa [h3]

/-- The derivative of an invariant test along a ray, at a time with one lift, is computed along the
straight motion of the lift. -/
private theorem hasDerivAt_down (h : Normalized v Γ) {u : ℝ} (hu : ¬ Hyperbolic (Γ u)) {z : Shell v}
    (hz : z ∈ fiber (Γ u)) (F : Test v) {d : ℝ}
    (hd : HasDerivAt (fun t => F.fn (straight z.val t)) d 0) :
    HasDerivAt (fun u => F.down (Γ u)) (-d / 2) u := by
  have hu2 : -2 * (-u / 2) = u := by ring
  have hg : Glancing (Γ (-2 * (-u / 2))) := by
    rw [hu2]
    refine ⟨z, hz, fun w hw => ?_⟩
    by_contra hne
    exact hu ⟨w, hw, z, hz, hne⟩
  have hz2 : z ∈ fiber (Γ (-2 * (-u / 2))) := by rwa [hu2]
  have h1 := h.2.2.2.1 (-u / 2) (mem_univ _) hg z hz2 F
  rw [hasDerivWithinAt_univ] at h1
  have h2 : HasFDerivAt F.fn (fderiv ℝ F.fn z.val) (straight z.val 0) := by
    have h3 := ((F.smooth z.val z.property.1 (punctured_lift z)).differentiableAt
      (by simp)).hasFDerivAt
    simpa [straight] using h3
  have h3 : HasDerivAt (fun t : ℝ => straight z.val t) (hp z.val) 0 := by
    simpa using straight_deriv z.val 0
  have h4 := hd.unique (h2.comp_hasDerivAt 0 h3)
  rw [← h4] at h1
  have h5 : HasDerivAt (fun u : ℝ => -u / 2) (-1 / 2) u :=
    (hasDerivAt_id u).neg.div_const 2
  have h6 := HasDerivAt.comp u h1 h5
  refine (h6.congr_deriv (by ring)).congr_of_eventuallyEq (.of_forall fun x => ?_)
  simp only [Function.comp]
  congr 2
  ring

/-- The unit momentum of a lift of a normalized ray. -/
private theorem norm_momentum (h : Normalized v Γ) {u : ℝ} {z : Shell v} (hz : z ∈ fiber (Γ u)) :
    ‖z.val.2.1‖ ^ 2 = 1 := by
  have h1 : z.val.2.2 = -1 := by
    have h2 := (h.1 u).2
    rw [← show piChar z = Γ u from hz] at h2
    exact h2
  rw [z.property.2.2, h1]
  norm_num

/-- The radial momentum about a vertex, cut off near the opposite face, as an invariant test. -/
def radialTest (hv : AffineIndependent ℝ v) (i : Fin 4) (c : ℝ) : Test v where
  fn a := Real.smoothTransition (2 / c * bary v i a.1.1) * ⟪a.1.1 - v i, a.2.1⟫
  smooth a _ _ := by
    have h0 : ContDiff ℝ ∞ fun a : Ambient => a.1.1 - v 0 := by fun_prop
    have h1 : ContDiff ℝ ∞ fun a : Ambient => bary v i a.1.1 :=
      contDiff_const.add (contDiff_const.inner ℝ h0)
    exact ((Real.smoothTransition.contDiff.comp (contDiff_const.mul h1)).mul
      (ContDiff.inner ℝ (by fun_prop) (by fun_prop))).contDiffAt
  invariant a b _ _ _ _ h := by
    rw [← h.1]
    by_cases hi : i ∈ faces v a.1.1
    · rw [mem_faces.mp hi, mul_zero, Real.smoothTransition.zero, zero_mul, zero_mul]
    · congr 1
      refine h.2.2.2 _ fun j hj => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [← bary_sub, mem_faces.mp hj, bary_vertex v hv, if_neg hji, sub_zero]

/-- A closed ray meets every face. -/
theorem exists_mem_faces_of_periodicRay (hv : AffineIndependent ℝ v) {L : ℝ} (hL : 0 < L)
    {y : Path} (hy : PeriodicRay v L y) (i : Fin 4) : ∃ s : ℝ, i ∈ faces v (y s) := by
  by_contra! hmiss
  have hper := PeriodicRay.periodic hy
  have hb : Continuous (bary v i) := by
    unfold bary
    fun_prop
  have hpos (u : ℝ) : 0 < bary v i (y u) :=
    lt_of_le_of_ne (PeriodicRay.inside hy u i) fun h => hmiss u (mem_faces.mpr h.symm)
  obtain ⟨u₀, _, hu₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_isMinOn
    ⟨0, le_rfl, hL.le⟩ (hb.comp y.continuous).continuousOn
  have hc := hpos u₀
  have hmin (u : ℝ) : bary v i (y u₀) ≤ bary v i (y u) := by
    obtain ⟨u', hu', he⟩ := hper.exists_mem_Ico₀ hL u
    rw [he]
    exact hu₀ ⟨hu'.1, hu'.2.le⟩
  set c := bary v i (y u₀) with hcdef
  obtain ⟨Γ, h, hcov, hs⟩ := hy
  let F := radialTest hv i c
  have hone {x : Point} (hx : c / 2 < bary v i x) :
      Real.smoothTransition (2 / c * bary v i x) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have hd (u : ℝ) (hu : u ∉ {u | Hyperbolic (Γ u)}) :
      HasDerivAt (fun u => F.down (Γ u)) 1 u := by
    obtain ⟨z, hz⟩ := exists_lift (Γ u)
    have hzx : z.val.1.1 = y u := by
      rw [← hs u, ← show piChar z = Γ u from hz]
      rfl
    have hn := norm_momentum h hz
    have h1 : HasDerivAt (fun t => F.fn (straight z.val t)) (-2) 0 := by
      have h2 : (fun t => F.fn (straight z.val t)) =ᶠ[𝓝 0]
          fun t => ⟪z.val.1.1 - v i, z.val.2.1⟫ + t * (-2) := by
        have h3 : Continuous fun t : ℝ => bary v i (straight z.val t).1.1 := by
          refine hb.comp ?_
          unfold straight
          fun_prop
        have h4 : c / 2 < bary v i (straight z.val 0).1.1 := by
          have h5 := hmin u
          rw [← hzx] at h5
          simp only [straight, zero_smul, add_zero]
          linarith
        filter_upwards [h3.continuousAt.eventually (lt_mem_nhds h4)] with t ht
        change Real.smoothTransition (2 / c * bary v i (straight z.val t).1.1) *
          ⟪(straight z.val t).1.1 - v i, (straight z.val t).2.1⟫ = _
        rw [hone ht, one_mul]
        have h5 : (straight z.val t).1.1 - v i =
            (z.val.1.1 - v i) + (t * (-2)) • z.val.2.1 := by
          simp only [straight, hp, Prod.fst_add, Prod.smul_fst, smul_smul]
          abel
        have h6 : (straight z.val t).2.1 = z.val.2.1 := by
          simp [straight, hp]
        rw [h5, h6, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, mul_one]
      refine HasDerivAt.congr_of_eventuallyEq ?_ h2
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-2 : ℝ)).const_add
        ⟪z.val.1.1 - v i, z.val.2.1⟫
    exact (hasDerivAt_down h hu hz F h1).congr_deriv (by norm_num)
  have h1 := integral_eq_of_hasDerivAt_off_countable (fun u => F.down (Γ u)) (fun _ => (1 : ℝ))
    (a := 0) (b := L) (countable_hyperbolic h)
    ((continuous_down F).comp (continuous_of_normalized h)).continuousOn
    (fun u hu => hd u hu.2) (intervalIntegrable_const)
  have h2 : F.down (Γ L) = F.down (Γ 0) := by
    have h3 := hcov 0
    rw [zero_add] at h3
    rw [h3]
    generalize Γ 0 = p
    induction p using Quotient.inductionOn with
    | _ z => rfl
  rw [h2, sub_self, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
  exact hL.ne' h1

end HearingTetrahedra.Wave.ImageEvaluation
