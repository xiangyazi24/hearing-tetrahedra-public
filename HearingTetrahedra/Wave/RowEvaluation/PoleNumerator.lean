import HearingTetrahedra.InsertionGerm.ProfileSplit
import HearingTetrahedra.Wave.RowEvaluation.LocalMatching
import HearingTetrahedra.Wave.RowEvaluation.PoleLayers
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkFront

/-!
# The simple pole of the front density at an optical azimuth

If the difference (`τ = 1`) or the sum (`τ = -1`) of the azimuths is optical, then the density
of the front, times the coordinate across the hyperplane `d 1 = τ * d 2`, extends to a smooth
function near the central direction.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The difference of two slopes with the same longitudinal component. -/
private theorem slope_sub {η u v r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h1 : r ^ 2 = 1 - η ^ 2 - u ^ 2) (h2 : r' ^ 2 = 1 - η ^ 2 - v ^ 2) :
    u / r - v / r' = (u - v) * (1 / r + v * (u + v) / ((r + r') * (r * r'))) := by
  have h3 : 0 < r + r' := by linarith
  have h4 : r' - r = (u - v) * (u + v) / (r + r') := by
    rw [eq_div_iff h3.ne']
    linear_combination h2 - h1
  have h5 : u / r - v / r' = (u - v) / r + v * (r' - r) / (r * r') := by
    field_simp
    ring
  rw [h5, h4]
  simp only [div_eq_mul_inv, mul_inv, one_mul]
  ring

/-- The denominator of the angular kernel near an optical azimuth is the distance times an analytic
function that does not vanish. -/
private theorem exists_denominator {ν s₀ : ℝ} (hν : ν ≠ 0) (hsin : Real.sin (Real.pi * ν) ≠ 0)
    (hopt : Real.cos (ν * s₀) = Real.cos (Real.pi * ν)) :
    ∃ D : ℝ → ℝ, AnalyticAt ℝ D 0 ∧ D 0 ≠ 0 ∧ ∀ z,
      Real.cos (ν * (s₀ + Real.arctan z)) - Real.cos (Real.pi * ν) = z * D z := by
  let H : ℝ → ℝ := fun z => Real.cos (ν * (s₀ + Real.arctan z)) - Real.cos (Real.pi * ν)
  have h0 : H 0 = 0 := by simp only [H, Real.arctan_zero, add_zero, hopt, sub_self]
  have hc : ContDiff ℝ ω H := by
    have h1 : ContDiff ℝ ω fun z : ℝ => ν * (s₀ + Real.arctan z) :=
      contDiff_const.mul (contDiff_const.add Real.contDiff_arctan)
    exact (Real.contDiff_cos.comp h1).sub contDiff_const
  have hd : HasDerivAt H (-Real.sin (ν * s₀) * ν) 0 := by
    have h1 : HasDerivAt (fun z : ℝ => ν * (s₀ + Real.arctan z)) ν 0 := by
      simpa using ((Real.hasDerivAt_arctan 0).const_add s₀).const_mul ν
    have h2 : HasDerivAt H (-Real.sin (ν * (s₀ + Real.arctan 0)) * ν) 0 :=
      h1.cos.sub_const (Real.cos (Real.pi * ν))
    rwa [Real.arctan_zero, add_zero] at h2
  refine ⟨dslope H 0, InsertionGerm.analyticAt_dslope hc.contDiffAt.analyticAt, ?_, fun z => ?_⟩
  · rw [dslope_same, hd.deriv]
    refine mul_ne_zero (neg_ne_zero.mpr fun h => hsin ?_) hν
    have h1 := Real.sin_sq_add_cos_sq (ν * s₀)
    have h2 := Real.sin_sq_add_cos_sq (Real.pi * ν)
    rw [h, hopt] at h1
    have h3 : Real.sin (Real.pi * ν) ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp h3
  · have h1 := sub_smul_dslope H 0 z
    rw [h0, sub_zero, sub_zero, smul_eq_mul] at h1
    exact h1.symm

variable {ν ψ φ τ a₀ : ℝ}

/-- **The density without its pole.** Near the central direction `(a₀, 0, 0)` the density of the
front times the coordinate across the hyperplane of the pole extends to a smooth function. -/
theorem exists_poleNumer (hτ : τ = 1 ∨ τ = -1) (ha : a₀ ^ 2 < 1) (hν : ν ≠ 0)
    (hsin : Real.sin (Real.pi * ν) ≠ 0)
    (hopt : Real.cos (ν * (ψ - τ * φ)) = Real.cos (Real.pi * ν))
    (hreg : Real.cos (ν * (ψ + τ * φ)) ≠ Real.cos (Real.pi * ν)) : ∃ ε : ℝ, 0 < ε ∧
      ∀ bc : Dir → ℝ, ContDiff ℝ ∞ bc → tsupport bc ⊆ Metric.ball ![a₀, 0, 0] ε →
        ∃ n : Dir → ℂ, ContDiff ℝ ∞ n ∧ tsupport n ⊆ tsupport bc ∧
          ∀ v, poleCoord τ v ≠ 0 → n v = twoDensity ν ψ φ bc v * (poleCoord τ v : ℂ) := by
  obtain ⟨D, hD, hD0, hDz⟩ := exists_denominator hν hsin hopt
  have hτ2 : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  let v₀ : Dir := ![a₀, 0, 0]
  let r₁ : Dir → ℝ := fun v => radialCosine (v 0) (v 1)
  let r₂ : Dir → ℝ := fun v => radialCosine (v 0) (v 2)
  let p : Dir → ℝ := fun v => v 1 / r₁ v
  let q : Dir → ℝ := fun v => τ * v 2 / r₂ v
  let F : Dir → ℝ := fun v => 1 / r₁ v + τ * v 2 * (v 1 + τ * v 2) /
    ((r₁ v + r₂ v) * (r₁ v * r₂ v))
  let X : Dir → ℝ := fun v => F v / (1 + p v * q v)
  let z : Dir → ℝ := fun v => poleCoord τ v * X v
  let c := -ν * Real.sin (Real.pi * ν) / (2 * Real.pi)
  let θ' : Dir → ℝ := fun v => rayAzimuth ψ (v 0) (v 1) + τ * rayAzimuth φ (v 0) (v 2)
  let g : Dir → ℝ := fun v => τ * (c / (X v * D (z v)) - poleCoord τ v * angularKernel ν (θ' v)) /
    (r₁ v * r₂ v)
  have a1 : v₀ 1 = 0 := rfl
  have a2 : v₀ 2 = 0 := rfl
  have ha1 : 0 < 1 - a₀ ^ 2 := by linarith
  let d := Real.sqrt (1 - a₀ ^ 2)
  have hd : 0 < d := Real.sqrt_pos.mpr ha1
  have r10 : r₁ v₀ = d := by
    change Real.sqrt (1 - a₀ ^ 2 - 0 ^ 2) = _
    norm_num [d]
  have r20 : r₂ v₀ = d := by
    change Real.sqrt (1 - a₀ ^ 2 - 0 ^ 2) = _
    norm_num [d]
  have hr1 : ContDiffAt ℝ ω r₁ v₀ := by
    refine ContDiffAt.sqrt (by fun_prop) ?_
    change 1 - a₀ ^ 2 - 0 ^ 2 ≠ 0
    norm_num
    exact ha1.ne'
  have hr2 : ContDiffAt ℝ ω r₂ v₀ := by
    refine ContDiffAt.sqrt (by fun_prop) ?_
    change 1 - a₀ ^ 2 - 0 ^ 2 ≠ 0
    norm_num
    exact ha1.ne'
  have c0 : ContDiffAt ℝ ω (fun v : Dir => v 1) v₀ := by fun_prop
  have c2 : ContDiffAt ℝ ω (fun v : Dir => τ * v 2) v₀ := by fun_prop
  have hp : ContDiffAt ℝ ω p v₀ := c0.div hr1 (by rw [r10]; exact hd.ne')
  have hq : ContDiffAt ℝ ω q v₀ := c2.div hr2 (by rw [r20]; exact hd.ne')
  have p0 : p v₀ = 0 := by simp only [p, a1, zero_div]
  have q0 : q v₀ = 0 := by simp only [q, a2, mul_zero, zero_div]
  have hF : ContDiffAt ℝ ω F v₀ := by
    refine (contDiffAt_const.div hr1 (by rw [r10]; exact hd.ne')).add
      ((c2.mul (c0.add c2)).div ((hr1.add hr2).mul (hr1.mul hr2)) ?_)
    simp only [r10, r20]
    positivity
  have F0 : F v₀ = 1 / d := by simp only [F, a1, a2, r10, mul_zero, zero_div, add_zero]
  have hX : ContDiffAt ℝ ω X v₀ := by
    refine hF.div (contDiffAt_const.add (hp.mul hq)) ?_
    simp [p0]
  have X0 : X v₀ = 1 / d := by simp only [X, F0, p0, zero_mul, add_zero, div_one]
  have hw : ContDiffAt ℝ ω (poleCoord τ) v₀ := c0.sub c2
  have w0 : poleCoord τ v₀ = 0 := by simp only [poleCoord, a1, a2, mul_zero, sub_zero]
  have hz : ContDiffAt ℝ ω z v₀ := hw.mul hX
  have z0 : z v₀ = 0 := by simp only [z, w0, zero_mul]
  have hDz' : ContDiffAt ℝ ω (fun v => D (z v)) v₀ := by
    refine ContDiffAt.comp v₀ ?_ hz
    rw [z0]
    exact hD.contDiffAt
  have az (χ : ℝ) (r : Dir → ℝ) (u : Dir → ℝ) (hr : ContDiffAt ℝ ω r v₀) (h0 : r v₀ = d)
      (hu : ContDiffAt ℝ ω u v₀) : ContDiffAt ℝ ω (fun v => χ + Real.arctan (u v / r v)) v₀ :=
    contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp v₀
      (hu.div hr (by rw [h0]; exact hd.ne')))
  have hθ : ContDiffAt ℝ ω θ' v₀ := (az ψ r₁ (fun v => v 1) hr1 r10 c0).add
    (contDiffAt_const.mul (az φ r₂ (fun v => v 2) hr2 r20 (by fun_prop)))
  have θ0 : θ' v₀ = ψ + τ * φ := by
    simp only [θ', rayAzimuth, a1, a2, zero_div, Real.arctan_zero, add_zero]
  have hK : ContDiffAt ℝ ω (fun v => angularKernel ν (θ' v)) v₀ := by
    unfold angularKernel
    refine contDiffAt_const.div ((Real.contDiff_cos.contDiffAt.comp v₀
      (contDiffAt_const.mul hθ)).sub contDiffAt_const) ?_
    simp only [θ0]
    exact sub_ne_zero.mpr hreg
  have hg : ContDiffAt ℝ ω g v₀ := by
    refine (contDiffAt_const.mul ((contDiffAt_const.div (hX.mul hDz') ?_).sub (hw.mul hK))).div
      (hr1.mul hr2) ?_
    · simp only [X0, z0]
      exact mul_ne_zero (by positivity) hD0
    · simp only [r10, r20]
      positivity
  have hident : ∀ᶠ v in 𝓝 v₀, poleCoord τ v ≠ 0 →
      g v = frontDensity ν ψ φ v / (r₁ v * r₂ v) * poleCoord τ v := by
    have e1 : ∀ᶠ v in 𝓝 v₀, 0 < 1 - v 0 ^ 2 - v 1 ^ 2 := by
      refine continuousAt_const.eventually_lt (by fun_prop) ?_
      change 0 < 1 - a₀ ^ 2 - 0 ^ 2
      rw [zero_pow two_ne_zero, sub_zero]
      exact ha1
    have e2 : ∀ᶠ v in 𝓝 v₀, 0 < 1 - v 0 ^ 2 - v 2 ^ 2 := by
      refine continuousAt_const.eventually_lt (by fun_prop) ?_
      change 0 < 1 - a₀ ^ 2 - 0 ^ 2
      rw [zero_pow two_ne_zero, sub_zero]
      exact ha1
    have e3 : ∀ᶠ v in 𝓝 v₀, 0 < 1 + p v * q v := by
      refine continuousAt_const.eventually_lt (continuousAt_const.add
        (hp.continuousAt.mul hq.continuousAt)) ?_
      simp [p0]
    filter_upwards [e1, e2, e3] with v h1 h2 h3 hv
    have s1 : 0 < r₁ v := Real.sqrt_pos.mpr h1
    have s2 : 0 < r₂ v := Real.sqrt_pos.mpr h2
    have k1 : p v - q v = poleCoord τ v * F v := by
      refine slope_sub (η := v 0) s1 s2 (Real.sq_sqrt h1.le) ?_
      rw [mul_pow, hτ2, one_mul]
      exact Real.sq_sqrt h2.le
    have k2 : Real.arctan (p v) - Real.arctan (q v) = Real.arctan (z v) := by
      rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add (by linarith)]
      congr 1
      simp only [z, X]
      rw [← sub_eq_add_neg, k1, mul_neg, sub_neg_eq_add, mul_div_assoc]
    have k3 : rayAzimuth ψ (v 0) (v 1) - τ * rayAzimuth φ (v 0) (v 2) =
        ψ - τ * φ + Real.arctan (z v) := by
      rw [← k2]
      have k4 : Real.arctan (q v) = τ * Real.arctan (v 2 / r₂ v) := by
        simp only [q]
        rcases hτ with rfl | rfl
        · rw [one_mul, one_mul]
        · rw [neg_one_mul, neg_one_mul, neg_div, Real.arctan_neg]
      rw [k4]
      simp only [rayAzimuth, p, r₁, r₂]
      ring
    have k5 : frontDensity ν ψ φ v = τ * (angularKernel ν (rayAzimuth ψ (v 0) (v 1) -
        τ * rayAzimuth φ (v 0) (v 2)) - angularKernel ν (θ' v)) := by
      simp only [frontDensity, θ']
      rcases hτ with rfl | rfl
      · simp only [one_mul]
      · simp only [neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg]
        ring
    have k6 : angularKernel ν (ψ - τ * φ + Real.arctan (z v)) * poleCoord τ v =
        c / (X v * D (z v)) := by
      rw [angularKernel, hDz]
      change c / (poleCoord τ v * X v * D (z v)) * poleCoord τ v = _
      rw [mul_assoc, div_mul_eq_mul_div, mul_comm c, mul_div_mul_left _ _ hv]
    rw [k5, k3]
    simp only [g]
    rw [← k6]
    ring
  obtain ⟨u, hu, hsm⟩ := hg.contDiffOn (m := ∞) (by simp) (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hu hident)
  refine ⟨ε, hε, fun bc hbc hbs => ⟨fun v => Complex.I * ((bc v * g v : ℝ) : ℂ), ?_, ?_, ?_⟩⟩
  · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_mul_of_support
      Metric.isOpen_ball hbc hbs (hsm.mono (hball.trans inter_subset_left))))
  · exact closure_mono fun v hv h => hv (by simp [h])
  · intro v hv
    by_cases hb : bc v = 0
    · simp [twoDensity, hb]
    · have h1 := (hball (hbs (subset_tsupport bc hb))).2 hv
      beta_reduce
      rw [h1, twoDensity, mul_assoc, ← Complex.ofReal_mul]
      congr 2
      simp only [r₁, r₂]
      ring

/-- The density on the hyperplane of the pole: one half of the optical wave. -/
def poleHalf (τ : ℝ) (bc : Dir → ℝ) (p : ℝ × ℝ) : ℂ :=
  ((τ / 2 * (bc (polePlane τ p) / radialCosine p.1 p.2) : ℝ) : ℂ)

/-- The density on the hyperplane is smooth with small support. -/
theorem poleHalf_facts {T ε : ℝ} (hT : T < 1) {bc : Dir → ℝ}
    (hbc : ContDiff ℝ ∞ bc)
    (hbs : tsupport bc ⊆ Metric.closedBall ![a₀, 0, 0] ε)
    (hT' : ∀ v ∈ tsupport bc, v 0 ^ 2 + v 1 ^ 2 < T) :
    ContDiff ℝ ∞ (poleHalf τ bc) ∧
      tsupport (poleHalf τ bc) ⊆ Metric.closedBall (a₀, 0) ε := by
  have hp : ContDiff ℝ ∞ (polePlane τ) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd
    · exact contDiff_const.mul contDiff_snd
  have h1 : tsupport (fun p => bc (polePlane τ p)) ⊆ polePlane τ ⁻¹' tsupport bc :=
    closure_minimal (fun p hp' => subset_tsupport bc hp')
      ((isClosed_tsupport bc).preimage hp.continuous)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => bc (polePlane τ p) * (radialCosine p.1 p.2)⁻¹ := by
    let O : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < T}
    have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
    refine contDiff_mul_of_support hO (hbc.comp hp) (fun p hp' => hT' _ (h1 hp')) fun p hp' => ?_
    have h3 : 0 < 1 - p.1 ^ 2 - p.2 ^ 2 := by
      have h4 : p.1 ^ 2 + p.2 ^ 2 < T := hp'
      linarith
    have h5 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 1 - p.1 ^ 2 - p.2 ^ 2) p := by fun_prop
    exact (ContDiffAt.inv (h5.sqrt h3.ne') (Real.sqrt_pos.mpr h3).ne').contDiffWithinAt
  refine ⟨Complex.ofRealCLM.contDiff.comp (contDiff_const.mul h2), ?_⟩
  refine closure_minimal (fun p hp' => ?_) Metric.isClosed_closedBall
  have h3 : bc (polePlane τ p) ≠ 0 := fun h => hp' (by simp [poleHalf, h])
  have h4 := hbs (subset_tsupport bc h3)
  rw [Metric.mem_closedBall] at h4 ⊢
  rw [Prod.dist_eq]
  exact max_le ((dist_le_pi_dist (polePlane τ p) ![a₀, 0, 0] 0).trans h4)
    ((dist_le_pi_dist (polePlane τ p) ![a₀, 0, 0] 1).trans h4)

end HearingTetrahedra.Wave.RowEvaluation
