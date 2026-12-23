import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkSilent

/-!
# The direct front at the apex with an optical azimuth

At the apex of the altitude band with one tie the azimuth is optical. The direct ray, the face
images and the pole of the diffracted wave still arrive no later than the ray through the edge,
so a time window after that distance sees only the tail of the diffracted wave, whose integral
may be cut off near the angle zero. The exact formula holds at regular azimuths, which are
almost all pairs of points.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The cosine kernel of a wedge decays rapidly, near a pair of points with any azimuths, for
time windows which start after the distance through the edge. The bound is stated at the pairs
with regular azimuths, where the exact formula holds. -/
theorem rapid_cosine_after_regular {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {x₀ y₀ : Point}
    (hx : x₀ ∈ wedgeSet β) (hy : y₀ ∈ wedgeSet β) (hsx : planePart x₀ ∈ Complex.slitPlane)
    (hsy : planePart y₀ ∈ Complex.slitPlane)
    {L₀ : ℝ} (hL : Real.sqrt ((‖planePart x₀‖ + ‖planePart y₀‖) ^ 2 + (x₀ 2 - y₀ 2) ^ 2) < L₀)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hs : tsupport ρ ⊆ Ioi L₀) :
    ∃ U ∈ 𝓝 (x₀, y₀), ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U,
      RegularAzimuth (Real.pi / β)
        (Complex.arg (planePart z.1) - Complex.arg (planePart z.2)) →
      RegularAzimuth (Real.pi / β)
        (Complex.arg (planePart z.1) + Complex.arg (planePart z.2)) →
      ∀ K : ℝ, 0 < K →
        ‖spectralKernel β (cosineTransform (timeTest ρ K)) z.1 z.2‖ ≤ C / K ^ N := by
  set ν := Real.pi / β with hν
  let s : Point × Point → ℝ := fun z =>
    Complex.arg (planePart z.1) - Complex.arg (planePart z.2)
  let s' : Point × Point → ℝ := fun z =>
    Complex.arg (planePart z.1) + Complex.arg (planePart z.2)
  let A : Point × Point → ℝ := fun z =>
    ‖planePart z.1‖ ^ 2 + ‖planePart z.2‖ ^ 2 + (z.1 2 - z.2 2) ^ 2
  let B : Point × Point → ℝ := fun z => 2 * (‖planePart z.1‖ * ‖planePart z.2‖)
  let R : (Point × Point) × ℝ → ℝ := fun q => Real.sqrt (A q.1 + B q.1 * Real.cosh q.2)
  have hRc : Continuous R := by
    have hpl : Continuous (planePart : Point → ℂ) := by
      unfold planePart
      fun_prop
    have h2 : Continuous fun x : Point => x 2 := PiLp.continuous_apply 2 _ 2
    have cA : Continuous A := (((hpl.comp continuous_fst).norm.pow 2).add
      ((hpl.comp continuous_snd).norm.pow 2)).add
        (((h2.comp continuous_fst).sub (h2.comp continuous_snd)).pow 2)
    have cB : Continuous B := continuous_const.mul
      ((hpl.comp continuous_fst).norm.mul (hpl.comp continuous_snd).norm)
    exact ((cA.comp continuous_fst).add ((cB.comp continuous_fst).mul
      (Real.continuous_cosh.comp continuous_snd))).sqrt
  -- the angles near zero are outside the window
  obtain ⟨u₀, hu₀, hsmall⟩ : ∃ u₀ : ℝ, 0 < u₀ ∧
      ∀ᶠ z in 𝓝 (x₀, y₀), ∀ u : ℝ, |u| ≤ u₀ → R (z, u) < L₀ := by
    have h : R ((x₀, y₀), 0) < L₀ := by
      have e : R ((x₀, y₀), 0) =
          Real.sqrt ((‖planePart x₀‖ + ‖planePart y₀‖) ^ 2 + (x₀ 2 - y₀ 2) ^ 2) := by
        simp only [R, A, B, Real.cosh_zero, mul_one]
        congr 1
        ring
      rwa [e]
    have h' := hRc.continuousAt.eventually_lt_const h
    rw [nhds_prod_eq] at h'
    obtain ⟨V, hV, W, hW, hVW⟩ := eventually_prod_iff.mp h'
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hW
    refine ⟨r / 2, half_pos hr, hV.mono fun z hz u hu => hVW hz (hball ?_)⟩
    rw [Real.dist_eq, sub_zero]
    exact hu.trans_lt (half_lt_self hr)
  let χ : ℝ → ℝ := fun u => Real.smoothTransition ((u ^ 2 - u₀ ^ 2 / 4) / (u₀ ^ 2 / 2))
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  have hχ0 (u : ℝ) (hu : |u| < u₀ / 2) : χ u = 0 := by
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    have h := pow_le_pow_left₀ (abs_nonneg u) hu.le 2
    rw [sq_abs] at h
    nlinarith
  have hχ1 (u : ℝ) (hu : u₀ ≤ |u|) : χ u = 1 := by
    refine Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr ?_)
    have h := pow_le_pow_left₀ hu₀.le hu 2
    rw [sq_abs] at h
    nlinarith [sq_nonneg u₀]
  have hχeven (u : ℝ) : χ (-u) = χ u := by simp only [χ, neg_sq]
  let H : (Point × Point) × ℝ → ℂ := fun q =>
    (χ q.2 : ℂ) * (hyperKernel ν (s q.1) q.2 - hyperKernel ν (s' q.1) q.2)
  let g₁ : (Point × Point) × ℝ → ℂ := fun q => H q * (-((deriv ρ (R q) : ℝ) : ℂ) / (2 * Real.pi * R q))
  let g₂ : (Point × Point) × ℝ → ℂ := fun q =>
    H q * (-(Complex.I * ((ρ (R q) : ℝ) : ℂ)) / (2 * Real.pi * R q))
  let p₀ : Point × Point := (x₀, y₀)
  let O : Set ((Point × Point) × ℝ) :=
    {q | planePart q.1.1 ∈ Complex.slitPlane ∧ planePart q.1.2 ∈ Complex.slitPlane}
  have hplane : Continuous (planePart : Point → ℂ) := by
    unfold planePart
    fun_prop
  have hpsmooth : ContDiff ℝ ∞ (planePart : Point → ℂ) := by
    have h : (planePart : Point → ℂ) = fun x => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
      funext x
      apply Complex.ext <;> simp [planePart]
    rw [h]
    have hco (i : Fin 3) : ContDiff ℝ ∞ fun x : Point => (x i : ℂ) :=
      Complex.ofRealCLM.contDiff.comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff
    exact (hco 0).add ((hco 1).mul contDiff_const)
  have hO : IsOpen O :=
    (Complex.isOpen_slitPlane.preimage (hplane.comp (continuous_fst.comp continuous_fst))).inter
      (Complex.isOpen_slitPlane.preimage (hplane.comp (continuous_snd.comp continuous_fst)))
  have hp₀ (u : ℝ) : (p₀, u) ∈ O := ⟨hsx, hsy⟩
  -- smoothness of the phase and of the amplitudes
  have hRsq (q : (Point × Point) × ℝ) (hq : q ∈ O) : 0 < A q.1 + B q.1 * Real.cosh q.2 := by
    have n1 : 0 < ‖planePart q.1.1‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hq.1)
    have n2 : 0 < ‖planePart q.1.2‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hq.2)
    have := Real.cosh_pos q.2
    have : 0 < B q.1 := by positivity
    have : 0 ≤ A q.1 := by positivity
    positivity
  have hsm : ∀ q ∈ O, ContDiffAt ℝ ∞ R q ∧ ContDiffAt ℝ ∞ H q := by
    intro q hq
    have c1 : ContDiffAt ℝ ∞ (fun q : (Point × Point) × ℝ => planePart q.1.1) q :=
      (hpsmooth.comp (contDiff_fst.comp contDiff_fst)).contDiffAt
    have c2 : ContDiffAt ℝ ∞ (fun q : (Point × Point) × ℝ => planePart q.1.2) q :=
      (hpsmooth.comp (contDiff_snd.comp contDiff_fst)).contDiffAt
    have n1 := c1.norm ℝ (Complex.slitPlane_ne_zero hq.1)
    have n2 := c2.norm ℝ (Complex.slitPlane_ne_zero hq.2)
    have harg (z : ℂ) (hz : z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg z := by
      have h : Complex.arg = fun w => (Complex.log w).im := funext fun w => (Complex.log_im w).symm
      rw [h]
      exact Complex.imCLM.contDiff.contDiffAt.comp z ((Complex.contDiffAt_log hz).restrict_scalars ℝ)
    have a1 := (harg _ hq.1).comp q c1
    have a2 := (harg _ hq.2).comp q c2
    have hco (i : Fin 3) : ContDiff ℝ ∞ fun x : Point => x i :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff
    have z1 : ContDiffAt ℝ ∞ (fun q : (Point × Point) × ℝ => q.1.1 2) q :=
      ((hco 2).comp (contDiff_fst.comp contDiff_fst)).contDiffAt
    have z2 : ContDiffAt ℝ ∞ (fun q : (Point × Point) × ℝ => q.1.2 2) q :=
      ((hco 2).comp (contDiff_snd.comp contDiff_fst)).contDiffAt
    have cu : ContDiffAt ℝ ∞ (fun q : (Point × Point) × ℝ => Real.cosh q.2) q :=
      (Real.contDiff_cosh.comp contDiff_snd).contDiffAt
    have hu : ContDiffAt ℝ ∞ (fun q : (Point × Point) × ℝ => (q.2 : ℂ)) q :=
      (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffAt
    refine ⟨?_, ?_⟩
    · exact ((((n1.pow 2).add (n2.pow 2)).add ((z1.sub z2).pow 2)).add
        ((contDiffAt_const.mul (n1.mul n2)).mul cu)).sqrt (hRsq q hq).ne'
    · by_cases hq0 : |q.2| < u₀ / 2
      · have h0 : H =ᶠ[𝓝 q] fun _ => 0 := by
          have h1 : ∀ᶠ w : (Point × Point) × ℝ in 𝓝 q, |w.2| < u₀ / 2 :=
            continuous_snd.abs.continuousAt.eventually_lt_const hq0
          filter_upwards [h1] with w hw
          simp only [H, hχ0 _ hw, Complex.ofReal_zero, zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq h0
      have hne : q.2 ≠ 0 := fun h => hq0 (by rw [h, abs_zero]; positivity)
      have hdom (w : ℝ) : (w, (q.2 : ℂ)) ∈ hyperDomain ν := by
        have hν0 : ν ≠ 0 := (div_pos Real.pi_pos hβ.1).ne'
        have h3 : 1 < Real.cosh (ν * q.2) := Real.one_lt_cosh.mpr (mul_ne_zero hν0 hne)
        have key (t : ℝ) : Complex.cosh (ν * (q.2 : ℂ)) - (Real.cos t : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, ← Complex.ofReal_sub]
          exact Complex.ofReal_ne_zero.mpr (by linarith [Real.cos_le_one t])
        exact ⟨key _, key _⟩
      have k (w : (Point × Point) × ℝ → ℝ) (hw : ContDiffAt ℝ ∞ w q) :
          ContDiffAt ℝ ∞ (fun q => hyperKernel ν (w q) q.2) q :=
        ((contDiffOn_hyperKernel ν).contDiffAt ((isOpen_hyperDomain ν).mem_nhds
          (hdom (w q)))).comp q (f := fun q => (w q, (q.2 : ℂ))) (hw.prodMk hu)
      have hχq : ContDiffAt ℝ ∞ (fun q : (Point × Point) × ℝ => (χ q.2 : ℂ)) q :=
        (Complex.ofRealCLM.contDiff.comp (hχs.comp contDiff_snd)).contDiffAt
      exact hχq.mul ((k (fun q => s q.1) (a1.sub a2)).sub (k (fun q => s' q.1) (a1.add a2)))
  have hR0 (q : (Point × Point) × ℝ) (hq : q ∈ O) : 0 < R q := Real.sqrt_pos.mpr (hRsq q hq)
  have hRo : ContDiffOn ℝ ∞ R O := fun q hq => (hsm q hq).1.contDiffWithinAt
  have hρ' : ContDiff ℝ ∞ (deriv ρ) := by simpa using hρ.iterate_deriv 1
  have hden (q : (Point × Point) × ℝ) (hq : q ∈ O) :
      ContDiffAt ℝ ∞ (fun q => (2 * (Real.pi : ℂ) * (R q : ℂ))⁻¹) q :=
    (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp q (hsm q hq).1)).inv
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        (Complex.ofReal_ne_zero.mpr (hR0 q hq).ne'))
  have hg₁ : ContDiffOn ℝ ∞ g₁ O := fun q hq => by
    refine ContDiffAt.contDiffWithinAt ?_
    have h : ContDiffAt ℝ ∞ (fun q => ((deriv ρ (R q) : ℝ) : ℂ)) q :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp q (hρ'.contDiffAt.comp q (hsm q hq).1)
    simp only [g₁, div_eq_mul_inv]
    exact (hsm q hq).2.mul (h.neg.mul (hden q hq))
  have hg₂ : ContDiffOn ℝ ∞ g₂ O := fun q hq => by
    refine ContDiffAt.contDiffWithinAt ?_
    have h : ContDiffAt ℝ ∞ (fun q => ((ρ (R q) : ℝ) : ℂ)) q :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp q (hρ.contDiffAt.comp q (hsm q hq).1)
    simp only [g₂, div_eq_mul_inv]
    exact (hsm q hq).2.mul ((contDiffAt_const.mul h).neg.mul (hden q hq))
  -- the parameters near the reference pair
  have hρ0 (t : ℝ) (ht : t ≤ L₀) : t ∉ tsupport ρ := fun h => not_lt.mpr ht (hs h)
  have hρz (t : ℝ) (ht : t ≤ L₀) : ρ t = 0 ∧ deriv ρ t = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (hρ0 t ht),
      image_eq_zero_of_notMem_tsupport fun h => hρ0 t ht (tsupport_deriv_subset h)⟩
  have hcA : Continuous A := by
    have h2 : Continuous fun x : Point => x 2 := PiLp.continuous_apply 2 _ 2
    exact (((hplane.comp continuous_fst).norm.pow 2).add
      ((hplane.comp continuous_snd).norm.pow 2)).add
        (((h2.comp continuous_fst).sub (h2.comp continuous_snd)).pow 2)
  have hcB : Continuous B := continuous_const.mul
    ((hplane.comp continuous_fst).norm.mul (hplane.comp continuous_snd).norm)
  have hnear₁ : ∀ᶠ z in 𝓝 p₀, Real.sqrt (A z + B z) < L₀ := by
    have h : Real.sqrt (A p₀ + B p₀) < L₀ := by
      have e : A p₀ + B p₀ =
          (‖planePart x₀‖ + ‖planePart y₀‖) ^ 2 + (x₀ 2 - y₀ 2) ^ 2 := by
        simp only [A, B, p₀]
        ring
      rwa [e]
    exact (hcA.add hcB).sqrt.continuousAt.eventually_lt_const h
  -- a bound for the hyperbolic angle on the support
  obtain ⟨T, hT⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hB₀ : 0 < B p₀ := by
    have n1 : 0 < ‖planePart x₀‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hsx)
    have n2 : 0 < ‖planePart y₀‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hsy)
    simp only [B, p₀]
    positivity
  let M : ℝ := 2 * T ^ 2 / B p₀ + 1
  have hfar : ∀ᶠ z in 𝓝 p₀, ∀ u : ℝ, u ∉ Icc (-M) M → R (z, u) ∉ tsupport ρ := by
    have h : ∀ᶠ z in 𝓝 p₀, B p₀ / 2 < B z :=
      hcB.continuousAt.eventually_const_lt (half_lt_self hB₀)
    filter_upwards [h] with z hz u hu hmem
    have h3 : |R (z, u)| ≤ T := by
      have h := hT hmem
      rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
    have hu' : M < |u| := by
      by_contra h
      exact hu (abs_le.mp (not_lt.mp h))
    have h4 : |u| ≤ Real.cosh u := by
      rw [← Real.cosh_abs]
      have h5 := Real.self_le_sinh_iff.mpr (abs_nonneg u)
      exact h5.trans (Real.sinh_lt_cosh _).le
    have hA : 0 ≤ A z := by positivity
    have h5 : 0 ≤ A z + B z * Real.cosh u :=
      add_nonneg hA (mul_nonneg (by linarith) (Real.cosh_pos _).le)
    have h6 : A z + B z * Real.cosh u ≤ T ^ 2 := by
      have h7 : R (z, u) ^ 2 = A z + B z * Real.cosh u := Real.sq_sqrt h5
      rw [← h7]
      exact sq_le_sq' (abs_le.mp h3).1 (abs_le.mp h3).2
    have h8 : B p₀ / 2 * M ≤ B z * Real.cosh u :=
      mul_le_mul hz.le (hu'.le.trans h4) (by positivity) (by linarith)
    have h9 : B p₀ / 2 * M = T ^ 2 + B p₀ / 2 := by
      simp only [M]
      field_simp
    linarith
  have hzero (z : Point × Point) (hz : Real.sqrt (A z + B z) < L₀)
      (hf : ∀ u : ℝ, u ∉ Icc (-M) M → R (z, u) ∉ tsupport ρ) (u : ℝ) (hu : u ∉ Icc (-M) M) :
      g₁ (z, u) = 0 ∧ g₂ (z, u) = 0 := by
    have h1 := image_eq_zero_of_notMem_tsupport (hf u hu)
    have h2 : deriv ρ (R (z, u)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hf u hu (tsupport_deriv_subset h)
    simp [g₁, g₂, h1, h2]
  have hcrit (g : (Point × Point) × ℝ → ℂ)
      (hg : ∀ q, ρ (R q) = 0 → deriv ρ (R q) = 0 → g q = 0) (u : ℝ) :
      (∃ e : ℝ, fderiv ℝ R (p₀, u) (0, e) ≠ 0) ∨ g =ᶠ[𝓝 (p₀, u)] 0 := by
    by_cases hu : u = 0
    · refine Or.inr ?_
      subst hu
      have h : R (p₀, 0) < L₀ := by
        have e : R (p₀, 0) = Real.sqrt (A p₀ + B p₀) := by
          simp only [R, Real.cosh_zero, mul_one]
        rw [e]
        exact hnear₁.self_of_nhds
      filter_upwards [(hsm _ (hp₀ 0)).1.continuousAt.eventually_lt_const h] with q hq
      obtain ⟨e1, e2⟩ := hρz _ hq.le
      exact hg q e1 e2
    · refine Or.inl ⟨1, ?_⟩
      have h1 : HasDerivAt (fun v : ℝ => R (p₀, v))
          (B p₀ * Real.sinh u / (2 * R (p₀, u))) u :=
        (((Real.hasDerivAt_cosh u).const_mul (B p₀)).const_add (A p₀)).sqrt
          (hRsq _ (hp₀ u)).ne'
      have h2 := ((hsm _ (hp₀ u)).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u
        ((hasDerivAt_const u p₀).prodMk (hasDerivAt_id u))
      rw [h2.unique h1]
      exact div_ne_zero (mul_ne_zero hB₀.ne' (mt Real.sinh_eq_zero.mp hu))
        (mul_ne_zero two_ne_zero (hR0 _ (hp₀ u)).ne')
  have hdecay (g : (Point × Point) × ℝ → ℂ) (hgs : ContDiffOn ℝ ∞ g O)
      (hg : ∀ q, ρ (R q) = 0 → deriv ρ (R q) = 0 → g q = 0)
      (hz : ∀ᶠ z in 𝓝 p₀, ∀ u, u ∉ Icc (-M) M → g (z, u) = 0) :
      RapidNear p₀ fun z K => ∫ u : ℝ, wave K (R (z, u)) * g (z, u) :=
    exists_real_decay volume (isCompact_Icc (a := -M) (b := M)) hO (fun u _ => hp₀ u) hRo hgs hz
      fun u _ => hcrit g hg u
  have d₁ := hdecay g₁ hg₁ (fun q e1 e2 => by simp [g₁, e2]) (by
    filter_upwards [hnear₁, hfar] with z z1 z2 u hu
    exact (hzero z z1 z2 u hu).1)
  have d₂ := hdecay g₂ hg₂ (fun q e1 e2 => by simp [g₂, e1]) (by
    filter_upwards [hnear₁, hfar] with z z1 z2 u hu
    exact (hzero z z1 z2 u hu).2)
  -- the factor `K` is absorbed by one more power
  have d₃ : RapidNear p₀ fun z K => (K : ℂ) * ∫ u : ℝ, wave K (R (z, u)) * g₂ (z, u) := by
    obtain ⟨U, hU, h⟩ := d₂
    refine ⟨U, hU, fun N => ?_⟩
    obtain ⟨C, hC, h'⟩ := h (N + 1)
    refine ⟨C, hC, fun p hp K hK => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK.le]
    refine (mul_le_mul_of_nonneg_left (h' p hp K hK) hK.le).trans_eq ?_
    rw [pow_succ]
    field_simp
  obtain ⟨U, hU, hUN⟩ := d₁.add d₃
  -- the exact formula for the kernel
  have hreg : ∀ᶠ z in 𝓝 p₀, z.1 ∈ wedgeSet β ∧ z.2 ∈ wedgeSet β ∧
      (∀ u : ℝ, (z, u) ∈ O) := by
    have o : IsOpen (wedgeSet β) := LocalModel.isOpen_wedgeSet hβ.1 hβ.2.le
    have cx : ∀ᶠ z in 𝓝 p₀, z.1 ∈ wedgeSet β :=
      continuous_fst.continuousAt.preimage_mem_nhds (o.mem_nhds hx)
    have cy : ∀ᶠ z in 𝓝 p₀, z.2 ∈ wedgeSet β :=
      continuous_snd.continuousAt.preimage_mem_nhds (o.mem_nhds hy)
    have sx : ∀ᶠ z : Point × Point in 𝓝 p₀, planePart z.1 ∈ Complex.slitPlane :=
      (hplane.comp continuous_fst).continuousAt.preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds hsx)
    have sy : ∀ᶠ z : Point × Point in 𝓝 p₀, planePart z.2 ∈ Complex.slitPlane :=
      (hplane.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds hsy)
    filter_upwards [cx, cy, sx, sy] with z z1 z2 z3 z4
    exact ⟨z1, z2, fun u => ⟨z3, z4⟩⟩
  refine ⟨_, inter_mem hU (hreg.and (hnear₁.and (hfar.and hsmall))), fun N => ?_⟩
  obtain ⟨C, hC, hCb⟩ := hUN N
  refine ⟨C, hC, fun z hz' r1 r2 K hK => ?_⟩
  obtain ⟨hzU, hz, hz1, hz2, hz3⟩ := hz'
  refine le_of_eq_of_le (congrArg norm ?_) (hCb z hzU K hK)
  obtain ⟨zx, zy, zO⟩ := hz
  have n1 : 0 < ‖planePart z.1‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (zO 0).1)
  have n2 : 0 < ‖planePart z.2‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (zO 0).2)
  have hts := tsupport_timeTest_subset ρ K
  have hφc : HasCompactSupport (timeTest ρ K) :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hts
  have hpos : tsupport (timeTest ρ K) ⊆ Ioi (0 : ℝ) := fun t ht => by
    have h := mem_Ioi.mp (hs (hts ht))
    exact mem_Ioi.mpr (lt_of_le_of_lt (Real.sqrt_nonneg _) (hL.trans h))
  -- the regularity constant
  have hcos (w : ℝ) (hw : RegularAzimuth ν w) : 0 < 1 - Real.cos (ν * (Real.pi + w)) ∧
      0 < 1 - Real.cos (ν * (Real.pi - w)) := hw.one_sub_cos_pos
  have hy4 : ∀ y ∈ ({Real.pi + s z, Real.pi - s z, Real.pi + s' z, Real.pi - s' z} : Set ℝ),
      0 < 1 - Real.cos (ν * y) := by
    have key (w : ℝ) (hw : (w, ((0 : ℝ) : ℂ)) ∈ hyperDomain ν) :
        0 < 1 - Real.cos (ν * (Real.pi + w)) ∧ 0 < 1 - Real.cos (ν * (Real.pi - w)) := by
      obtain ⟨k1, k2⟩ := hw
      simp only [Complex.ofReal_zero, mul_zero, Complex.cosh_zero] at k1 k2
      have k (t : ℝ) (ht : (1 : ℂ) - (Real.cos t : ℂ) ≠ 0) : 0 < 1 - Real.cos t := by
        refine lt_of_le_of_ne (by linarith [Real.cos_le_one t]) fun h => ht ?_
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← h, Complex.ofReal_zero]
      exact ⟨k _ k1, k _ k2⟩
    intro y hy
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact (key _ (r1.mem_hyperDomain 0)).1
    · exact (key _ (r1.mem_hyperDomain 0)).2
    · exact (key _ (r2.mem_hyperDomain 0)).1
    · exact (key _ (r2.mem_hyperDomain 0)).2
  let c : ℝ := min (min (1 - Real.cos (ν * (Real.pi + s z))) (1 - Real.cos (ν * (Real.pi - s z))))
    (min (1 - Real.cos (ν * (Real.pi + s' z))) (1 - Real.cos (ν * (Real.pi - s' z))))
  have hc0 : 0 < c := lt_min (lt_min (hy4 _ (by simp)) (hy4 _ (by simp)))
    (lt_min (hy4 _ (by simp)) (hy4 _ (by simp)))
  have hfront := wedge_front_exact hβ (contDiff_timeTest hρ K) hφc hpos zx zy n1 n2
    (s := s z) (s' := s' z) (A := A z) (B := B z) rfl rfl rfl rfl hc0
    (fun p hp hne => by
      refine absurd (rayKernel_eq_zero fun h => ?_) hne
      have h3 : Real.sqrt (A z - B z * Real.cos p) ≤ Real.sqrt (A z + B z) := by
        refine Real.sqrt_le_sqrt ?_
        have h4 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos p)
          (show 0 ≤ B z by positivity)
        linarith
      exact hρ0 _ (h3.trans hz1.le) (hts h))
    (fun y hy => by
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _))
  change spectralKernel β (cosineTransform (timeTest ρ K)) z.1 z.2 = _
  rw [spectralKernel, hfront]
  have hcut : ∫ u in Ioi (0 : ℝ), 2 * ((hyperKernel ν (s z) u - hyperKernel ν (s' z) u) *
      rayKernel (timeTest ρ K) (Real.sqrt (A z + B z * Real.cosh u))) =
      ∫ u in Ioi (0 : ℝ), 2 * (H (z, u) * rayKernel (timeTest ρ K) (R (z, u))) := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    rcases le_or_gt u₀ |u| with hu | hu
    · simp only [H, R, hχ1 u hu, Complex.ofReal_one, one_mul]
    · have h0 : rayKernel (timeTest ρ K) (R (z, u)) = 0 :=
        rayKernel_eq_zero fun h => hρ0 _ (hz3 u hu.le).le (hts h)
      change 2 * (_ * rayKernel (timeTest ρ K) (R (z, u))) = 2 * (_ * rayKernel _ (R (z, u)))
      simp [h0]
  refine hcut.trans ?_
  -- the integral over positive angles is half of the integral over the line
  let F : ℝ → ℂ := fun u => H (z, u) * rayKernel (timeTest ρ K) (R (z, u))
  have heven (u : ℝ) : F (-u) = F u := by
    simp only [F, H, R, Real.cosh_neg, Complex.ofReal_neg, hyperKernel_neg, hχeven]
  have hpt (u : ℝ) : F u = wave K (R (z, u)) * g₁ (z, u) +
      (K : ℂ) * (wave K (R (z, u)) * g₂ (z, u)) := by
    have hd : deriv (timeTest ρ K) (R (z, u)) =
        ((deriv ρ (R (z, u)) : ℝ) : ℂ) * wave K (R (z, u)) +
          ((ρ (R (z, u)) : ℝ) : ℂ) * (Complex.I * K * wave K (R (z, u))) := by
      have h1 : HasDerivAt (fun t : ℝ => (ρ t : ℂ)) ((deriv ρ (R (z, u)) : ℝ) : ℂ) (R (z, u)) :=
        ((hρ.differentiable (by simp)) _).hasDerivAt.ofReal_comp
      have h2 : HasDerivAt (fun t : ℝ => wave K t) (Complex.I * K * wave K (R (z, u)))
          (R (z, u)) := by
        have h3 : HasDerivAt (fun t : ℝ => Complex.I * ((K * t : ℝ) : ℂ)) (Complex.I * K)
            (R (z, u)) := by
          have h4 := ((hasDerivAt_id (R (z, u))).const_mul K).ofReal_comp.const_mul Complex.I
          simpa using h4
        have h5 := h3.cexp
        rw [mul_comm] at h5
        exact h5
      exact (h1.mul h2).deriv
    simp only [F, g₁, g₂, rayKernel, hd]
    ring
  have hint (g : (Point × Point) × ℝ → ℂ) (hgs : ContDiffOn ℝ ∞ g O)
      (hg0 : ∀ u, u ∉ Icc (-M) M → g (z, u) = 0) :
      Integrable fun u => wave K (R (z, u)) * g (z, u) := by
    have hc1 : Continuous fun u => R (z, u) := continuous_iff_continuousAt.mpr fun u =>
      (hsm _ (zO u)).1.continuousAt.comp (f := fun u => (z, u)) (by fun_prop)
    have hc2 : Continuous fun u => g (z, u) := continuous_iff_continuousAt.mpr fun u =>
      ((hgs.contDiffAt (hO.mem_nhds (zO u))).continuousAt).comp (f := fun u => (z, u))
        (by fun_prop)
    have hcw : Continuous fun u => wave K (R (z, u)) := by
      unfold wave
      fun_prop
    refine (hcw.mul hc2).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_Icc (a := -M) (b := M)) fun u hu => ?_
    simp [hg0 u hu]
  have i₁ := hint g₁ hg₁ fun u hu => (hzero z hz1 hz2 u hu).1
  have i₂ := hint g₂ hg₂ fun u hu => (hzero z hz1 hz2 u hu).2
  have hFi : Integrable F := by
    refine (i₁.add (i₂.const_mul (K : ℂ))).congr (ae_of_all _ fun u => ?_)
    simp only [Pi.add_apply, hpt]
  have hsplit : ∫ u in Ioi (0 : ℝ), 2 * F u = ∫ u : ℝ, F u := by
    have h : ∫ u in Iic (0 : ℝ), F u = ∫ u in Ioi (0 : ℝ), F u := by
      have h := integral_comp_neg_Iic (0 : ℝ) F
      simp only [heven, neg_zero] at h
      exact h
    rw [integral_const_mul, ← integral_add_compl measurableSet_Iic hFi, compl_Iic, h]
    ring
  refine hsplit.trans ?_
  simp only [hpt]
  rw [integral_add i₁ (i₂.const_mul _), integral_const_mul]

/-- `tested_reduction` when the expansion of the kernel holds almost everywhere. -/
theorem tested_reduction_ae {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) {S : ℝ} {x₀ y₀ : Point} (hS : wedgePairs β S ∈ 𝓝 (x₀, y₀))
    {T : ℝ → Point → Point → ℂ} (hT : ∀ K, Continuous fun z : Point × Point => T K z.1 z.2)
    (hmain : ∃ U ∈ 𝓝 (x₀, y₀), ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z : Point × Point, z ∈ U →
      ∀ K : ℝ, 0 < K →
        ‖spectralKernel β (cosineTransform (timeTest ρ K)) z.1 z.2 - T K z.1 z.2‖ ≤ C / K ^ N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ᶠ k : ℝ in atTop,
      ∀ W : Point × Point → ℂ, ContDiff ℝ ∞ W →
        tsupport W ⊆ Metric.ball x₀ δ ×ˢ Metric.ball y₀ δ →
          ‖testedWave ((WaveModel.wedge β).modes (AffineIsometryEquiv.refl ℝ Point)) ρ W k -
            ∫ z, T k z.1 z.2 * W z‖ ≤ C / k ^ N * ∫ z, ‖W z‖ := by
  obtain ⟨U, hU, hUN⟩ := hmain
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hS)
  have hprod : Metric.ball x₀ δ ×ˢ Metric.ball y₀ δ ⊆ U ∩ wedgePairs β S := by
    rw [ball_prod_same]
    exact hball
  refine ⟨δ, hδ, fun N => ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := hUN N
  obtain ⟨C₂, hC₂, h2⟩ := exists_halfwave_bound hβ hρ hc S N
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk W hW hWs
  have hWc : HasCompactSupport W := by
    refine HasCompactSupport.intro
      ((isCompact_closedBall x₀ δ).prod (isCompact_closedBall y₀ δ)) fun z hz => ?_
    refine image_eq_zero_of_notMem_tsupport fun h => hz ?_
    exact prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall (hWs h)
  obtain ⟨i1, e1⟩ := testedWave_eq hβ hρ hc hW.continuous hWc
    (hWs.trans (hprod.trans inter_subset_right)) k
  have i2 : Integrable fun z : Point × Point => T k z.1 z.2 * W z :=
    ((hT k).mul hW.continuous).integrable_of_hasCompactSupport hWc.mul_left
  have i3 : Integrable W := hW.continuous.integrable_of_hasCompactSupport hWc
  rw [e1, ← integral_sub i1 i2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (i3.norm.const_mul _) ((h1.mono fun z hz => hz).mono
    fun z h1z => ?_)
  rw [← sub_mul, norm_mul]
  by_cases hz : z ∈ tsupport W
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    obtain ⟨u1, u2⟩ := hprod (hWs hz)
    have b1 := h1z u1 k hk
    have b2 := h2 k hk z u2
    rw [add_div, ← sub_add_sub_cancel _ (spectralKernel β (cosineTransform (timeTest ρ k)) z.1 z.2)]
    exact (norm_add_le _ _).trans ((add_le_add b2 b1).trans_eq (add_comm _ _))
  · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero, mul_zero, mul_zero]

/-- The pairs of points whose azimuths satisfy a linear relation form a null set. -/
private theorem ae_arg_ne (ε c : ℝ) : ∀ᵐ z : Point × Point,
    Complex.arg (planePart z.1) + ε * Complex.arg (planePart z.2) ≠ c := by
  have hm : Measurable fun x : Point => Complex.arg (planePart x) := by
    refine Complex.measurable_arg.comp ?_
    refine Continuous.measurable ?_
    unfold planePart
    fun_prop
  have hs : MeasurableSet {z : Point × Point |
      Complex.arg (planePart z.1) + ε * Complex.arg (planePart z.2) = c} :=
    measurableSet_eq_fun ((hm.comp measurable_fst).add
      ((hm.comp measurable_snd).const_mul ε)) measurable_const
  have hline (t : ℝ) : volume {x : Point | Complex.arg (planePart x) = t} = 0 := by
    let f : Point →ₗ[ℝ] ℝ :=
      Real.sin t • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0 : Point →L[ℝ] ℝ).toLinearMap -
        Real.cos t • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 1 : Point →L[ℝ] ℝ).toLinearMap
    have hf (x : Point) : f x = Real.sin t * x 0 - Real.cos t * x 1 := rfl
    have h1 : LinearMap.ker f ≠ ⊤ := by
      intro h
      have h2 : (!₂[Real.sin t, -Real.cos t, 0] : Point) ∈ LinearMap.ker f := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, hf] at h2
      simp at h2
      nlinarith [Real.sin_sq_add_cos_sq t]
    refine measure_mono_null (fun x hx => ?_) (Measure.addHaar_submodule volume _ h1)
    rw [SetLike.mem_coe, LinearMap.mem_ker, hf]
    have hx' : Complex.arg (planePart x) = t := hx
    have h3 := Complex.norm_mul_cos_arg (planePart x)
    have h4 := Complex.norm_mul_sin_arg (planePart x)
    rw [hx'] at h3 h4
    have h5 : (planePart x).re = x 0 := by simp [planePart]
    have h6 : (planePart x).im = x 1 := by simp [planePart]
    rw [h5] at h3
    rw [h6] at h4
    rw [← h3, ← h4]
    ring
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hs]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y => ?_)
  refine measure_mono_null (fun x hx => ?_) (hline (c - ε * Complex.arg (planePart y)))
  have hx' : Complex.arg (planePart x) + ε * Complex.arg (planePart y) = c := hx
  exact eq_sub_of_add_eq hx'

theorem ae_regularAzimuth {ν : ℝ} (hν : ν ≠ 0) (ε : ℝ) : ∀ᵐ z : Point × Point,
    RegularAzimuth ν (Complex.arg (planePart z.1) + ε * Complex.arg (planePart z.2)) := by
  have h : ∀ᵐ z : Point × Point, ∀ m : ℤ,
      Complex.arg (planePart z.1) + ε * Complex.arg (planePart z.2) ≠
          (2 * m * Real.pi + Real.pi * ν) / ν ∧
        Complex.arg (planePart z.1) + ε * Complex.arg (planePart z.2) ≠
          (2 * m * Real.pi - Real.pi * ν) / ν :=
    ae_all_iff.mpr fun m => (ae_arg_ne ε _).and (ae_arg_ne ε _)
  filter_upwards [h] with z hz hcos
  obtain ⟨m, hm | hm⟩ := Real.cos_eq_cos_iff.mp hcos.symm
  · exact (hz m).1 (by rw [eq_div_iff hν, mul_comm]; exact hm)
  · exact (hz m).2 (by rw [eq_div_iff hν, mul_comm]; exact hm)

end HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.RowEvaluation

open Rigidity

/-- **The direct front is silent at every azimuth**, for time windows which start after the
distance through the edge. -/
theorem exists_capDirectSilent_of_window {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {ψ φ r r' : ℝ}
    (hψ : ψ ∈ Ioo 0 β) (hφ : φ ∈ Ioo 0 β) (hr : 0 < r) (hr' : 0 < r') {x₀ y₀ : Point}
    (hx : planePart x₀ = (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))
    (hy : planePart y₀ = (r' : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
    {L₀ : ℝ} (hL : Real.sqrt ((r + r') ^ 2 + (x₀ 2 - y₀ 2) ^ 2) < L₀)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hs : tsupport ρ ⊆ Ioi L₀) :
    ∃ δ : ℝ, 0 < δ ∧ CapDirectSilent β (fun t => (ρ t : ℂ)) x₀ y₀ δ := by
  obtain ⟨nx, wx, sx⟩ := WedgeFrontKernel.polar_point hβ hr hψ hx
  obtain ⟨ny, wy, sy⟩ := WedgeFrontKernel.polar_point hβ hr' hφ hy
  have harg {x : Point} {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioo 0 β)
      (h : planePart x = (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
      ‖planePart x‖ = s ∧ Complex.arg (planePart x) = t := by
    constructor
    · rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs.le]
    · rw [h, Complex.exp_mul_I]
      exact Complex.arg_mul_cos_add_sin_mul_I hs
        ⟨by linarith [ht.1, Real.pi_pos], (ht.2.trans hβ.2).le⟩
  obtain ⟨ex1, ex2⟩ := harg hr hψ hx
  obtain ⟨ey1, ey2⟩ := harg hr' hφ hy
  have hν : Real.pi / β ≠ 0 := (div_pos Real.pi_pos hβ.1).ne'
  obtain ⟨U, hU, hUN⟩ := WedgeFrontKernel.rapid_cosine_after_regular hβ wx wy sx sy
    (by rwa [ex1, ey1]) hρ hc hs
  obtain ⟨δ, hδ, h⟩ := WedgeFrontKernel.tested_reduction_ae hβ hρ hc
    (WedgeFrontKernel.wedgePairs_mem_nhds hβ wx wy nx ny) (T := fun _ _ _ => 0)
    (fun _ => continuous_const) ⟨U, hU, fun N => by
      obtain ⟨C, hC, hb⟩ := hUN N
      refine ⟨C, hC, ?_⟩
      filter_upwards [WedgeFrontKernel.ae_regularAzimuth hν (-1),
        WedgeFrontKernel.ae_regularAzimuth hν 1] with z h1 h2 hz K hK
      rw [neg_one_mul, ← sub_eq_add_neg] at h1
      rw [one_mul] at h2
      rw [sub_zero]
      exact hb z hz h1 h2 K hK⟩
  refine ⟨δ, hδ, fun N => ?_⟩
  obtain ⟨C, hC⟩ := h N
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.mp hC
  refine ⟨|C|, max l₀ 1, abs_nonneg C, fun l hl W hW hsW => ?_⟩
  have hl1 : 1 ≤ l := (le_max_right _ _).trans hl
  have h3 := hl₀ l ((le_max_left _ _).trans hl) W hW hsW
  have h4 (q : ℝ) : ∫ t : ℝ, (ρ t : ℂ) * Complex.exp (Complex.I * (((l - q) * t : ℝ) : ℂ)) =
      timeTest (fun t => (ρ t : ℂ)) l q := by
    simp only [timeTest, wave, one_mul]
  simp only [testedWave, h4] at h3
  exact h3.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self C)
    (pow_nonneg (by linarith) N)) (integral_nonneg fun z => norm_nonneg _))

end HearingTetrahedra.Wave.RowEvaluation
