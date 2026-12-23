import HearingTetrahedra.Wave.WedgeFrontKernel.FrontKernelTheorem
import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkCap

/-!
# The direct front of a wedge is silent after the edge front

The direct ray and the face images arrive no later than the ray through the edge. A time window
strictly after that distance sees only the tail of the diffracted wave, which is an integral
over the hyperbolic paths. Its phase is stationary only at the straight broken line, where the
window vanishes, so the tail is rapidly decreasing. With the reflected wedge front this gives
the front of a gap of the wedge cut by a plane.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The cosine kernel of a wedge decays rapidly, near a pair of points with regular azimuths,
for time windows which start after the distance through the edge. -/
theorem rapidNear_cosine_after {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {x₀ y₀ : Point}
    (hx : x₀ ∈ wedgeSet β) (hy : y₀ ∈ wedgeSet β) (hsx : planePart x₀ ∈ Complex.slitPlane)
    (hsy : planePart y₀ ∈ Complex.slitPlane)
    (h1 : RegularAzimuth (Real.pi / β)
      (Complex.arg (planePart x₀) - Complex.arg (planePart y₀)))
    (h2 : RegularAzimuth (Real.pi / β)
      (Complex.arg (planePart x₀) + Complex.arg (planePart y₀)))
    {L₀ : ℝ} (hL : Real.sqrt ((‖planePart x₀‖ + ‖planePart y₀‖) ^ 2 + (x₀ 2 - y₀ 2) ^ 2) < L₀)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hs : tsupport ρ ⊆ Ioi L₀) :
    RapidNear (x₀, y₀) fun z K =>
      spectralKernel β (cosineTransform (timeTest ρ K)) z.1 z.2 := by
  set ν := Real.pi / β with hν
  let s : Point × Point → ℝ := fun z =>
    Complex.arg (planePart z.1) - Complex.arg (planePart z.2)
  let s' : Point × Point → ℝ := fun z =>
    Complex.arg (planePart z.1) + Complex.arg (planePart z.2)
  let A : Point × Point → ℝ := fun z =>
    ‖planePart z.1‖ ^ 2 + ‖planePart z.2‖ ^ 2 + (z.1 2 - z.2 2) ^ 2
  let B : Point × Point → ℝ := fun z => 2 * (‖planePart z.1‖ * ‖planePart z.2‖)
  let R : (Point × Point) × ℝ → ℝ := fun q => Real.sqrt (A q.1 + B q.1 * Real.cosh q.2)
  let H : (Point × Point) × ℝ → ℂ := fun q =>
    hyperKernel ν (s q.1) q.2 - hyperKernel ν (s' q.1) q.2
  let g₁ : (Point × Point) × ℝ → ℂ := fun q => H q * (-((deriv ρ (R q) : ℝ) : ℂ) / (2 * Real.pi * R q))
  let g₂ : (Point × Point) × ℝ → ℂ := fun q =>
    H q * (-(Complex.I * ((ρ (R q) : ℝ) : ℂ)) / (2 * Real.pi * R q))
  let p₀ : Point × Point := (x₀, y₀)
  let O : Set ((Point × Point) × ℝ) :=
    {q | planePart q.1.1 ∈ Complex.slitPlane ∧ planePart q.1.2 ∈ Complex.slitPlane ∧
      (s q.1, (q.2 : ℂ)) ∈ hyperDomain ν ∧ (s' q.1, (q.2 : ℂ)) ∈ hyperDomain ν}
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
  have hO : IsOpen O := by
    have hopen : IsOpen {q : (Point × Point) × ℝ |
        planePart q.1.1 ∈ Complex.slitPlane ∧ planePart q.1.2 ∈ Complex.slitPlane} :=
      (Complex.isOpen_slitPlane.preimage (hplane.comp (continuous_fst.comp continuous_fst))).inter
        (Complex.isOpen_slitPlane.preimage (hplane.comp (continuous_snd.comp continuous_fst)))
    refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
    obtain ⟨q1, q2, q3, q4⟩ := hq
    have a1 : ContinuousAt (fun q : (Point × Point) × ℝ => Complex.arg (planePart q.1.1)) q :=
      (Complex.continuousAt_arg q1).comp (f := fun w : (Point × Point) × ℝ => planePart w.1.1)
        (hplane.comp (continuous_fst.comp continuous_fst)).continuousAt
    have a2 : ContinuousAt (fun q : (Point × Point) × ℝ => Complex.arg (planePart q.1.2)) q :=
      (Complex.continuousAt_arg q2).comp (f := fun w : (Point × Point) × ℝ => planePart w.1.2)
        (hplane.comp (continuous_snd.comp continuous_fst)).continuousAt
    have hu : ContinuousAt (fun q : (Point × Point) × ℝ => (q.2 : ℂ)) q :=
      (Complex.continuous_ofReal.comp continuous_snd).continuousAt
    have b1 := ((a1.sub a2).prodMk hu).preimage_mem_nhds ((isOpen_hyperDomain ν).mem_nhds q3)
    have b2 := ((a1.add a2).prodMk hu).preimage_mem_nhds ((isOpen_hyperDomain ν).mem_nhds q4)
    filter_upwards [hopen.mem_nhds (And.intro q1 q2), b1, b2] with w w1 w2 w3
    exact ⟨w1.1, w1.2, w2, w3⟩
  have hp₀ (u : ℝ) : (p₀, u) ∈ O :=
    ⟨hsx, hsy, h1.mem_hyperDomain u, h2.mem_hyperDomain u⟩
  -- smoothness of the phase and of the amplitudes
  have hRsq (q : (Point × Point) × ℝ) (hq : q ∈ O) : 0 < A q.1 + B q.1 * Real.cosh q.2 := by
    have n1 : 0 < ‖planePart q.1.1‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hq.1)
    have n2 : 0 < ‖planePart q.1.2‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hq.2.1)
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
    have n2 := c2.norm ℝ (Complex.slitPlane_ne_zero hq.2.1)
    have harg (z : ℂ) (hz : z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg z := by
      have h : Complex.arg = fun w => (Complex.log w).im := funext fun w => (Complex.log_im w).symm
      rw [h]
      exact Complex.imCLM.contDiff.contDiffAt.comp z ((Complex.contDiffAt_log hz).restrict_scalars ℝ)
    have a1 := (harg _ hq.1).comp q c1
    have a2 := (harg _ hq.2.1).comp q c2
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
    · have k (w : (Point × Point) × ℝ → ℝ) (hw : ContDiffAt ℝ ∞ w q)
          (hd : (w q, (q.2 : ℂ)) ∈ hyperDomain ν) :
          ContDiffAt ℝ ∞ (fun q => hyperKernel ν (w q) q.2) q :=
        ((contDiffOn_hyperKernel ν).contDiffAt ((isOpen_hyperDomain ν).mem_nhds hd)).comp q
          (f := fun q => (w q, (q.2 : ℂ))) (hw.prodMk hu)
      exact (k (fun q => s q.1) (a1.sub a2) hq.2.2.1).sub
        (k (fun q => s' q.1) (a1.add a2) hq.2.2.2)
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
  refine (d₁.add d₃).congr ?_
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
    have az1 : ContinuousAt (fun z : Point × Point => Complex.arg (planePart z.1)) p₀ :=
      (Complex.continuousAt_arg hsx).comp (x := p₀) (f := fun w : Point × Point => planePart w.1)
        (hplane.comp continuous_fst).continuousAt
    have az2 : ContinuousAt (fun z : Point × Point => Complex.arg (planePart z.2)) p₀ :=
      (Complex.continuousAt_arg hsy).comp (x := p₀) (f := fun w : Point × Point => planePart w.2)
        (hplane.comp continuous_snd).continuousAt
    have r1 : ∀ᶠ z in 𝓝 p₀, RegularAzimuth ν (s z) :=
      (az1.sub az2).preimage_mem_nhds ((isOpen_regularAzimuth ν).mem_nhds h1)
    have r2 : ∀ᶠ z in 𝓝 p₀, RegularAzimuth ν (s' z) :=
      (az1.add az2).preimage_mem_nhds ((isOpen_regularAzimuth ν).mem_nhds h2)
    filter_upwards [cx, cy, sx, sy, r1, r2] with z z1 z2 z3 z4 z5 z6
    exact ⟨z1, z2, fun u => ⟨z3, z4, z5.mem_hyperDomain u, z6.mem_hyperDomain u⟩⟩
  filter_upwards [hreg, hnear₁, hfar] with z hz hz1 hz2 K hK
  obtain ⟨zx, zy, zO⟩ := hz
  have n1 : 0 < ‖planePart z.1‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (zO 0).1)
  have n2 : 0 < ‖planePart z.2‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (zO 0).2.1)
  have hts := tsupport_timeTest_subset ρ K
  have hφc : HasCompactSupport (timeTest ρ K) :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hts
  have hpos : tsupport (timeTest ρ K) ⊆ Ioi (0 : ℝ) := fun t ht => by
    have h := mem_Ioi.mp (hs (hts ht))
    exact mem_Ioi.mpr (lt_of_le_of_lt (Real.sqrt_nonneg _) (hL.trans h))
  -- the regularity constant
  have hcos (w : ℝ) (hw : RegularAzimuth ν w) : 0 < 1 - Real.cos (ν * (Real.pi + w)) ∧
      0 < 1 - Real.cos (ν * (Real.pi - w)) := hw.one_sub_cos_pos
  have rz1 : RegularAzimuth ν (s z) ∨ True := Or.inr trivial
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
    · exact (key _ (zO 0).2.2.1).1
    · exact (key _ (zO 0).2.2.1).2
    · exact (key _ (zO 0).2.2.2).1
    · exact (key _ (zO 0).2.2.2).2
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
  -- the integral over positive angles is half of the integral over the line
  let F : ℝ → ℂ := fun u => H (z, u) * rayKernel (timeTest ρ K) (R (z, u))
  have heven (u : ℝ) : F (-u) = F u := by
    simp only [F, H, R, Real.cosh_neg, Complex.ofReal_neg, hyperKernel_neg]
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

end HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.RowEvaluation

open Rigidity

/-- A front on a neighbourhood holds on every smaller one. -/
theorem HasFront.mono {F : GapModes} {κ : ℝ → ℂ} {K : ℝ → Point × Point → ℂ} {y₀ z₀ : Point}
    {δ δ' : ℝ} (h : HasFront F κ K y₀ z₀ δ) (hδ : δ' ≤ δ) : HasFront F κ K y₀ z₀ δ' := by
  intro N
  obtain ⟨C, l₀, hC, h1⟩ := h N
  exact ⟨C, l₀, hC, fun l hl W hW hs => h1 l hl W hW
    (hs.trans (prod_mono (Metric.ball_subset_ball hδ) (Metric.ball_subset_ball hδ)))⟩

/-- The direct front is silent for time windows which start after the distance through the
edge. -/
theorem exists_capDirectSilent {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {ψ φ r r' : ℝ}
    (hψ : ψ ∈ Ioo 0 β) (hφ : φ ∈ Ioo 0 β)
    (h1 : Real.cos (Real.pi / β * (ψ - φ)) ≠ Real.cos (Real.pi * (Real.pi / β)))
    (h2 : Real.cos (Real.pi / β * (ψ + φ)) ≠ Real.cos (Real.pi * (Real.pi / β)))
    (hr : 0 < r) (hr' : 0 < r') {x₀ y₀ : Point}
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
  have hmain := WedgeFrontKernel.rapidNear_cosine_after hβ wx wy sx sy
    (by rw [ex2, ey2]; exact h1) (by rw [ex2, ey2]; exact h2) (by rwa [ex1, ey1]) hρ hc hs
  obtain ⟨δ, hδ, h⟩ := WedgeFrontKernel.tested_reduction hβ hρ hc
    (WedgeFrontKernel.wedgePairs_mem_nhds hβ wx wy nx ny) (T := fun _ _ _ => 0)
    (fun _ => continuous_const) (hmain.congr (Eventually.of_forall fun _ _ _ => sub_zero _))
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

/-- **The front of a gap of the wedge cut by a plane.** For two points above the cut with
regular azimuths, and time windows near the length of the ray through the edge which is
reflected in the cut, the front of the product model is minus the wedge front at the reflected
end point. -/
theorem exists_hasFront_apexCap (regular : ModelsRegular) {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi)
    {ψ φ r r' : ℝ} (hψ : ψ ∈ Ioo 0 β) (hφ : φ ∈ Ioo 0 β)
    (h1 : Real.cos (Real.pi / β * (ψ - φ)) ≠ Real.cos (Real.pi * (Real.pi / β)))
    (h2 : Real.cos (Real.pi / β * (ψ + φ)) ≠ Real.cos (Real.pi * (Real.pi / β)))
    (hr : 0 < r) (hr' : 0 < r') {x₀ y₀ : Point}
    (hx : planePart x₀ = (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))
    (hy : planePart y₀ = (r' : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
    (hx2 : 0 < x₀ 2) (hy2 : 0 < y₀ 2)
    {ℓ : ℝ} (hℓ : ℓ = Real.sqrt ((r + r') ^ 2 + (x₀ 2 + y₀ 2) ^ 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ → ℝ, WindowCutoff ρ ℓ ε → ∀ b : (Fin 3 → ℝ) → ℝ,
      ContDiff ℝ ∞ b → tsupport b ⊆ Metric.ball ![(x₀ 2 + y₀ 2) / ℓ, 0, 0] ε →
        b =ᶠ[𝓝 ![(x₀ 2 + y₀ 2) / ℓ, 0, 0]] 1 → ∃ δ : ℝ, 0 < δ ∧
          HasFront ((WaveModel.edgeProduct β).modes (AffineIsometryEquiv.refl ℝ Point))
            (fun t => (ρ t : ℂ))
            (fun k z => -frontKernel (Real.pi / β) ψ φ b k z.1 (flipCoord 2 z.2)) x₀ y₀ δ := by
  have hfy : planePart (flipCoord 2 y₀) = (r' : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [← hy]
    simp [planePart, flipCoord_apply]
  have hz : (x₀ 2 - flipCoord 2 y₀ 2) = x₀ 2 + y₀ 2 := by
    simp [flipCoord_apply]
  set D := Real.sqrt ((r + r') ^ 2 + (x₀ 2 - y₀ 2) ^ 2) with hD
  have hDℓ : D < ℓ := by
    rw [hℓ, hD]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    nlinarith [mul_pos hx2 hy2]
  obtain ⟨ε, hε, h⟩ := HearingTetrahedra.Wave.WedgeFrontKernel.wedgeFrontKernel β hβ ψ hψ φ hφ h1 h2 r r' hr hr' x₀ (flipCoord 2 y₀) hx
    hfy ℓ (by rw [hz]; exact hℓ)
  rw [hz] at h
  refine ⟨min ε ((ℓ - D) / 2), lt_min hε (half_pos (sub_pos.mpr hDℓ)),
    fun ρ hw b hb hbt hb1 => ?_⟩
  have hρ : ContDiff ℝ ∞ ρ := contDiff_infty.mpr hw.smooth
  have hsupp : tsupport ρ ⊆ Ioo (ℓ - ε) (ℓ + ε) :=
    hw.support.trans (Ioo_subset_Ioo (by linarith [min_le_left ε ((ℓ - D) / 2)])
      (by linarith [min_le_left ε ((ℓ - D) / 2)]))
  have hw' : WindowCutoff ρ ℓ ε := { hw with support := hsupp }
  obtain ⟨δ₁, hδ₁, f1⟩ := h ρ hw' b hb
    (hbt.trans (Metric.ball_subset_ball (min_le_left _ _))) hb1
  have hlow : tsupport ρ ⊆ Ioi ((D + ℓ) / 2) := fun t ht => by
    have h3 := (hw.support ht).1
    have h4 := min_le_right ε ((ℓ - D) / 2)
    exact mem_Ioi.mpr (by linarith)
  obtain ⟨δ₂, hδ₂, f2⟩ := exists_capDirectSilent hβ hψ hφ h1 h2 hr hr' hx hy
    (L₀ := (D + ℓ) / 2) (by rw [← hD]; linarith) hρ hw.compact hlow
  set δ := min (min δ₁ δ₂) (min (x₀ 2) (y₀ 2)) with hδ
  refine ⟨δ, lt_min (lt_min hδ₁ hδ₂) (lt_min hx2 hy2), ?_⟩
  refine hasFront_edgeProduct (K := fun k z => frontKernel (Real.pi / β) ψ φ b k z.1 z.2)
    (regular (.wedge β) hβ _)
    (Complex.ofRealCLM.contDiff.comp hρ) (hw.compact.comp_left Complex.ofReal_zero)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    (HasFront.mono f2 ((min_le_left _ _).trans (min_le_right _ _))) ?_
  exact HasFront.mono (hasFront_of_frontKernel f1) ((min_le_left _ _).trans (min_le_left _ _))

end HearingTetrahedra.Wave.RowEvaluation
