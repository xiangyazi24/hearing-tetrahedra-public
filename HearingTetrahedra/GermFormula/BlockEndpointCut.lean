import HearingTetrahedra.GermFormula.BlockCutoffLimit
import HearingTetrahedra.GermFormula.BlockCellRecentring
import HearingTetrahedra.GermFormula.BlockPlanarSublinear

/-!
# Physical endpoint cutoff on a common two-sided path

A fixed pair of paths works simultaneously for all thresholds and every
sequence of interior cut fractions. This avoids passing to distributions
of independent endpoints at each horizon.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open MeasureTheory Set Filter Real BridgeLaw
open scoped RealInnerProductSpace Topology

private theorem left_sample (D : PlanarBlock) (w : TwoPaths BlockPlane) (j : ℕ) :
    cutSample D j w (endpointTime j 0) = motion (j:ℝ) w.1 - (j:ℝ) • D.q := by
  cases j with
  | zero => simp [cutSample,endpointTime,value]
  | succ j =>
    have ht : (0:ℚ)<(j+1:ℕ) := by positivity
    simp [cutSample,endpointTime,value,sub_eq_add_neg]
    try split_ifs with h
    · try rw [show (-1 + -(j:ℝ)) = -((j:ℝ)+1) by ring,neg_smul]
    · exact (h (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg j))).elim

private theorem right_sample (D : PlanarBlock) (w : TwoPaths BlockPlane) (j k : ℕ) :
    cutSample D j w (endpointTime j (j+k)) = motion (k:ℝ) w.2 - (k:ℝ) • D.h := by
  have ht : (0:ℚ)≤(k:ℕ) := by positivity
  have hs : (((j+k:ℕ):ℚ)-j)=k := by push_cast; ring
  simp [cutSample,endpointTime,value,not_lt.mpr ht,sub_eq_add_neg]

private theorem scaled_endpoint (w : BridgeSpace BlockPlane) (u v : BlockPlane)
    (h : Tendsto (fun n:ℕ => (n:ℝ)⁻¹ • motion (n:ℝ) w) atTop (𝓝 0))
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {τ : ℝ}
    (hτ : Tendsto (fun n:ℕ => (k n:ℝ)/n) atTop (𝓝 τ)) :
    Tendsto (fun n:ℕ => (n:ℝ)⁻¹ • (u-(motion (k n:ℝ) w - (k n:ℝ) • v)))
      atTop (𝓝 (τ • v)) := by
  have hi : Tendsto (fun n:ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 := (hi.smul_const u).sub (hτ.smul (h.comp hk))
  have h2 := h1.add (hτ.smul_const v)
  simp only [zero_smul,smul_zero,sub_zero,zero_add,Function.comp_def] at h2
  refine h2.congr' ?_
  filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hkn
  have hk' : (k n:ℝ) ≠ 0 := by exact_mod_cast (by omega : k n ≠ 0)
  have hr : (k n:ℝ)/n*(k n:ℝ)⁻¹ = (n:ℝ)⁻¹ := by
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hk',one_mul]
  rw [smul_sub,smul_sub,smul_smul,smul_smul,hr,
    show (n:ℝ)⁻¹*(k n:ℝ)=(k n:ℝ)/n by rw [div_eq_mul_inv,mul_comm]]
  abel

/-- Almost surely, at each fixed macroscopic cut fraction strictly inside
(0,1) and different from the two optical boundaries, the endpoint
test tends to precisely the central half of the time interval. -/
theorem twoPath_endpoint_cut (D : PlanarBlock) (U : OpticalWindows D) :
    ∀ᵐ w ∂twoPathLaw BlockPlane, ∀ (u : BlockPlane) {j k : ℕ → ℕ},
      (∀ n, j n + k n = n) → Tendsto j atTop atTop → Tendsto k atTop atTop →
      ∀ {τ : ℝ}, 0<τ → τ<1 → τ≠1/4 → τ≠3/4 →
      Tendsto (fun n:ℕ => (j n:ℝ)/n) atTop (𝓝 τ) →
      ∀ᶠ n in atTop, crossingCut D U n
        (u-cutSample D (j n) w (endpointTime (j n) 0))
        (u-cutSample D (j n) w (endpointTime (j n) n)) ↔ τ∈Ioo (1/4) (3/4) := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ:=bridgeProb BlockPlane) (ν:=bridgeProb BlockPlane)).ae
    planar_integer_sublinear
  have h2 := (Measure.quasiMeasurePreserving_snd (μ:=bridgeProb BlockPlane) (ν:=bridgeProb BlockPlane)).ae
    planar_integer_sublinear
  filter_upwards [h1,h2] with w hw1 hw2
  intro u j k hsum hj hk τ hτ hτ' h₁ h₂ hfrac
  have hkr : Tendsto (fun n:ℕ => (k n:ℝ)/n) atTop (𝓝 (1-τ)) := by
    refine (tendsto_const_nhds.sub hfrac).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
    have hz : (j n:ℝ)+(k n:ℝ)=n := by exact_mod_cast hsum n
    field_simp
    linarith
  apply cutoff_limit D U hτ hτ' h₁ h₂ (eventually_ge_atTop 1)
  · simpa [left_sample] using scaled_endpoint w.1 u D.q hw1 hj hfrac
  · have h_id (n:ℕ) : cutSample D (j n) w (endpointTime (j n) n) =
        motion (k n:ℝ) w.2-(k n:ℝ) • D.h := by
      simpa only [hsum n] using right_sample D w (j n) (k n)
    simpa only [h_id] using scaled_endpoint w.2 u D.h hw2 hk hkr
end HearingTetrahedra.GermFormula.BlockAmplitude
