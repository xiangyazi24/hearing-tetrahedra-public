import HearingTetrahedra.GermFormula.BlockFractionalRecord
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Sublinear escape at the endpoints of recentered windows

Finiteness of rational compensated maxima in all countably many rational
scalings gives a pathwise sublinear estimate. This avoids a separate
continuous-time strong law and does not select independent sample paths
for different truncations.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Set Filter Real MeasureTheory BridgeLaw
open scoped ENNReal Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem block_upper_affine (v : E) (hv : v ≠ 0) :
    ∀ᵐ w ∂bridgeProb E, ∃ C : ℝ, ∀ r : ℚ, 0 ≤ r →
      ⟪motion (r:ℝ) w,v⟫_ℝ ≤ C + ‖v‖^2*(r:ℝ) := by
  have h := fractionalRecord_mean hv (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)
  have hf := ae_lt_top (measurable_fractionalRecord v (1/2)) (h.trans_ne ENNReal.ofReal_ne_top)
  filter_upwards [hf] with w hw
  refine ⟨2*(fractionalRecord v (1/2) w).toReal,?_⟩
  intro r hr
  let x := (1/2)*(⟪motion (r:ℝ) w,v⟫_ℝ-‖v‖^2*(r:ℝ))
  have he : positiveExp x ≤ fractionalRecord v (1/2) w :=
    le_iSup_of_le (⟨r,hr⟩ : Ici (0:ℚ)) le_rfl
  have hp := ENNReal.toReal_mono hw.ne he
  rw [positiveExp,ENNReal.toReal_ofReal (exp_nonneg _)] at hp
  have hlin := Real.add_one_le_exp x
  dsimp [x] at hp hlin
  linarith

/-- For a *single* path all positive rational spatial scales have
simultaneous affine bounds, for all rational elapsed times. -/
theorem projection_affine_envelopes (v : E) :
    ∀ᵐ w ∂bridgeProb E, ∀ e : ℚ, 0 < e → ∃ C : ℝ, ∀ r : ℚ, 0 ≤ r →
      |⟪motion (r:ℝ) w,v⟫_ℝ| ≤ C + (e:ℝ)*‖v‖^2*(r:ℝ) := by
  by_cases hv : v = 0
  · subst v; exact Filter.Eventually.of_forall fun w e _ => ⟨0,by simp⟩
  apply ae_all_iff.mpr
  intro e
  by_cases he : 0 < e
  · have h : 0 < (e:ℝ) := by exact_mod_cast he
    have hu : (e:ℝ) • v ≠ 0 := smul_ne_zero h.ne' hv
    filter_upwards [block_upper_affine ((e:ℝ) • v) hu,
      block_upper_affine (-((e:ℝ) • v)) (neg_ne_zero.mpr hu)] with w hp hm
    rintro _
    obtain ⟨P,hP⟩ := hp
    obtain ⟨M,hM⟩ := hm
    refine ⟨max P M/(e:ℝ),?_⟩
    intro r hr
    have ha := hP r hr
    have hb := hM r hr
    simp only [inner_neg_right,real_inner_smul_right,norm_neg,norm_smul,
      Real.norm_of_nonneg h.le,mul_pow] at ha hb
    apply abs_le.mpr
    constructor
    · have hi := le_max_right P M
      have heq : (max P M/(e:ℝ))*(e:ℝ) = max P M := div_mul_cancel₀ _ h.ne'
      apply (mul_le_mul_iff_of_pos_right h).mp
      nlinarith only [hb,hi,heq]
    · have hi := le_max_left P M
      have heq : (max P M/(e:ℝ))*(e:ℝ) = max P M := div_mul_cancel₀ _ h.ne'
      apply (mul_le_mul_iff_of_pos_right h).mp
      nlinarith only [ha,hi,heq]
  · exact Filter.Eventually.of_forall fun w h => (he h).elim

/-- The projected Wiener sample at integer times divided by time
converges almost surely to zero. -/
theorem projected_integer_sublinear (v : E) :
    ∀ᵐ w ∂bridgeProb E, Tendsto (fun n : ℕ => ⟪motion (n:ℝ) w,v⟫_ℝ / (n:ℝ))
      atTop (𝓝 0) := by
  filter_upwards [projection_affine_envelopes v] with w henv
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hpos : 0 < ε/(2*(‖v‖^2+1)) := by positivity
  obtain ⟨e,he,he'⟩ := exists_rat_btwn hpos
  have heq : 0 < e := by exact_mod_cast he
  obtain ⟨C,hC⟩ := henv e heq
  have hs : (e:ℝ)*‖v‖^2 < ε/2 := by
    have h := (lt_div_iff₀ (show 0 < 2*(‖v‖^2+1) by positivity)).mp he'
    nlinarith only [h,he]
  have ht : Tendsto (fun n:ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_lt_const (half_pos hε),eventually_ge_atTop 1] with n hn hn1
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h := hC (n:ℚ) (by positivity)
  push_cast at h
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hn']
  calc
    |⟪motion (n:ℝ) w,v⟫_ℝ| / (n:ℝ) ≤ (C + (e:ℝ)*‖v‖^2*n) / (n:ℝ) :=
      div_le_div_of_nonneg_right h hn'.le
    _ = C/n + (e:ℝ)*‖v‖^2 := by field_simp
    _ < ε := by linarith

/-- One almost-sure event works for both coordinate projections. -/
theorem planar_integer_sublinear :
    ∀ᵐ w ∂bridgeProb BlockPlane, Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • motion (n:ℝ) w)
      atTop (𝓝 (0:BlockPlane)) := by
  have h : ∀ᵐ w ∂bridgeProb BlockPlane, ∀ i : Fin 2,
      Tendsto (fun n : ℕ => ⟪motion (n:ℝ) w,EuclideanSpace.single i (1:ℝ)⟫_ℝ / (n:ℝ))
        atTop (𝓝 0) := ae_all_iff.mpr fun i => projected_integer_sublinear _
  filter_upwards [h] with w hw
  let u := fun n : ℕ => WithLp.ofLp ((n:ℝ)⁻¹ • motion (n:ℝ) w)
  have hu : Tendsto u atTop (𝓝 (0 : Fin 2 → ℝ)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa [u,EuclideanSpace.inner_single_right,div_eq_mul_inv,mul_comm] using hw i
  exact ((PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.continuous.tendsto 0).comp hu

end HearingTetrahedra.GermFormula.BlockAmplitude
