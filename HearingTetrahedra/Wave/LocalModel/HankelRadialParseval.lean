import HearingTetrahedra.Wave.LocalModel.HankelRadialAnnulus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The radial Parseval identity for the Hankel transform

The identity on compact annuli extends, by cutting off near the origin, to every
continuous function of bounded support on the closed half-line.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace HearingTetrahedra.Wave.LocalModel

open WedgeFront

private theorem integrableOn_ray {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {R : ℝ}
    (hg : Continuous g) (h : ∀ r, R < r → g r = 0) : IntegrableOn g (Ioi (0 : ℝ)) := by
  refine (hg.integrableOn_Icc (a := 0) (b := R)).of_forall_sdiff_eq_zero measurableSet_Ioi ?_
  intro r hr
  exact h r (lt_of_not_ge fun hle => hr.2 ⟨le_of_lt hr.1, hle⟩)

private theorem integral_radial (g : ℝ → ℝ) :
    (∫ r, g r ∂hankelRadialMeasure) = ∫ r in Ioi (0 : ℝ), g r * r := by
  unfold hankelRadialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [ENNReal.toReal_ofReal (le_of_lt (show (0 : ℝ) < r from hr)), smul_eq_mul, mul_comm]

private theorem integrable_radial (g : ℝ → ℝ) :
    Integrable g hankelRadialMeasure ↔ IntegrableOn (fun r => g r * r) (Ioi (0 : ℝ)) := by
  unfold hankelRadialMeasure
  rw [integrable_withDensity_iff (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [ENNReal.toReal_ofReal (le_of_lt (show (0 : ℝ) < r from hr))]

private theorem memLp_radial {u : ℝ → ℂ} (hu : Continuous u) :
    MemLp u 2 hankelRadialMeasure ↔ IntegrableOn (fun r => ‖u r‖ ^ 2 * r) (Ioi (0 : ℝ)) := by
  rw [memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable]
  exact integrable_radial fun r => ‖u r‖ ^ 2

private theorem sq_norm_toLp {u : ℝ → ℂ} (h : MemLp u 2 hankelRadialMeasure) :
    ‖h.toLp u‖ ^ 2 = ∫ r in Ioi (0 : ℝ), ‖u r‖ ^ 2 * r := by
  rw [← integral_radial fun r => ‖u r‖ ^ 2, Lp.norm_toLp,
    h.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
  norm_num

private def originCutoff (n : ℕ) (r : ℝ) : ℝ := min 1 (max 0 (((n : ℝ) + 1) * r - 1))

/-- The radial Parseval identity: for a positive order, the Hankel transform in the
measure `r dr` preserves the squared norm of every function which is continuous on the
closed half-line and has bounded support. The function need not vanish at the origin. -/
theorem hankel_radial_parseval {ν : ℝ} (hν : 0 < ν) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ici (0 : ℝ))) (hsupp : ∃ R : ℝ, ∀ r, R < r → f r = 0) :
    IntegrableOn (fun ρ => ‖∫ r in Ioi (0 : ℝ), (besselJ ν (ρ * r) : ℂ) * f r * (r : ℂ)‖ ^ 2 * ρ)
        (Ioi (0 : ℝ)) ∧
      ∫ ρ in Ioi (0 : ℝ), ‖∫ r in Ioi (0 : ℝ), (besselJ ν (ρ * r) : ℂ) * f r * (r : ℂ)‖ ^ 2 * ρ =
        ∫ r in Ioi (0 : ℝ), ‖f r‖ ^ 2 * r := by
  obtain ⟨R₀, hR₀⟩ := hsupp
  set R := max R₀ 1 with hRdef
  set g : ℝ → ℂ := fun r => f (max r 0) with hgdef
  have hg : Continuous g :=
    hf.comp_continuous (by fun_prop) fun r => le_max_right r 0
  have hgR (r : ℝ) (hr : R < r) : g r = 0 := by
    have h0 : 0 ≤ r := (zero_le_one.trans (le_max_right R₀ 1)).trans hr.le
    simp only [hgdef, max_eq_left h0]
    exact hR₀ r ((le_max_left R₀ 1).trans_lt hr)
  set c : ℕ → ℝ → ℂ := fun n r => (originCutoff n r : ℂ) * g r with hcdef
  have hcut (n : ℕ) : Continuous (originCutoff n) := by
    unfold originCutoff
    fun_prop
  have hc (n : ℕ) : Continuous (c n) := (Complex.continuous_ofReal.comp (hcut n)).mul hg
  have hcR (n : ℕ) (r : ℝ) (hr : R < r) : c n r = 0 := by simp [hcdef, hgR r hr]
  have hcs (n m : ℕ) (hnm : n ≤ m) (r : ℝ) (hr : c n r ≠ 0) :
      r ∈ Icc (1 / ((m : ℝ) + 1)) R := by
    refine ⟨?_, le_of_not_gt fun h => hr (hcR n r h)⟩
    have h1 : 0 < ((n : ℝ) + 1) * r - 1 := by
      refine lt_of_not_ge fun h => hr ?_
      have : originCutoff n r = 0 := by
        unfold originCutoff
        rw [max_eq_left h, min_eq_right zero_le_one]
      simp [hcdef, this]
    have hr0 : 0 < r :=
      pos_of_mul_pos_right (show 0 < ((n : ℝ) + 1) * r by linarith) (by positivity)
    have h2 : ((n : ℝ) + 1) * r ≤ ((m : ℝ) + 1) * r :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hnm 1) hr0.le
    rw [div_le_iff₀ (by positivity), mul_comm]
    linarith
  have hab (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ R := by
    refine le_trans ?_ (le_max_right R₀ 1)
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  have hcle (n : ℕ) (r : ℝ) : ‖c n r‖ ≤ ‖g r‖ := by
    have h0 : 0 ≤ originCutoff n r := le_min zero_le_one (le_max_left _ _)
    simp only [hcdef, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
  have hclim (r : ℝ) (hr : 0 < r) : Tendsto (fun n => c n r) atTop (𝓝 (g r)) := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (2 / r)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h2 : 2 ≤ ((n : ℝ) + 1) * r := by
      rw [← div_le_iff₀ hr]
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have : originCutoff n r = 1 := by
      unfold originCutoff
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    simp [hcdef, this]
  -- the functions in the radial Hilbert space
  have hsq {u : ℝ → ℂ} (hu : Continuous u) (huR : ∀ r, R < r → u r = 0) :
      MemLp u 2 hankelRadialMeasure := by
    refine (memLp_radial hu).2 (integrableOn_ray (R := R)
      ((hu.norm.pow 2).mul continuous_id) fun r hr => ?_)
    simp [huR r hr]
  have hgL := hsq hg hgR
  have hcL (n : ℕ) := hsq (hc n) (hcR n)
  have hF : Tendsto (fun n => (hcL n).toLp (c n)) atTop (𝓝 (hgL.toLp g)) := by
    have hlim : Tendsto (fun n => ∫ r in Ioi (0 : ℝ), ‖c n r - g r‖ ^ 2 * r) atTop
        (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun r => (2 * ‖g r‖) ^ 2 * r)
        (fun n => ?_) ?_ (fun n => ?_) ?_
      · exact (((hc n).sub hg).norm.pow 2 |>.mul continuous_id).aestronglyMeasurable
      · refine integrableOn_ray (R := R)
          (((continuous_const.mul hg.norm).pow 2).mul continuous_id) fun r hr => ?_
        simp [hgR r hr]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have h0 : 0 < r := hr
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) h0.le), two_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (hcle n r) le_rfl)) 2) h0.le
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have h := (((hclim r hr).sub_const (g r)).norm.pow 2).mul_const r
        simpa using h
    rw [integral_zero] at hlim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := hlim.sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr fun n => ?_
    have e := sq_norm_toLp ((hcL n).sub hgL)
    rw [MemLp.toLp_sub] at e
    simp only [Pi.sub_apply] at e
    rw [← e, Real.sqrt_sq (norm_nonneg _)]
  -- the transforms of the cut off functions
  have hann (n : ℕ) := radialHankel_parseval_annulus hν
    (show 0 < 1 / ((n : ℝ) + 1) by positivity) (hab n) (hc n) (hcs n n le_rfl)
  have hHc (n : ℕ) : Continuous (radialHankel ν (c n)) :=
    continuous_radialHankel_annulus hν (show 0 < 1 / ((n : ℝ) + 1) by positivity)
      (hc n) (hcs n n le_rfl)
  have hH (n : ℕ) : MemLp (radialHankel ν (c n)) 2 hankelRadialMeasure :=
    (memLp_radial (hHc n)).2 (hann n).1
  set H := fun n => (hH n).toLp (radialHankel ν (c n)) with hHdef
  have hint (ρ : ℝ) {u : ℝ → ℂ} (hu : Continuous u) (huR : ∀ r, R < r → u r = 0) :
      IntegrableOn (fun r => (clampedBesselJ ν (ρ * r) : ℂ) * (u r * (r : ℂ)))
        (Ioi (0 : ℝ)) := by
    have hJ := continuous_clampedBesselJ hν
    refine integrableOn_ray (R := R) ?_ fun r hr => by simp [huR r hr]
    exact (Complex.continuous_ofReal.comp (hJ.comp (continuous_const.mul continuous_id))).mul
      (hu.mul Complex.continuous_ofReal)
  have hnorm (n : ℕ) : ‖H n‖ = ‖(hcL n).toLp (c n)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    simp only [hHdef]
    rw [sq_norm_toLp, sq_norm_toLp]
    exact (hann n).2
  have hdist (n m : ℕ) (hnm : n ≤ m) :
      dist (H n) (H m) = dist ((hcL n).toLp (c n)) ((hcL m).toLp (c m)) := by
    have hd : Continuous (c n - c m) := (hc n).sub (hc m)
    have hds (r : ℝ) (hr : (c n - c m) r ≠ 0) : r ∈ Icc (1 / ((m : ℝ) + 1)) R := by
      by_cases h : c n r = 0
      · refine hcs m m le_rfl r fun h' => hr ?_
        simp [h, h']
      · exact hcs n m hnm r h
    have hp := radialHankel_parseval_annulus hν
      (show 0 < 1 / ((m : ℝ) + 1) by positivity) (hab m) hd hds
    have hlin : radialHankel ν (c n - c m) =
        radialHankel ν (c n) - radialHankel ν (c m) := by
      funext ρ
      simp only [radialHankel, Pi.sub_apply]
      rw [← integral_sub (hint ρ (hc n) (hcR n)) (hint ρ (hc m) (hcR m))]
      congr 1
      funext r
      ring
    rw [hlin] at hp
    simp only [hHdef, dist_eq_norm]
    rw [← MemLp.toLp_sub, ← MemLp.toLp_sub]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [sq_norm_toLp, sq_norm_toLp]
    exact hp.2
  have hcauchy : CauchySeq H := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hF.cauchySeq ε hε
    refine ⟨N, fun n hn m hm => ?_⟩
    rcases le_total n m with h | h
    · rw [hdist n m h]
      exact hN n hn m hm
    · rw [dist_comm, hdist m n h]
      exact hN m hm n hn
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hpoint (ρ : ℝ) :
      Tendsto (fun n => radialHankel ν (c n) ρ) atTop (𝓝 (radialHankel ν g ρ)) := by
    unfold radialHankel
    refine tendsto_integral_of_dominated_convergence
      (fun r => ‖(clampedBesselJ ν (ρ * r) : ℂ) * (g r * (r : ℂ))‖)
      (fun n => (hint ρ (hc n) (hcR n)).aestronglyMeasurable)
      (hint ρ hg hgR).norm (fun n => .of_forall fun r => ?_) ?_
    · simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hcle n r) (norm_nonneg _)) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact ((hclim r hr).mul_const _).const_mul _
  have hLae : L =ᵐ[hankelRadialMeasure] radialHankel ν g := by
    have hco : ∀ᵐ ρ ∂hankelRadialMeasure, ∀ n, H n ρ = radialHankel ν (c n) ρ :=
      ae_all_iff.2 fun n => (hH n).coeFn_toLp
    filter_upwards [hae, hco] with ρ h1 h2
    exact tendsto_nhds_unique (h1.congr fun i => h2 (ns i))
      ((hpoint ρ).comp hns.tendsto_atTop)
  have hTL : MemLp (radialHankel ν g) 2 hankelRadialMeasure := (Lp.memLp L).ae_eq hLae
  have hTeq : hTL.toLp (radialHankel ν g) = L :=
    Lp.ext (hTL.coeFn_toLp.trans hLae.symm)
  have hfinal : ‖L‖ = ‖hgL.toLp g‖ :=
    tendsto_nhds_unique hL.norm (hF.norm.congr fun n => (hnorm n).symm)
  have hTm : AEStronglyMeasurable (radialHankel ν g) (volume.restrict (Ioi (0 : ℝ))) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hHc n).aestronglyMeasurable)
      (.of_forall hpoint)
  have hTi : IntegrableOn (fun ρ => ‖radialHankel ν g ρ‖ ^ 2 * ρ) (Ioi (0 : ℝ)) :=
    (integrable_radial _).1 ((memLp_two_iff_integrable_sq_norm hTL.aestronglyMeasurable).1 hTL)
  have hval : ∫ ρ in Ioi (0 : ℝ), ‖radialHankel ν g ρ‖ ^ 2 * ρ =
      ∫ r in Ioi (0 : ℝ), ‖g r‖ ^ 2 * r := by
    rw [← sq_norm_toLp hTL, ← sq_norm_toLp hgL, hTeq, hfinal]
  have hgf (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : g r = f r := by
    simp only [hgdef, max_eq_left (le_of_lt (show (0 : ℝ) < r from hr))]
  have hT (ρ : ℝ) (hρ : ρ ∈ Ioi (0 : ℝ)) : ‖radialHankel ν g ρ‖ ^ 2 * ρ =
      ‖∫ r in Ioi (0 : ℝ), (besselJ ν (ρ * r) : ℂ) * f r * (r : ℂ)‖ ^ 2 * ρ := by
    have : radialHankel ν g ρ =
        ∫ r in Ioi (0 : ℝ), (besselJ ν (ρ * r) : ℂ) * f r * (r : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [clampedBesselJ_of_nonneg (mul_pos hρ hr).le, hgf r hr, mul_assoc]
    rw [this]
  refine ⟨hTi.congr_fun hT measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hT, hval]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [hgf r hr]

end HearingTetrahedra.Wave.LocalModel
