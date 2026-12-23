import HearingTetrahedra.Wave.LocalModel.HankelMajorant
import HearingTetrahedra.Wave.LocalModel.HankelGaussianPair
import HearingTetrahedra.Wave.LocalModel.BesselProfile
import Mathlib.Analysis.Convolution

/-!
# The radial Parseval identity on a compact annulus

For a continuous radial function supported in an annulus away from the origin, the
Gaussian-damped energy of its Hankel transform is a Gaussian pairing of the function with
itself. Removing the damping gives the Parseval identity.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace HearingTetrahedra.Wave.LocalModel

open WedgeFront

/-- The Bessel function extended by its value at zero to negative arguments. -/
def clampedBesselJ (ν x : ℝ) : ℝ := besselJ ν (max x 0)

/-- On nonnegative arguments the extension is the Bessel function. -/
theorem clampedBesselJ_of_nonneg {ν x : ℝ} (hx : 0 ≤ x) :
    clampedBesselJ ν x = besselJ ν x := by
  rw [clampedBesselJ, max_eq_left hx]

/-- The extended Bessel function of positive order is continuous. -/
theorem continuous_clampedBesselJ {ν : ℝ} (hν : 0 < ν) : Continuous (clampedBesselJ ν) := by
  have h : clampedBesselJ ν = fun x => (max x 0 / 2) ^ ν *
      besselProfile ν ((max x 0 / 2) ^ 2) := by
    funext x
    exact besselJ_eq_profile hν (le_max_right x 0)
  rw [h]
  have hm : Continuous fun x : ℝ => max x 0 / 2 := by fun_prop
  exact ((Real.continuous_rpow_const hν.le).comp hm).mul
    ((contDiff_besselProfile hν.le).continuous.comp (hm.pow 2))

/-- The Hankel transform of order `ν` in the radial measure `r dr`. -/
def radialHankel (ν : ℝ) (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (clampedBesselJ ν (ρ * r) : ℂ) * (f r * (r : ℂ))

private theorem integral_gaussian_shift {τ : ℝ} (hτ : 0 < τ) (x : ℝ) (h : ℝ → ℂ) :
    (∫ s, (radialHeatGaussian τ (x - s) : ℂ) * h s) =
      ∫ t, (hankelGaussian t : ℂ) * h (x + 2 * Real.sqrt τ * t) := by
  set δ := 2 * Real.sqrt τ with hδ
  have hδ0 : 0 < δ := mul_pos two_pos (Real.sqrt_pos.2 hτ)
  let k : ℝ → ℂ := fun s => (radialHeatGaussian τ (x - s) : ℂ) * h s
  have h1 : (∫ t, k (x + δ * t)) = |δ⁻¹| • ∫ y, k (x + y) :=
    Measure.integral_comp_mul_left (fun y => k (x + y)) δ
  rw [integral_add_left_eq_self k x, abs_of_pos (inv_pos.2 hδ0)] at h1
  have h2 : (∫ s, k s) = δ • ∫ t, k (x + δ * t) := by
    rw [h1, smul_smul, mul_inv_cancel₀ hδ0.ne', one_smul]
  change (∫ s, k s) = _
  rw [h2, ← integral_smul]
  congr 1
  funext t
  have hg : δ * radialHeatGaussian τ (x - (x + δ * t)) = hankelGaussian t := by
    have hsq : δ ^ 2 = 4 * τ := by
      rw [hδ, mul_pow, Real.sq_sqrt hτ.le]
      ring
    have hroot : Real.sqrt (4 * Real.pi * τ) = δ * Real.sqrt Real.pi := by
      rw [show 4 * Real.pi * τ = δ ^ 2 * Real.pi by rw [hsq]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ0.le]
    have hexp : -(x - (x + δ * t)) ^ 2 / (4 * τ) = -t ^ 2 := by
      rw [show -(x - (x + δ * t)) ^ 2 = -(δ ^ 2 * t ^ 2) by ring, hsq]
      field_simp
    have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    unfold radialHeatGaussian hankelGaussian
    rw [hroot, hexp]
    field_simp
  simp only [k]
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, hg]

private theorem integral_heatGaussian_sub {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    (∫ s, radialHeatGaussian τ (x - s)) = 1 := by
  have h := integral_gaussian_shift hτ x (fun _ => 1)
  simp only [mul_one] at h
  rw [integral_complex_ofReal, integral_complex_ofReal, integral_hankelGaussian] at h
  exact Complex.ofReal_injective h

private theorem integrable_heatGaussian {τ : ℝ} (hτ : 0 < τ) :
    Integrable (radialHeatGaussian τ) := by
  have h : radialHeatGaussian τ = fun x =>
      Real.exp (-(1 / (4 * τ)) * x ^ 2) / Real.sqrt (4 * Real.pi * τ) := by
    funext x
    unfold radialHeatGaussian
    congr 2
    ring
  rw [h]
  exact (integrable_exp_neg_mul_sq (by positivity)).div_const _

private theorem radialHeatGaussian_nonneg (τ x : ℝ) : 0 ≤ radialHeatGaussian τ x := by
  unfold radialHeatGaussian
  positivity

private theorem continuous_radialHeatGaussian (τ : ℝ) : Continuous (radialHeatGaussian τ) := by
  unfold radialHeatGaussian
  fun_prop

section Annulus

variable {ν a b : ℝ} {f : ℝ → ℂ}

private def halfWeight (f : ℝ → ℂ) (r : ℝ) : ℂ := (Real.sqrt r : ℂ) * f r

private theorem continuous_halfWeight (hf : Continuous f) : Continuous (halfWeight f) := by
  unfold halfWeight
  exact (Complex.continuous_ofReal.comp Real.continuous_sqrt).mul hf

private theorem compact_of_annulus (hs : ∀ r, f r ≠ 0 → r ∈ Icc a b) :
    HasCompactSupport f :=
  HasCompactSupport.intro isCompact_Icc fun r hr => by_contra fun h => hr (hs r h)

private theorem compact_halfWeight (hs : ∀ r, f r ≠ 0 → r ∈ Icc a b) :
    HasCompactSupport (halfWeight f) :=
  (compact_of_annulus hs).mul_left

private theorem compact_weighted (hs : ∀ r, f r ≠ 0 → r ∈ Icc a b) :
    HasCompactSupport (fun r => f r * (r : ℂ)) :=
  (compact_of_annulus hs).mul_right

/-- The transform of an annular function is an integral over the whole line. -/
private theorem radialHankel_eq_integral (ha : 0 < a) (hs : ∀ r, f r ≠ 0 → r ∈ Icc a b)
    (ρ : ℝ) :
    radialHankel ν f ρ = ∫ r, (clampedBesselJ ν (ρ * r) : ℂ) * (f r * (r : ℂ)) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r hr
  have : f r = 0 := by_contra fun h => hr (ha.trans_le (hs r h).1)
  simp [this]

/-- The transform of a continuous annular function is continuous. -/
theorem continuous_radialHankel_annulus (hν : 0 < ν) (ha : 0 < a) (hf : Continuous f)
    (hs : ∀ r, f r ≠ 0 → r ∈ Icc a b) : Continuous (radialHankel ν f) := by
  have h : radialHankel ν f = fun ρ =>
      ∫ r in Icc a b, (clampedBesselJ ν (ρ * r) : ℂ) * (f r * (r : ℂ)) := by
    funext ρ
    rw [radialHankel_eq_integral ha hs]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r hr
    have : f r = 0 := by_contra fun h => hr (hs r h)
    simp [this]
  rw [h]
  have hJ := continuous_clampedBesselJ hν
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  exact (Complex.continuous_ofReal.comp (hJ.comp (continuous_fst.mul continuous_snd))).mul
    ((hf.comp continuous_snd).mul (Complex.continuous_ofReal.comp continuous_snd))

private def dampedTriple (ν τ : ℝ) (f : ℝ → ℂ) (q : ℝ × (ℝ × ℝ)) : ℂ :=
  ((Real.exp (-τ * q.1 ^ 2) * clampedBesselJ ν (q.1 * q.2.1) *
      clampedBesselJ ν (q.1 * q.2.2) * q.1 : ℝ) : ℂ) *
    (conj (f q.2.1 * (q.2.1 : ℂ)) * (f q.2.2 * (q.2.2 : ℂ)))

private theorem integrable_dampedTriple (hν : 0 < ν) (ha : 0 < a) (hab : a ≤ b) {τ : ℝ}
    (hτ : 0 < τ) (hf : Continuous f) (hs : ∀ r, f r ≠ 0 → r ∈ Icc a b) :
    Integrable (dampedTriple ν τ f) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨G, hG, hbound⟩ := weber_bounded_radii_majorant hν hτ hb
  have hg : Continuous fun r => f r * (r : ℂ) := hf.mul Complex.continuous_ofReal
  have hgi : Integrable fun r => ‖f r * (r : ℂ)‖ :=
    (hg.integrable_of_hasCompactSupport (compact_weighted hs)).norm
  have hmajor := Integrable.mul_prod (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume) hG
    (hgi.mul_prod hgi)
  refine hmajor.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hJ := continuous_clampedBesselJ hν
    have h1 : Continuous fun q : ℝ × (ℝ × ℝ) => clampedBesselJ ν (q.1 * q.2.1) :=
      hJ.comp (by fun_prop)
    have h2 : Continuous fun q : ℝ × (ℝ × ℝ) => clampedBesselJ ν (q.1 * q.2.2) :=
      hJ.comp (by fun_prop)
    have h3 : Continuous fun q : ℝ × (ℝ × ℝ) => f q.2.1 * (q.2.1 : ℂ) :=
      hg.comp (by fun_prop)
    have h4 : Continuous fun q : ℝ × (ℝ × ℝ) => f q.2.2 * (q.2.2 : ℂ) :=
      hg.comp (by fun_prop)
    unfold dampedTriple
    exact (Complex.continuous_ofReal.comp
      ((((by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) => Real.exp (-τ * q.1 ^ 2)).mul
        h1).mul h2).mul continuous_fst)).mul ((Complex.continuous_conj.comp h3).mul h4)
  · have hpos : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂(volume.restrict (Ioi (0 : ℝ))).prod volume, 0 < q.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hpos] with q hq
    unfold dampedTriple
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    by_cases h1 : f q.2.1 = 0
    · simp [h1]
    by_cases h2 : f q.2.2 = 0
    · simp [h2]
    have m1 := hs _ h1
    have m2 := hs _ h2
    have p1 : 0 < q.2.1 := ha.trans_le m1.1
    have p2 : 0 < q.2.2 := ha.trans_le m2.1
    rw [clampedBesselJ_of_nonneg (mul_pos hq p1).le,
      clampedBesselJ_of_nonneg (mul_pos hq p2).le, mul_comm q.1 q.2.1, mul_comm q.1 q.2.2]
    exact mul_le_mul_of_nonneg_right (hbound _ _ _ p1 m1.2 p2 m2.2 hq) (by positivity)

private theorem integral_dampedTriple_right (ha : 0 < a) (hs : ∀ r, f r ≠ 0 → r ∈ Icc a b)
    (τ ρ : ℝ) :
    (∫ p, dampedTriple ν τ f (ρ, p)) =
      ((Real.exp (-τ * ρ ^ 2) * (‖radialHankel ν f ρ‖ ^ 2 * ρ) : ℝ) : ℂ) := by
  set k : ℝ → ℂ := fun r => (clampedBesselJ ν (ρ * r) : ℂ) * (f r * (r : ℂ)) with hk
  have hH : radialHankel ν f ρ = ∫ r, k r := radialHankel_eq_integral ha hs ρ
  have hp : (∫ p : ℝ × ℝ, conj (k p.1) * k p.2) =
      conj (radialHankel ν f ρ) * radialHankel ν f ρ := by
    rw [hH, ← integral_conj, Measure.volume_eq_prod]
    exact integral_prod_mul (fun r => conj (k r)) k
  have hpt : (fun p : ℝ × ℝ => dampedTriple ν τ f (ρ, p)) = fun p =>
      ((Real.exp (-τ * ρ ^ 2) * ρ : ℝ) : ℂ) * (conj (k p.1) * k p.2) := by
    funext p
    simp only [dampedTriple, hk, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [hpt, integral_const_mul, hp, Complex.conj_mul']
  push_cast
  ring

private theorem integral_dampedTriple_left (ha : 0 < a) (hν : 0 < ν) {τ : ℝ} (hτ : 0 < τ)
    (hs : ∀ r, f r ≠ 0 → r ∈ Icc a b) (p : ℝ × ℝ) :
    (∫ ρ in Ioi (0 : ℝ), dampedTriple ν τ f (ρ, p)) =
      conj (halfWeight f p.1) * halfWeight f p.2 *
        (radialHeatGaussian τ (p.1 - p.2) : ℂ) *
          (besselIAmp ν (p.1 * p.2 / (2 * τ)) : ℂ) := by
  by_cases h1 : f p.1 = 0
  · simp [dampedTriple, halfWeight, h1]
  by_cases h2 : f p.2 = 0
  · simp [dampedTriple, halfWeight, h2]
  have p1 : 0 < p.1 := ha.trans_le (hs _ h1).1
  have p2 : 0 < p.2 := ha.trans_le (hs _ h2).1
  have hW : (∫ ρ in Ioi (0 : ℝ), Real.exp (-τ * ρ ^ 2) * clampedBesselJ ν (ρ * p.1) *
      clampedBesselJ ν (ρ * p.2) * ρ) =
      ∫ ρ in Ioi (0 : ℝ), Real.exp (-τ * ρ ^ 2) * besselJ ν (p.1 * ρ) *
        besselJ ν (p.2 * ρ) * ρ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    have h0 : 0 < ρ := hρ
    rw [clampedBesselJ_of_nonneg (mul_pos h0 p1).le,
      clampedBesselJ_of_nonneg (mul_pos h0 p2).le, mul_comm ρ p.1, mul_comm ρ p.2]
  have hA := weber_annular_gaussian hν hτ p1 p2
  unfold dampedTriple
  dsimp only
  rw [integral_mul_const, integral_complex_ofReal, hW]
  have hsplit : Real.sqrt (p.1 * p.2) = Real.sqrt p.1 * Real.sqrt p.2 :=
    Real.sqrt_mul p1.le _
  have hsq1 : (Real.sqrt p.1 : ℂ) ^ 2 = (p.1 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt p1.le]
  have hsq2 : (Real.sqrt p.2 : ℂ) ^ 2 = (p.2 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt p2.le]
  rw [hsplit] at hA
  have hAc := congrArg (fun x : ℝ => (x : ℂ)) hA
  simp only [Complex.ofReal_mul] at hAc
  simp only [halfWeight, map_mul, Complex.conj_ofReal]
  rw [← hsq1, ← hsq2]
  linear_combination (conj (f p.1) * f p.2 * (Real.sqrt p.1 : ℂ) * (Real.sqrt p.2 : ℂ)) * hAc

/-- The damped energy is a Gaussian pairing which tends to the squared norm. -/
private theorem damped_energy (hν : 0 < ν) (ha : 0 < a) (hab : a ≤ b) (hf : Continuous f)
    (hs : ∀ r, f r ≠ 0 → r ∈ Icc a b) :
    (∀ τ > 0, Integrable (fun ρ => Real.exp (-τ * ρ ^ 2) * (‖radialHankel ν f ρ‖ ^ 2 * ρ))
        (volume.restrict (Ioi (0 : ℝ)))) ∧
      ∀ τ : ℕ → ℝ, (∀ j, 0 < τ j) → Tendsto τ atTop (𝓝 0) →
        Tendsto (fun j => ∫ ρ in Ioi (0 : ℝ),
            Real.exp (-τ j * ρ ^ 2) * (‖radialHankel ν f ρ‖ ^ 2 * ρ)) atTop
          (𝓝 (∫ r, ‖halfWeight f r‖ ^ 2)) := by
  set F := halfWeight f with hFdef
  have hF : Continuous F := continuous_halfWeight hf
  have hFc : HasCompactSupport F := compact_halfWeight hs
  have hFi : Integrable F := hF.integrable_of_hasCompactSupport hFc
  obtain ⟨B, hB⟩ := hFc.exists_bound_of_continuous hF
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨fun τ hτ => ?_, fun τ hτ h0 => ?_⟩
  · have h := (integrable_dampedTriple hν ha hab hτ hf hs).integral_prod_left
    have hre := h.re
    refine hre.congr (.of_forall fun ρ => ?_)
    change RCLike.re (∫ p, dampedTriple ν τ f (ρ, p)) = _
    rw [integral_dampedTriple_right ha hs]
    exact Complex.ofReal_re _
  -- the main Gaussian pairing and the error
  let m : ℕ → ℝ × ℝ → ℂ := fun j p =>
    conj (F p.1) * F p.2 * (radialHeatGaussian (τ j) (p.1 - p.2) : ℂ)
  have hm (j : ℕ) : Integrable (m j) := by
    have hc : Continuous (m j) := by
      have hg := continuous_radialHeatGaussian (τ j)
      exact ((Complex.continuous_conj.comp (hF.comp continuous_fst)).mul
        (hF.comp continuous_snd)).mul
          (Complex.continuous_ofReal.comp (hg.comp (continuous_fst.sub continuous_snd)))
    refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (hFc.isCompact.prod hFc.isCompact) fun p hp => ?_
    rcases not_and_or.mp (fun h => hp (mem_prod.mpr h)) with h | h
    · simp [m, image_eq_zero_of_notMem_tsupport h]
    · simp [m, image_eq_zero_of_notMem_tsupport h]
  have hmain : Tendsto (fun j => ∫ p, m j p) atTop (𝓝 (∫ r, conj (F r) * F r)) := by
    have hδ : Tendsto (fun j => 2 * Real.sqrt (τ j)) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp h0).const_mul 2
    have hcF : Integrable (fun r => conj (F r)) :=
      (Complex.continuous_conj.comp hF).integrable_of_hasCompactSupport
        (hFc.comp_left (g := fun z : ℂ => conj z) (map_zero _))
    refine (tendsto_hankel_gaussian_pair hδ hF hcF B hB).congr fun j => ?_
    have hi : Integrable (fun p : ℝ × ℝ => conj (F p.1) *
        F (p.1 + 2 * Real.sqrt (τ j) * p.2) * (hankelGaussian p.2 : ℂ)) := by
      have hmajor : Integrable (fun p : ℝ × ℝ => ‖F p.1‖ * (B * hankelGaussian p.2)) :=
        hFi.norm.mul_prod (hankelGaussian_integrable.const_mul B)
      refine hmajor.mono' ?_ (.of_forall fun p => ?_)
      · apply Continuous.aestronglyMeasurable
        have hg : Continuous hankelGaussian := by
          unfold hankelGaussian
          fun_prop
        exact ((Complex.continuous_conj.comp (hF.comp continuous_fst)).mul
          (hF.comp (by fun_prop))).mul
            (Complex.continuous_ofReal.comp (hg.comp continuous_snd))
      · rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (hankelGaussian_nonneg _), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hB _) (hankelGaussian_nonneg _)) (norm_nonneg _)
    have e1 := integral_prod _ hi
    have e2 := integral_prod _ (hm j)
    rw [← Measure.volume_eq_prod] at e1 e2
    rw [e1, e2]
    congr 1
    funext x
    have h := integral_gaussian_shift (hτ j) x (fun s => conj (F x) * F s)
    calc
      _ = ∫ t, (hankelGaussian t : ℂ) *
            (conj (F x) * F (x + 2 * Real.sqrt (τ j) * t)) := by
        congr 1
        funext t
        ring
      _ = _ := by
        rw [← h]
        congr 1
        funext s
        simp only [m]
        ring
  have hlim : (∫ r, conj (F r) * F r) = ((∫ r, ‖F r‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    funext r
    rw [Complex.conj_mul']
    push_cast
    rfl
  -- the damped energy as a pairing
  let k : ℕ → ℝ × ℝ → ℂ := fun j p => ∫ ρ in Ioi (0 : ℝ), dampedTriple ν (τ j) f (ρ, p)
  have hk (j : ℕ) : Integrable (k j) :=
    (integrable_dampedTriple hν ha hab (hτ j) hf hs).integral_prod_right
  have hD (j : ℕ) : ((∫ ρ in Ioi (0 : ℝ),
      Real.exp (-τ j * ρ ^ 2) * (‖radialHankel ν f ρ‖ ^ 2 * ρ) : ℝ) : ℂ) = ∫ p, k j p := by
    rw [← integral_complex_ofReal]
    have h := integral_integral_swap (f := fun ρ p => dampedTriple ν (τ j) f (ρ, p))
      (integrable_dampedTriple hν ha hab (hτ j) hf hs)
    refine Eq.trans ?_ h
    congr 1
    funext ρ
    rw [integral_dampedTriple_right ha hs]
  have herr : Tendsto (fun j => (∫ p, k j p) - ∫ p, m j p) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set C := B * (∫ r, ‖F r‖) with hC
    have hC0 : 0 ≤ C := mul_nonneg hB0 (integral_nonneg fun _ => norm_nonneg _)
    set η := ε / (C + 1) with hη
    have hη0 : 0 < η := div_pos hε (by linarith)
    obtain ⟨d, hd, hA⟩ := besselIAmp_uniform_of_radius_lower_bound hν ha hη0
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h0.eventually (gt_mem_nhds hd))
    refine ⟨N, fun j hj => ?_⟩
    have hG := integrable_heatGaussian (hτ j)
    have hmaj : Integrable (fun p : ℝ × ℝ => ‖F p.1‖ * radialHeatGaussian (τ j) (p.1 - p.2)) := by
      have h := Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
        (μ := volume) (ν := volume) hFi.norm hG
      refine h.swap.congr (.of_forall fun p => ?_)
      have heven : radialHeatGaussian (τ j) (p.2 - p.1) =
          radialHeatGaussian (τ j) (p.1 - p.2) := by
        unfold radialHeatGaussian
        congr 3
        ring
      change ‖F p.1‖ * radialHeatGaussian (τ j) (p.2 - p.1) = _
      rw [heven]
    have hmajval : (∫ p : ℝ × ℝ, ‖F p.1‖ * radialHeatGaussian (τ j) (p.1 - p.2)) =
        ∫ r, ‖F r‖ := by
      have e := integral_prod _ hmaj
      rw [← Measure.volume_eq_prod] at e
      rw [e]
      congr 1
      funext x
      dsimp only
      rw [integral_const_mul, integral_heatGaussian_sub (hτ j), mul_one]
    have hpt (p : ℝ × ℝ) : ‖k j p - m j p‖ ≤
        (η * B) * (‖F p.1‖ * radialHeatGaussian (τ j) (p.1 - p.2)) := by
      have hG0 := radialHeatGaussian_nonneg (τ j) (p.1 - p.2)
      have hkp : k j p = m j p * (besselIAmp ν (p.1 * p.2 / (2 * τ j)) : ℂ) :=
        integral_dampedTriple_left ha hν (hτ j) hs p
      have hz : F p.1 = 0 ∨ F p.2 = 0 ∨
          |besselIAmp ν (p.1 * p.2 / (2 * τ j)) - 1| < η := by
        by_cases h1 : f p.1 = 0
        · exact .inl (by simp [hFdef, halfWeight, h1])
        by_cases h2 : f p.2 = 0
        · exact .inr (.inl (by simp [hFdef, halfWeight, h2]))
        exact .inr (.inr (hA _ _ _ (hτ j) (hN j hj) (hs _ h1).1 (hs _ h2).1))
      rcases hz with h | h | h
      · rw [hkp]
        simp [m, h]
      · rw [hkp]
        have : m j p = 0 := by simp [m, h]
        rw [this, zero_mul, sub_zero, norm_zero]
        exact mul_nonneg (mul_nonneg hη0.le hB0) (mul_nonneg (norm_nonneg _) hG0)
      · rw [hkp, ← mul_sub_one, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        have hmn : ‖m j p‖ ≤ B * (‖F p.1‖ * radialHeatGaussian (τ j) (p.1 - p.2)) := by
          simp only [m]
          rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hG0]
          calc
            _ ≤ ‖F p.1‖ * B * radialHeatGaussian (τ j) (p.1 - p.2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)) hG0
            _ = _ := by ring
        calc
          _ ≤ (B * (‖F p.1‖ * radialHeatGaussian (τ j) (p.1 - p.2))) * η :=
            mul_le_mul hmn h.le (abs_nonneg _)
              (mul_nonneg hB0 (mul_nonneg (norm_nonneg _) hG0))
          _ = _ := by ring
    rw [dist_zero_right, ← integral_sub (hk j) (hm j)]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hmaj.const_mul (η * B))
      (.of_forall hpt)) ?_
    rw [integral_const_mul, hmajval, mul_assoc, ← hC, hη, div_mul_eq_mul_div,
      div_lt_iff₀ (by linarith)]
    nlinarith
  have hsum := herr.add hmain
  simp only [sub_add_cancel, zero_add] at hsum
  rw [hlim] at hsum
  have hD' := hsum.congr fun j => (hD j).symm
  exact tendsto_ofReal_iff.mp hD'

/-- The radial Parseval identity for a continuous function supported in an annulus
away from the origin. -/
theorem radialHankel_parseval_annulus (hν : 0 < ν) (ha : 0 < a) (hab : a ≤ b)
    (hf : Continuous f) (hs : ∀ r, f r ≠ 0 → r ∈ Icc a b) :
    IntegrableOn (fun ρ => ‖radialHankel ν f ρ‖ ^ 2 * ρ) (Ioi (0 : ℝ)) ∧
      ∫ ρ in Ioi (0 : ℝ), ‖radialHankel ν f ρ‖ ^ 2 * ρ =
        ∫ r in Ioi (0 : ℝ), ‖f r‖ ^ 2 * r := by
  obtain ⟨hi, hlim⟩ := damped_energy hν ha hab hf hs
  let E : ℝ → ℝ := fun ρ => ‖radialHankel ν f ρ‖ ^ 2 * max ρ 0
  have hE : Continuous E :=
    ((continuous_radialHankel_annulus hν ha hf hs).norm.pow 2).mul (by fun_prop)
  let u : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hu0 : ∀ j, 0 < u j := fun j => by positivity
  have hu : Antitone u := fun i j h => one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right h 1)
  have h0 : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have heq (j : ℕ) : (fun ρ => Real.exp (-(u j * (id ρ) ^ 2)) * E ρ)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun ρ => Real.exp (-u j * ρ ^ 2) * (‖radialHankel ν f ρ‖ ^ 2 * ρ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    simp only [E, id, max_eq_left (le_of_lt (show (0 : ℝ) < ρ from hρ)), neg_mul]
  have hc : (∫ r, ‖halfWeight f r‖ ^ 2) = ∫ r in Ioi (0 : ℝ), ‖f r‖ ^ 2 * r := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))]
    · refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have h0r : 0 < r := hr
      simp only [halfWeight, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt h0r.le]
      ring
    · intro r hr
      have : f r = 0 := by_contra fun h => hr (ha.trans_le (hs r h).1)
      simp [halfWeight, this]
  have hmain := hankel_energy_of_damped_limit (μ := volume.restrict (Ioi (0 : ℝ))) id E
    hE.measurable (fun ρ => mul_nonneg (sq_nonneg _) (le_max_right _ _)) u hu h0
    (fun j => (hi (u j) (hu0 j)).congr (heq j).symm)
    (c := ∫ r, ‖halfWeight f r‖ ^ 2) (integral_nonneg fun _ => sq_nonneg _)
    ((hlim u hu0 h0).congr fun j => (integral_congr_ae (heq j)).symm)
  have hEq : E =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ => ‖radialHankel ν f ρ‖ ^ 2 * ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    simp only [E, max_eq_left (le_of_lt (show (0 : ℝ) < ρ from hρ))]
  exact ⟨hmain.1.congr hEq, (integral_congr_ae hEq).symm.trans (hmain.2.trans hc)⟩

end Annulus

end HearingTetrahedra.Wave.LocalModel
