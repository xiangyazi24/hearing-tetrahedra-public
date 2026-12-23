import HearingTetrahedra.Wave.RowEvaluation.GapOperator
import HearingTetrahedra.Wave.RowEvaluation.TotalDelay

/-!
# Transport of a plane wave through one gap

A cut-off plane wave passes a gap treated by images. If the aperture is one near the start of
the ray and zero near the starts of the other images, the result is the reflected plane wave
with the sign of the group element, up to every power of the frequency. Errors of the incoming
function grow at most by a power of the frequency.
-/

noncomputable section

open Filter Function MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

private theorem freeWave_eq (s : ℝ) (f : Point → ℂ) (x : Point) :
    freeWave s f x = (((2 * Real.pi) ^ finrank ℝ Point : ℝ) : ℂ)⁻¹ *
      ∫ ξ : Point, wave 1 (⟪ξ, x⟫ - ‖ξ‖ * s) * spaceTransform f ξ := rfl

private theorem integrable_freeWave {f : Point → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (s : ℝ) (x : Point) :
    Integrable fun ξ : Point => wave 1 (⟪ξ, x⟫ - ‖ξ‖ * s) * spaceTransform f ξ := by
  obtain ⟨h1, h2⟩ := spaceTransform_facts hf hc
  refine h2.norm.mono' (((contDiff_wave 1).continuous.comp (by fun_prop)).mul
    h1).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, norm_wave, one_mul]

/-- The free half-wave is additive. -/
theorem freeWave_add {f g : Point → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (s : ℝ) (x : Point) :
    freeWave s (fun y => f y + g y) x = freeWave s f x + freeWave s g x := by
  have h1 (ξ : Point) : spaceTransform (fun y => f y + g y) ξ =
      spaceTransform f ξ + spaceTransform g ξ := by
    have hw : Continuous fun y : Point => wave 1 (-⟪ξ, y⟫) :=
      (contDiff_wave 1).continuous.comp (by fun_prop)
    unfold spaceTransform
    refine Eq.trans ?_ (integral_add
      ((hw.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left)
      ((hw.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left))
    exact integral_congr_ae (ae_of_all _ fun y => mul_add _ _ _)
  rw [freeWave_eq, freeWave_eq, freeWave_eq, ← mul_add,
    ← integral_add (integrable_freeWave hf hfc s x) (integrable_freeWave hg hgc s x)]
  simp only [h1, mul_add]

/-- The free half-wave is homogeneous. -/
theorem freeWave_mul_const (f : Point → ℂ) (a : ℂ) (s : ℝ) (x : Point) :
    freeWave s (fun y => f y * a) x = freeWave s f x * a := by
  have h1 (ξ : Point) : spaceTransform (fun y => f y * a) ξ = spaceTransform f ξ * a := by
    unfold spaceTransform
    rw [← integral_mul_const]
    simp only [mul_assoc]
  rw [freeWave_eq, freeWave_eq]
  simp only [h1, ← mul_assoc]
  rw [integral_mul_const, mul_assoc]

/-- The free half-wave at a fixed point is continuous in time. -/
theorem continuous_freeWave_time {f : Point → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (x : Point) : Continuous fun s => freeWave s f x := by
  obtain ⟨h1, h2⟩ := spaceTransform_facts hf hc
  simp only [freeWave_eq]
  refine continuous_const.mul (continuous_of_dominated (fun s => ?_) (fun s => ae_of_all _
    fun ξ => ?_) h2.norm (ae_of_all _ fun ξ => ?_))
  · exact (integrable_freeWave hf hc s x).aestronglyMeasurable
  · rw [norm_mul, norm_wave, one_mul]
  · exact ((contDiff_wave 1).continuous.comp (by fun_prop)).mul continuous_const

/-- Transport of a cut-off plane wave whose aperture is one, or zero, on a ball about `p`. -/
theorem exists_freeWave_local {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c)
    {ε : ℂ} (hε : ε = 0 ∨ ε = 1) {p : Point} {r R : ℝ} (hr : 0 ≤ r) (hR : r < R)
    (hone : ∀ y, ‖y - p‖ < R → c y = ε) (S : ℝ) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ν : Point) (s : ℝ) (x : Point) (θ : ℝ), ‖ν‖ = 1 → |s| ≤ S →
      ‖x - s • ν - p‖ ≤ r → ∀ k : ℝ, 1 ≤ k → ‖freeWave s (fun y => c y * wave k (⟪ν, y⟫ + θ)) x -
        ε * wave k (⟪ν, x⟫ + θ - s)‖ ≤ D / k ^ N := by
  have hR0 : 0 < R := hr.trans_lt hR
  let c' : Point → ℂ := fun y => c (y + p)
  have hc' : ContDiff ℝ ∞ c' := hc.comp (by fun_prop)
  have hs' : HasCompactSupport c' := hs.comp_homeomorph (Homeomorph.addRight p)
  have hone' (y : Point) (hy : ‖y‖ < R) : c' y = ε := hone _ (by simpa using hy)
  -- the case of a centered aperture
  have hcent : ∃ D : ℝ, ∀ (ν : Point) (s : ℝ) (x : Point), ‖ν‖ = 1 → |s| ≤ S →
      ‖x - s • ν‖ ≤ r → ∀ k : ℝ, 1 ≤ k → ‖freeWave s (fun y => c' y * wave k ⟪ν, y⟫) x -
        ε * wave k (⟪ν, x⟫ - s)‖ ≤ D / k ^ N := by
    rcases hε with rfl | rfl
    · let B : ContDiffBump (0 : Point) := ⟨R, R + 1, hR0, by linarith⟩
      let b : Point → ℂ := fun y => (B y : ℂ)
      have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp B.contDiff
      have hbc : HasCompactSupport b := B.hasCompactSupport.comp_left (g := Complex.ofReal) rfl
      have hb1 (y : Point) (hy : ‖y‖ < R) : b y = 1 := by
        have h1 : B y = 1 := B.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hy.le)
        simp [b, h1]
      obtain ⟨D₁, h1⟩ := exists_freeWave_bound hb hbc hr hR hb1 S N
      obtain ⟨D₂, h2⟩ := exists_freeWave_bound (hc'.add hb) (hs'.add hbc) hr hR
        (fun y hy => by rw [hone' y hy, hb1 y hy, zero_add]) S N
      refine ⟨D₁ + D₂, fun ν s x hν hs0 hx k hk => ?_⟩
      have e1 := h1 ν s x hν hs0 hx k hk
      have e2 := h2 ν s x hν hs0 hx k hk
      have hw : ContDiff ℝ ∞ fun y : Point => wave k ⟪ν, y⟫ :=
        (contDiff_wave k).comp (innerSL ℝ ν).contDiff
      have h3 := freeWave_add (hc'.mul hw) hs'.mul_right (hb.mul hw) hbc.mul_right s x
      have h4 : (fun y => (c' y + b y) * wave k ⟪ν, y⟫) =
          fun y => c' y * wave k ⟪ν, y⟫ + b y * wave k ⟪ν, y⟫ := by
        funext y
        ring
      rw [h4, h3] at e2
      rw [zero_mul, sub_zero, add_div]
      have h5 : freeWave s (fun y => c' y * wave k ⟪ν, y⟫) x =
          (freeWave s (fun y => c' y * wave k ⟪ν, y⟫) x +
            freeWave s (fun y => b y * wave k ⟪ν, y⟫) x - wave k (⟪ν, x⟫ - s)) -
              (freeWave s (fun y => b y * wave k ⟪ν, y⟫) x - wave k (⟪ν, x⟫ - s)) := by ring
      rw [h5, add_comm (D₁ / k ^ N)]
      exact (norm_sub_le _ _).trans (add_le_add e2 e1)
    · obtain ⟨D, h1⟩ := exists_freeWave_bound hc' hs' hr hR hone' S N
      exact ⟨D, fun ν s x hν hs0 hx k hk => by simpa using h1 ν s x hν hs0 hx k hk⟩
  obtain ⟨D, hD⟩ := hcent
  refine ⟨|D|, abs_nonneg _, fun ν s x θ hν hs0 hx k hk => ?_⟩
  have h1 := freeWave_motion (AffineIsometryEquiv.vaddConst ℝ p) s
    (fun y => c y * wave k (⟪ν, y⟫ + θ)) (x - p)
  simp only [AffineIsometryEquiv.coe_vaddConst, vadd_eq_add, sub_add_cancel] at h1
  have h2 : (fun y : Point => c (y + p) * wave k (⟪ν, y + p⟫ + θ)) =
      fun y => c' y * wave k ⟪ν, y⟫ * wave k (⟪ν, p⟫ + θ) := by
    funext y
    rw [inner_add_right, add_assoc, wave_add]
    simp only [c']
    ring
  have h3 : wave k (⟪ν, x⟫ + θ - s) = wave k (⟪ν, x - p⟫ - s) * wave k (⟪ν, p⟫ + θ) := by
    rw [← wave_add, inner_sub_right]
    congr 1
    ring
  rw [← h1, h2, freeWave_mul_const, h3, ← mul_assoc, ← sub_mul, norm_mul, norm_wave, mul_one]
  refine (hD ν s (x - p) hν hs0 (by rwa [sub_right_comm] at hx) k hk).trans ?_
  have hk0 : 0 < k := one_pos.trans_le hk
  gcongr
  exact le_abs_self D

/-- A cut-off plane wave through one gap. The aperture `c` is constant, one or zero, near the
start of the ray that ends at `x₁` with direction `ν₀` after the motion of `g₀`, and zero near the
other starts. -/
theorem exists_gap_step {M : WaveModel} (hM : M.ByImages) (e : Point ≃ᵃⁱ[ℝ] Point)
    {c : Point → ℂ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (hs : ∀ y, c y ≠ 0 → e y ∈ M.images.chamber) (a : ℝ) (ν₀ x₁ : Point) (g₀ : M.images.Element)
    {ε₀ : ℂ} (hε₀ : ε₀ = 0 ∨ ε₀ = 1)
    (h1 : ∀ᶠ y in 𝓝 (imageMotion M.images e g₀ x₁ - a • ν₀), c y = ε₀)
    (h0 : ∀ g, g ≠ g₀ → ∀ᶠ y in 𝓝 (imageMotion M.images e g x₁ - a • ν₀), c y = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ → ℂ, Continuous κ → tsupport κ ⊆ Metric.closedBall a δ →
      ∫ s, κ s = 1 → ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ ν : Point, ‖ν‖ = 1 → ‖ν - ν₀‖ ≤ δ →
        ∀ x : Point, ‖x - x₁‖ ≤ δ → e x ∈ M.images.chamber → ∀ (θ k : ℝ), 1 ≤ k →
          ‖gapOp (M.modes e) (timeTest κ k) (fun y => c y * wave k (⟪ν, y⟫ + θ)) x -
            ε₀ * (imageSign M.images g₀ * wave k (⟪ν, imageMotion M.images e g₀ x⟫ + θ))‖ ≤
              D / k ^ N := by
  classical
  let I := M.images
  let G : I.Element → Point ≃ᵃⁱ[ℝ] Point := imageMotion I e
  let w : I.Element → Point := fun g => G g x₁ - a • ν₀
  let ε : I.Element → ℂ := fun g => if g = g₀ then ε₀ else 0
  have hε (g : I.Element) : ε g = 0 ∨ ε g = 1 := by
    simp only [ε]
    split_ifs
    · exact hε₀
    · exact Or.inl rfl
  have hloc (g : I.Element) : ∃ R : ℝ, 0 < R ∧ ∀ y, ‖y - w g‖ < R → c y = ε g := by
    have h2 : ∀ᶠ y in 𝓝 (w g), c y = ε g := by
      by_cases hg : g = g₀
      · subst hg
        simp only [ε, if_true]
        exact h1
      · simp only [ε, if_neg hg]
        exact h0 g hg
    obtain ⟨R, hR, h3⟩ := Metric.eventually_nhds_iff.mp h2
    exact ⟨R, hR, fun y hy => h3 (by rwa [dist_eq_norm])⟩
  choose R hR hloc using hloc
  obtain ⟨R₀, hR₀, hle⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ g, R₀ ≤ R g := by
    obtain ⟨g, hg⟩ := Finite.exists_min R
    exact ⟨R g, hR g, hg⟩
  let δ := R₀ / (2 * (2 + |a|))
  have hδ : 0 < δ := by positivity
  have hδR : δ + δ + |a| * δ = R₀ / 2 := by
    simp only [δ]
    field_simp
    ring
  refine ⟨δ, hδ, fun κ hκ hκs hκ1 N => ?_⟩
  have hκc : HasCompactSupport κ :=
    (isCompact_closedBall a δ).of_isClosed_subset (isClosed_tsupport _) hκs
  have hκi : Integrable κ := hκ.integrable_of_hasCompactSupport hκc
  choose D hD hbound using fun g => exists_freeWave_local hc hcc (hε g) (p := w g)
    (half_pos hR₀).le (half_lt_self hR₀) (fun y hy => hloc g y (hy.trans_le (hle g)))
      (|a| + δ) N
  let J := ∫ s, ‖κ s‖
  have hJ : 0 ≤ J := integral_nonneg fun s => norm_nonneg _
  refine ⟨∑ g, J * D g, Finset.sum_nonneg fun g _ => mul_nonneg hJ (hD g),
    fun ν hν hνδ x hx hxc θ k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  let f : Point → ℂ := fun y => c y * wave k (⟪ν, y⟫ + θ)
  have hf : ContDiff ℝ ∞ f :=
    hc.mul ((contDiff_wave k).comp ((innerSL ℝ ν).contDiff.add contDiff_const))
  have hfc : HasCompactSupport f := hcc.mul_right
  have hgap := gapOp_images hM e hκ hκc k hf hfc
    (fun y hy => hs y fun h => hy (by simp [f, h])) hxc
  have hone (g : I.Element) : ‖(∫ s, κ s * (wave k s * freeWave s f (G g x))) -
      ε g * wave k (⟪ν, G g x⟫ + θ)‖ ≤ J * D g / k ^ N := by
    have h2 : ε g * wave k (⟪ν, G g x⟫ + θ) = ∫ s, κ s * (ε g * wave k (⟪ν, G g x⟫ + θ)) := by
      rw [integral_mul_const, hκ1, one_mul]
    have hw := (contDiff_wave k).continuous
    have hi1 : Integrable fun s => κ s * (wave k s * freeWave s f (G g x)) :=
      (hκ.mul (hw.mul (continuous_freeWave_time hf hfc _))).integrable_of_hasCompactSupport
        hκc.mul_right
    rw [h2, ← integral_sub hi1 (hκi.mul_const _)]
    have hpt (s : ℝ) : ‖κ s * (wave k s * freeWave s f (G g x)) -
        κ s * (ε g * wave k (⟪ν, G g x⟫ + θ))‖ ≤ ‖κ s‖ * (D g / k ^ N) := by
      by_cases hsκ : s ∈ tsupport κ
      · have h3 : |s - a| ≤ δ := by simpa [Real.dist_eq] using hκs hsκ
        have h4 : |s| ≤ |a| + δ := by
          calc |s| = |a + (s - a)| := by ring_nf
            _ ≤ |a| + |s - a| := abs_add_le _ _
            _ ≤ _ := by linarith
        have h5 : ‖G g x - s • ν - w g‖ ≤ R₀ / 2 := by
          have h6 : G g x - s • ν - w g = (G g x - G g x₁) - (s - a) • ν - a • (ν - ν₀) := by
            simp only [w, sub_smul, smul_sub]
            abel
          have h7 : ‖G g x - G g x₁‖ ≤ δ := by
            rwa [← dist_eq_norm, (G g).dist_map, dist_eq_norm]
          calc _ ≤ ‖G g x - G g x₁‖ + ‖(s - a) • ν‖ + ‖a • (ν - ν₀)‖ := by
                rw [h6]
                exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
            _ ≤ δ + δ + |a| * δ := by
                rw [norm_smul, norm_smul, hν, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
                have := mul_le_mul_of_nonneg_left hνδ (abs_nonneg a)
                linarith
            _ = R₀ / 2 := hδR
        have h6 := hbound g ν s (G g x) θ hν h4 h5 k hk
        have h7 : wave k (⟪ν, G g x⟫ + θ) = wave k s * wave k (⟪ν, G g x⟫ + θ - s) := by
          rw [← wave_add]
          congr 1
          ring
        have h8 : κ s * (wave k s * freeWave s f (G g x)) -
            κ s * (ε g * wave k (⟪ν, G g x⟫ + θ)) = κ s * (wave k s *
              (freeWave s f (G g x) - ε g * wave k (⟪ν, G g x⟫ + θ - s))) := by
          rw [h7]
          ring
        rw [h8, norm_mul, norm_mul, norm_wave, one_mul]
        exact mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hsκ]
    refine (norm_integral_le_of_norm_le (hκi.norm.mul_const _) (ae_of_all _ hpt)).trans_eq ?_
    rw [integral_mul_const, mul_div_assoc]
  have hsum : ε₀ * (imageSign I g₀ * wave k (⟪ν, G g₀ x⟫ + θ)) =
      ∑ g, imageSign I g * (ε g * wave k (⟪ν, G g x⟫ + θ)) := by
    rw [Finset.sum_eq_single g₀ (fun g _ hg => by simp [ε, hg]) (by simp)]
    simp only [ε, if_true]
    ring
  change ‖gapOp (M.modes e) (timeTest κ k) f x -
    ε₀ * (imageSign I g₀ * wave k (⟪ν, G g₀ x⟫ + θ))‖ ≤ _
  rw [hgap, hsum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  rw [← mul_sub, norm_mul]
  have h2 : ‖imageSign I g‖ = 1 := by
    unfold imageSign
    rcases Int.units_eq_one_or (I.sign g) with h | h <;> simp [h]
  rw [h2, one_mul]
  exact hone g

end HearingTetrahedra.Wave.RowEvaluation
