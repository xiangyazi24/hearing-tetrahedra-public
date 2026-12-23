import HearingTetrahedra.LowContactFormula.PoleDivision
import HearingTetrahedra.LowContactFormula.SingletonNumerator

/-!
# The pole of the symmetric density at the wall of the first label

The density of the three labels at a transverse displacement and its value at the opposite
displacement have the same simple pole along the wall of the first label.  The numerator is the
density of the other two labels along the wall.
-/

noncomputable section

open Finset Filter
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.LowContactFormula

open TetraGram GermFormula.BlockAmplitude

variable {a : Fin 4 → Point} {e : Fin 2 → Point} {α : Fin 3 → ℝ}

/-- The density of the three labels at a place of the transverse plane. -/
def planeDensity (a : Fin 4 → Point) (e : Fin 2 → Point) (z : ℝ × ℝ) : ℝ :=
  blockDensity 0 (triple a) (tripleDrift a (frameShift e (unitShift a z)))

/-- The displacement is odd in the place. -/
theorem frameShift_neg (a : Fin 4 → Point) (e : Fin 2 → Point) (z : ℝ × ℝ) :
    frameShift e (unitShift a (-z)) = -frameShift e (unitShift a z) := by
  simp only [frameShift, unitShift, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_smul]
  abel

/-- The change of units is continuous. -/
theorem continuous_unitShift (a : Fin 4 → Point) : Continuous (unitShift a) := by
  unfold unitShift
  fun_prop

/-- The exponent of a label in terms of the distance from its wall. -/
theorem TripleFrame.exponent_eq (F : TripleFrame a e α)
    (hm : ∀ i, 0 < gramMinor (a 0) (triple a i)) (z : ℝ × ℝ) (i : Fin 3) :
    tripleExcess a i + 2 * ⟪frameShift e (unitShift a z), triple a i⟫ =
      -(√(gramMinor (a 0) (triple a i)) *
        (tripleWall a i - (z.1 * Real.cos (α i) + z.2 * Real.sin (α i)))) := by
  have hs := (Real.sqrt_pos.mpr (hm i)).ne'
  rw [F.inner_shift, tripleWall]
  field_simp
  ring

/-- A place strictly between the walls of a label. -/
theorem TripleFrame.between (F : TripleFrame a e α)
    (hm : ∀ i, 0 < gramMinor (a 0) (triple a i)) {z : ℝ × ℝ} {i : Fin 3}
    (h : |z.1 * Real.cos (α i) + z.2 * Real.sin (α i)| < tripleWall a i) :
    |2 * ⟪frameShift e (unitShift a z), triple a i⟫| < -tripleExcess a i := by
  have hs := Real.sqrt_pos.mpr (hm i)
  rw [F.inner_shift, abs_mul, abs_of_pos hs]
  rwa [tripleWall, lt_div_iff₀' hs] at h

/-- Cancellation of the common factor. -/
private theorem cancel_factor {E D : ℝ} {w G : ℂ} (hE : E < 0)
    (h₁ : G = (((1 - Real.exp E) * D : ℝ) : ℂ)) (h₂ : G = ((1 - Real.exp E : ℝ) : ℂ) * w) :
    (D : ℂ) = w := by
  have h3 : ((1 - Real.exp E : ℝ) : ℂ) ≠ 0 := by
    have := Real.exp_lt_one_iff.mpr hE
    exact_mod_cast (sub_pos.mpr this).ne'
  rw [h₁, Complex.ofReal_mul] at h₂
  exact mul_left_cancel₀ h3 h₂

/-- **The pole of the symmetric density at the wall of the first label.** -/
theorem exists_first_pole (hr : PlanarRecordLimit) (hk : PlanarKernelLimit)
    (F : TripleFrame a e α) (hA : a 0 ≠ 0) (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (hm : ∀ i, 0 < gramMinor (a 0) (triple a i)) (m₂ : 0 < gramMinor (a 2) (a 3))
    (hd : 0 < tripleWall a 0) (h : ∀ i ≠ 0, |tripleWall a 0 * Real.cos (α 0) * Real.cos (α i) +
      tripleWall a 0 * Real.sin (α 0) * Real.sin (α i)| < tripleWall a i) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ g : ℂ × ℂ → ℂ,
      AnalyticAt ℂ g ((tripleWall a 0 * Real.cos (α 0) : ℝ),
        (tripleWall a 0 * Real.sin (α 0) : ℝ)) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (tripleWall a 0 * Real.cos (α 0), tripleWall a 0 * Real.sin (α 0)),
        z.1 * Real.cos (α 0) + z.2 * Real.sin (α 0) < tripleWall a 0 →
          ((planeDensity a e z + planeDensity a e (-z) : ℝ) : ℂ) =
            ((4 * (‖a 1‖ ^ 2 * √(gramMinor (a 2) (a 3)) / √(gramMinor (a 0) (a 1)) *
              pairDensity (a 2) (a 3) (√(keyOffset (a 0) (a 1) (a 2) (a 3)) +
                ε * √(keySlope (a 0) (a 1) (a 2) (a 3)) *
                  (z.2 * Real.cos (α 0) - z.1 * Real.sin (α 0)))) /
              (tripleWall a 0 - (z.1 * Real.cos (α 0) + z.2 * Real.sin (α 0))) : ℝ) : ℂ) +
            g (z.1, z.2) := by
  obtain ⟨ε, hε, hnum⟩ := exists_wall_numerator F hA ha hm m₂
  refine ⟨ε, hε, ?_⟩
  set d := tripleWall a 0 with hddef
  set z₀ : ℝ × ℝ := (d * Real.cos (α 0), d * Real.sin (α 0)) with hz₀
  have hs := Real.sqrt_pos.mpr (hm 0)
  set c := √(gramMinor (a 0) (triple a 0)) with hcdef
  have hz₀d : z₀.1 * Real.cos (α 0) + z₀.2 * Real.sin (α 0) = d := by
    simp only [z₀]
    linear_combination d * Real.cos_sq_add_sin_sq (α 0)
  have hE (z : ℝ × ℝ) : tripleExcess a 0 + 2 * ⟪frameShift e (unitShift a z), triple a 0⟫ =
      -(c * (d - (z.1 * Real.cos (α 0) + z.2 * Real.sin (α 0)))) := F.exponent_eq hm z 0
  have hE' (z : ℝ × ℝ) : tripleExcess a 0 - 2 * ⟪frameShift e (unitShift a (-z)), triple a 0⟫ =
      -(c * (d - (z.1 * Real.cos (α 0) + z.2 * Real.sin (α 0)))) := by
    rw [frameShift_neg, inner_neg_left, mul_neg, sub_neg_eq_add, hE]
  have hneg : tripleExcess a 0 < 0 := by
    have h1 : 0 < -tripleExcess a 0 := by
      have h2 : 0 < -tripleExcess a 0 / c := hd
      rwa [lt_div_iff₀ hs, zero_mul] at h2
    linarith
  have hbet (i : Fin 3) (hi : i ≠ 0) :
      |2 * ⟪frameShift e (unitShift a z₀), triple a i⟫| < -tripleExcess a i :=
    F.between hm (h i hi)
  have hbet' (i : Fin 3) (hi : i ≠ 0) :
      |2 * ⟪frameShift e (unitShift a (-z₀)), triple a i⟫| < -tripleExcess a i := by
    rw [frameShift_neg, inner_neg_left, mul_neg, abs_neg]
    exact hbet i hi
  let N : ℝ → ℝ := fun t => ‖a 1‖ ^ 2 * (2 * √(gramMinor (a 2) (a 3)) * pairDensity (a 2) (a 3)
    (√(keyOffset (a 0) (a 1) (a 2) (a 3)) + ε * √(keySlope (a 0) (a 1) (a 2) (a 3)) * t))
  obtain ⟨G₁, hG₁, w₁⟩ := exists_first_wall hr hk ha ha0 m₂ F.orthonormal F.perp
    (x₀ := unitShift a z₀) (by rw [hE, hz₀d]; ring) hneg hbet
  obtain ⟨G₂, hG₂, w₂⟩ := exists_first_wall_neg hr hk ha ha0 m₂ F.orthonormal F.perp
    (x₀ := unitShift a (-z₀)) (by rw [hE', hz₀d]; ring) hneg hbet'
  have hcont := (continuous_unitShift a).tendsto z₀
  have hcont' := ((continuous_unitShift a).comp continuous_neg).tendsto z₀
  have w₁' := hcont.eventually w₁
  have w₂' := hcont'.eventually w₂
  -- the two functions in the units of the plane
  let s₁ : ℂ × ℂ → ℂ × ℂ := fun z => ((‖a 0‖ / 2 : ℝ) * z.1, (‖a 0‖ / 2 : ℝ) * z.2)
  let s₂ : ℂ × ℂ → ℂ × ℂ := fun z => ((‖a 0‖ / 2 : ℝ) * -z.1, (‖a 0‖ / 2 : ℝ) * -z.2)
  have a₁ (z) : AnalyticAt ℂ s₁ z :=
    (analyticAt_const.mul analyticAt_fst).prod (analyticAt_const.mul analyticAt_snd)
  have a₂ (z) : AnalyticAt ℂ s₂ z :=
    (analyticAt_const.mul analyticAt_fst.neg).prod (analyticAt_const.mul analyticAt_snd.neg)
  have e₁ (z : ℝ × ℝ) : s₁ (z.1, z.2) =
      (((unitShift a z).1 : ℂ), ((unitShift a z).2 : ℂ)) := by
    simp only [s₁, unitShift]
    push_cast
    rfl
  have e₂ (z : ℝ × ℝ) : s₂ (z.1, z.2) =
      (((unitShift a (-z)).1 : ℂ), ((unitShift a (-z)).2 : ℂ)) := by
    simp only [s₂, unitShift, Prod.fst_neg, Prod.snd_neg]
    push_cast
    rfl
  have A₁ : AnalyticAt ℂ (fun z => G₁ (s₁ z)) (z₀.1, z₀.2) :=
    AnalyticAt.fun_comp (g := G₁) (by rw [e₁]; exact hG₁) (a₁ _)
  have A₂ : AnalyticAt ℂ (fun z => G₂ (s₂ z)) (z₀.1, z₀.2) :=
    AnalyticAt.fun_comp (g := G₂) (by rw [e₂]; exact hG₂) (a₂ _)
  obtain ⟨g₁, hg₁, p₁⟩ := exists_pole_part A₁ hs hz₀d (N := N) (w₁'.mono fun z hz hwall => by
    rw [e₁, hz.2 (by rw [hE, hwall]; ring), hnum z hwall])
  obtain ⟨g₂, hg₂, p₂⟩ := exists_pole_part A₂ hs hz₀d (N := N) (w₂'.mono fun z hz hwall => by
    rw [e₂]
    refine (hz.2 (by simp only [Function.comp_apply]; rw [hE', hwall]; ring)).trans ?_
    simp only [Function.comp_apply]
    rw [frameShift_neg, neg_neg, hnum z hwall])
  refine ⟨fun z => g₁ z + g₂ z, hg₁.add hg₂, ?_⟩
  filter_upwards [w₁', w₂', p₁, p₂] with z k₁ k₂ q₁ q₂ hlt
  have hδ : 0 < d - (z.1 * Real.cos (α 0) + z.2 * Real.sin (α 0)) := sub_pos.mpr hlt
  have hneg' : -(c * (d - (z.1 * Real.cos (α 0) + z.2 * Real.sin (α 0)))) < 0 :=
    neg_lt_zero.mpr (mul_pos hs hδ)
  have r₁ := (k₁.1 (by rw [hE]; exact hneg')).2
  have r₂ := (k₂.1 (by simp only [Function.comp_apply]; rw [hE']; exact hneg')).2
  simp only [Function.comp_apply] at r₂
  rw [hE, ← e₁] at r₁
  rw [hE', ← e₂] at r₂
  have u₁ := cancel_factor hneg' r₁ (q₁ hlt)
  have u₂ := cancel_factor hneg' r₂ (q₂ hlt)
  rw [Complex.ofReal_add, planeDensity, planeDensity, u₁, u₂]
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hv : ∀ x : ℝ, 2 * (N x / (c * (d - (z.1 * Real.cos (α 0) + z.2 * Real.sin (α 0))))) =
      4 * (‖a 1‖ ^ 2 * √(gramMinor (a 2) (a 3)) / √(gramMinor (a 0) (a 1)) *
        pairDensity (a 2) (a 3) (√(keyOffset (a 0) (a 1) (a 2) (a 3)) +
          ε * √(keySlope (a 0) (a 1) (a 2) (a 3)) * x)) /
            (d - (z.1 * Real.cos (α 0) + z.2 * Real.sin (α 0))) := by
    intro x
    have h1 : √(gramMinor (a 0) (a 1)) = c := rfl
    simp only [N]
    rw [h1]
    field_simp
    ring
  rw [← hv, Complex.ofReal_mul]
  push_cast
  ring

end HearingTetrahedra.LowContactFormula
