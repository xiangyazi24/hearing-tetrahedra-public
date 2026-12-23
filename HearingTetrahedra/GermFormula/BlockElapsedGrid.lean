import HearingTetrahedra.GermFormula.BlockPlanarCrossing
import HearingTetrahedra.BridgeLaw.GridLaw

/-!
# Independent vector increments on a grid of physical elapsed times

Here the samples are taken at times ih, not at times i/n and multiplied
by the square root of a horizon.  This distinction matters when the
same path occurs inside both visit conditions.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude

open MeasureTheory ProbabilityTheory WithLp BridgeLaw
open scoped ENNReal InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def elapsedIncrement (s : ℝ) (n : ℕ) (w : BridgeSpace E) (i : Fin n) : E :=
  motion (((i:ℝ)+1)*s) w - motion ((i:ℝ)*s) w

@[fun_prop] theorem measurable_elapsedIncrement (s : ℝ) (n : ℕ) :
    Measurable (elapsedIncrement (E:=E) s n) :=
  measurable_pi_iff.mpr fun _i => (measurable_motion _).sub (measurable_motion _)

private theorem consecutive_overlap {i j : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    min (((i:ℝ)+1)*s) (((j:ℝ)+1)*s) - min (((i:ℝ)+1)*s) ((j:ℝ)*s) -
      (min ((i:ℝ)*s) (((j:ℝ)+1)*s) - min ((i:ℝ)*s) ((j:ℝ)*s)) =
      if i=j then s else 0 := by
  rcases lt_trichotomy i j with ht | rfl | ht
  · have h : ((i:ℝ)+1)*s ≤ (j:ℝ)*s :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hs
    rw [if_neg ht.ne,min_eq_left (by nlinarith),min_eq_left h,
      min_eq_left (by nlinarith),min_eq_left (by nlinarith)]
    ring
  · simp only [↓reduceIte,min_self,min_eq_right (show (i:ℝ)*s ≤ ((i:ℝ)+1)*s by nlinarith),
      min_eq_left (show (i:ℝ)*s ≤ ((i:ℝ)+1)*s by nlinarith)]
    ring
  · have h : ((j:ℝ)+1)*s ≤ (i:ℝ)*s :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hs
    rw [if_neg ht.ne',min_eq_right (by nlinarith),min_eq_right (by nlinarith),
      min_eq_right h,min_eq_right (by nlinarith)]
    ring

/-- Product law on (unscaled) spatial increments. -/
theorem map_elapsedIncrement {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (bridgeProb E).map (elapsedIncrement s n) =
      Measure.pi fun _ : Fin n => gaussMeasure E s := by
  classical
  have := isProbabilityMeasure_gaussMeasure (V:=E) hs
  have hG := measurable_elapsedIncrement (E:=E) s n
  have : IsProbabilityMeasure ((bridgeProb E).map (elapsedIncrement s n)) :=
    Measure.isProbabilityMeasure_map hG.aemeasurable
  apply (MeasurableEquiv.toLp 2 (Fin n → E)).map_measurableEquiv_injective
  have hT : Measurable (toLp 2 : (Fin n → E) → PiLp 2 fun _ : Fin n => E) :=
    (MeasurableEquiv.toLp 2 (Fin n → E)).measurable
  rw [MeasurableEquiv.coe_toLp]
  have : IsProbabilityMeasure (((bridgeProb E).map (elapsedIncrement s n)).map (toLp 2)) :=
    Measure.isProbabilityMeasure_map hT.aemeasurable
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin n => gaussMeasure E s).map (toLp 2)) :=
    Measure.isProbabilityMeasure_map hT.aemeasurable
  refine Measure.ext_of_charFun (funext fun x => ?_)
  rw [charFun_pi]
  simp_rw [charFun_gaussMeasure hs]
  let inc (i : Fin n) := increment (((i:ℝ)+1)*s) ((i:ℝ)*s) (x i)
  let H : TimeSpace E := ∑ i, inc i
  have hinner : ∀ᵐ w ∂bridgeProb E, ⟪toLp 2 (elapsedIncrement s n w),x⟫_ℝ =
      noise (timeBasis E) H w := by
    have h1 := noise_sum (timeBasis E) Finset.univ (fun _ : Fin n => (1:ℝ)) inc
    have h2 : ∀ᵐ w ∂bridgeProb E, ∀ i : Fin n,
        ⟪elapsedIncrement s n w i,x i⟫_ℝ = noise (timeBasis E) (inc i) w :=
      ae_all_iff.mpr fun i => inner_motion_sub _ _ _
    filter_upwards [h1,h2] with w h3 h4
    simpa [H,PiLp.inner_apply,← h4] using h3.symm
  have hnorm : ‖H‖^2 = ∑ i, 2*(s*‖x i‖^2) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [H,sum_inner,inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hk (a b : Fin n) : ⟪inc a,inc b⟫_ℝ =
        2*(if a.val=b.val then s else 0)*⟪x a,x b⟫_ℝ := by
      unfold inc
      rw [inner_increment (by positivity) (by positivity) (by positivity) (by positivity),
        consecutive_overlap hs.le]
    rw [Finset.sum_eq_single i]
    · rw [hk,if_pos rfl,real_inner_self_eq_norm_sq]
      ring
    · intro j _ hj
      rw [hk,if_neg (fun h => hj (Fin.ext h)),mul_zero,zero_mul]
    · simp
  have hc : AEStronglyMeasurable (fun y : Fin n → E => Complex.exp (⟪toLp 2 y,x⟫_ℝ * Complex.I))
      ((bridgeProb E).map (elapsedIncrement s n)) := Continuous.aestronglyMeasurable (by fun_prop)
  rw [charFun_apply,integral_map hT.aemeasurable (by fun_prop),integral_map hG.aemeasurable hc]
  calc ∫ w, Complex.exp (⟪toLp 2 (elapsedIncrement s n w),x⟫_ℝ * Complex.I) ∂bridgeProb E
      = ∫ w, Complex.exp (noise (timeBasis E) H w * Complex.I) ∂bridgeProb E := by
          apply integral_congr_ae
          filter_upwards [hinner] with w hw
          rw [hw]
    _ = _ := by
      rw [integral_exp_noise,hnorm,← Complex.exp_sum,← Finset.mul_sum]
      congr 1
      push_cast
      rw [Finset.sum_neg_distrib]
      ring

end HearingTetrahedra.GermFormula.BlockAmplitude
