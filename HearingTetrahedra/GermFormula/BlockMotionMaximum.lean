import HearingTetrahedra.GermFormula.BlockDyadicCrossing

/-!
# Exact record payoff of the finite-time scalar maximum

The supremum is over the nested dyadic samples of the unpinned
Gaussian process. Boundedness of those samples uses the already proved
one-direction bridge estimate, not the formula for this maximum.
-/

noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Set Filter MeasureTheory ProbabilityTheory BridgeLaw Real
open scoped ENNReal RealInnerProductSpace

/-- A countable index for all dyadic observations including the terminal
time. The initial value zero is included via the positive part. -/
abbrev Observation := (k : ℕ) × Fin (2^k)

/-- The maximum of the finite-time drifted scalar motion. -/
def motionMax (t : ℝ) (ω : BridgeSpace ℝ) : ℝ :=
  ⨆ j : Observation, max (sample t (2^j.1) j.2 ω) 0

theorem measurable_motionMax (t : ℝ) : Measurable (motionMax t) := by
  apply Measurable.iSup
  intro j
  unfold sample
  fun_prop

theorem motionMax_nonneg (t : ℝ) (ω : BridgeSpace ℝ) : 0 ≤ motionMax t ω :=
  Real.iSup_nonneg fun _ => le_max_right _ _

private theorem sample_bound (t : ℝ) (ht : 0 ≤ t) (ω : BridgeSpace ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hgrid : ∀ k : ℕ, lineGridMax (1:ℝ) (2^k) ω ≤ C)
    (k : ℕ) (i : Fin (2^k)) :
    max (sample t (2^k) i ω) 0 ≤ sqrt t*(C+|motion 1 ω|) := by
  let n : ℕ := 2^k
  let r := ((i:ℝ)+1)/(n:ℝ)
  have hn : 0 < n := pow_pos (by norm_num) _
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
    rw [one_mul]
    exact_mod_cast (show i.val+1 ≤ n from i.isLt)
  have hb : bridge r ω ≤ C := by
    by_cases hj : i.val+1 < n
    · let j : Fin n := ⟨i.val+1,hj⟩
      have htime : (j:ℝ)/n = r := by simp [j,r]
      have h := (le_lineGridMax (1:ℝ) j ω).trans (hgrid k)
      simpa [inner_real,htime] using h
    · have he : i.val+1 = n := by omega
      have he' : (i:ℝ)+1=(n:ℝ) := by exact_mod_cast he
      have htime : r = 1 := by dsimp [r]; rw [he',div_self (by positivity)]
      rw [htime,bridge_one]
      exact hC
  have hb' : motion r ω ≤ C+|motion 1 ω| := by
    have he : bridge r ω = motion r ω-r*motion 1 ω := by rfl
    have hrm : r*motion 1 ω ≤ |motion 1 ω| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hr0).trans
        (mul_le_of_le_one_left (abs_nonneg _) hr1)
    linarith only [hb,he,hrm]
  apply max_le
  · change sqrt t*motion r ω-t*r ≤ _
    exact (sub_le_self _ (mul_nonneg ht hr0)).trans
      (mul_le_mul_of_nonneg_left hb' (sqrt_nonneg _))
  · positivity

private theorem bounded_samples (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂bridgeProb ℝ, BddAbove (range
      (fun j : Observation => max (sample t (2^j.1) j.2 ω) 0)) := by
  filter_upwards [ae_bddAbove_unit (a := (1:ℝ)) (by simp)] with ω hw
  obtain ⟨C,hC⟩ := hw
  refine ⟨sqrt t*(max C 0+|motion 1 ω|),?_⟩
  rintro _ ⟨j,rfl⟩
  exact sample_bound t ht ω (max C 0) (le_max_right _ _)
    (fun k => (hC (mem_range_self k)).trans (le_max_left _ _)) j.1 j.2

/-- Strict-level law of the maximum, as an equality of
nonnegative extended measures in exactly the normalization needed for
layer cake. -/
theorem motionMax_tail {t b : ℝ} (ht : 0 < t) (hb : 0 < b) :
    (bridgeProb ℝ) {ω | b < motionMax t ω} = gaussianReal (-t) (endVar t) (Ioi b) +
      ENNReal.ofReal (exp (-b))*gaussianReal t (endVar t) (Ioi b) := by
  have hv : endVar t ≠ 0 := by unfold endVar; exact ne_of_gt (Real.toNNReal_pos.mpr (by positivity))
  have he : (bridgeProb ℝ).real {ω | b < motionMax t ω} =
      (bridgeProb ℝ).real (⋃ k : ℕ, crosses t b (2^k)) := by
    apply measureReal_congr
    filter_upwards [bounded_samples t ht.le] with ω hw
    apply propext
    change (b < ⨆ j : Observation, max (sample t (2^j.1) j.2 ω) 0) ↔
      ω ∈ ⋃ k : ℕ, crosses t b (2^k)
    rw [lt_ciSup_iff hw,mem_iUnion]
    constructor
    · rintro ⟨⟨k,i⟩,hi⟩
      exact ⟨k,i,(lt_max_iff.mp hi).resolve_right (not_lt.mpr hb.le)⟩
    · rintro ⟨k,i,hi⟩
      exact ⟨⟨k,i⟩,lt_of_lt_of_le hi (le_max_left _ _)⟩
  rw [← ofReal_measureReal,he,all_dyadics_gaussian_tail ht hb.le,
    gaussianReal_apply_eq_integral _ hv,gaussianReal_apply_eq_integral _ hv]
  unfold minusPdf plusPdf
  rw [ENNReal.ofReal_add (integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg (exp_nonneg _) (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)),
    ENNReal.ofReal_mul (exp_nonneg _)]

/-- Exact finite-time singleton payoff after the independent unit
exponential backward level has been integrated out. -/
theorem motionMax_record_payoff {u : ℝ} (hu : 0 < u) :
    (∫⁻ ω, ENNReal.ofReal (payoff (motionMax u ω)) ∂bridgeProb ℝ) = ENNReal.ofReal u :=
  singleton_of_reflection_tail _ (measurable_motionMax _).aemeasurable
    (ae_of_all _ (motionMax_nonneg _)) hu (fun _ hb => motionMax_tail hu hb)

end HearingTetrahedra.GermFormula.BlockAmplitude

