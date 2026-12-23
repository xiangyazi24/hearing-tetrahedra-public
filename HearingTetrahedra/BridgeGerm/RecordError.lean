import HearingTetrahedra.BridgeGerm.CellOverlap
import HearingTetrahedra.BridgeGerm.WindowRecord
import HearingTetrahedra.BridgeGerm.RecordIncrements

/-!
# The amplitude of record increments and the error of localization

The amplitude of a choice of anchors is the expected product of record increments divided by the
exponential moment at the anchors.  It is bounded uniformly.  At nearly maximal anchors which stay
away from the ends, replacing record increments by local ones changes it by an amount that is
exponentially small in the window length.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- The normalized expected product of record increments. -/
def amplitude (N : ℕ) (a : I → V) (t : I → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-rate N a t)) *
    ∫⁻ ω, ∏ i, record (fun j => cell N (a i) j ω) (t i) ∂bridgeProb V

/-- The expected product of record increments is the exponential moment times the amplitude. -/
theorem lintegral_prod_record_eq (N : ℕ) (a : I → V) (t : I → ℕ) :
    ∫⁻ ω, ∏ i, record (fun j => cell N (a i) j ω) (t i) ∂bridgeProb V =
      ENNReal.ofReal (Real.exp (rate N a t)) * amplitude N a t := by
  rw [amplitude, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  simp

/-- The amplitude is at most the local amplitude. -/
theorem amplitude_le_localAmplitude {K N : ℕ} (a : I → V) {t : I → ℕ} (ht : ∀ i, K ≤ t i) :
    amplitude N a t ≤ localAmplitude K N a t := by
  have h : localAmplitude K N a t = ENNReal.ofReal (Real.exp (-rate N a t)) *
      ∫⁻ ω, ∏ i, localRecord K (fun j => cell N (a i) j ω) (t i) ∂bridgeProb V := by
    rw [lintegral_prod_localRecord _ a ht, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    simp
  rw [h]
  exact mul_le_mul_right (lintegral_mono fun ω => Finset.prod_le_prod' fun i _ =>
    record_le_localRecord K _ _) _

/-- The parabola at a distance is at least half the distance to the nearer end. -/
theorem exp_parabola_le {c d N : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hdN : d ≤ N) (hN : 0 < N) :
    Real.exp (-(c * (d - d ^ 2 / N))) ≤
      Real.exp (-(c / 2 * d)) + Real.exp (-(c / 2 * (N - d))) := by
  have h : d - d ^ 2 / N = d * (N - d) / N := by
    field_simp
  rcases le_total d (N / 2) with h1 | h1
  · refine le_trans (Real.exp_le_exp.mpr ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
    have h2 : d / 2 ≤ d - d ^ 2 / N := by
      rw [h, le_div_iff₀ hN]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hc]
  · refine le_trans (Real.exp_le_exp.mpr ?_) (le_add_of_nonneg_left (Real.exp_pos _).le)
    have h2 : (N - d) / 2 ≤ d - d ^ 2 / N := by
      rw [h, le_div_iff₀ hN]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hc]

/-- The sum of the overlap factors over distant predecessors is exponentially small. -/
theorem sum_overlap_le {c : ℝ} (hc : 0 < c) {K N t : ℕ} (hK : K ≤ t) (hN : t + K < N) :
    ∑ k ∈ Finset.range (t - K), Real.exp (-(c * (|(t : ℝ) - k| - ((t : ℝ) - k) ^ 2 / N))) ≤
      2 * (Real.exp (-(c / 2)) ^ K * (1 - Real.exp (-(c / 2)))⁻¹) := by
  set r := Real.exp (-(c / 2)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpow (m : ℕ) : Real.exp (-(c / 2 * m)) = r ^ m := by
    rw [hr, ← Real.exp_nat_mul]
    congr 1
    ring
  have hgeom (m : ℕ) : ∑ k ∈ Finset.range m, r ^ k ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun k _ => pow_nonneg hr0 k
  have hterm (k : ℕ) (hk : k ∈ Finset.range (t - K)) :
      Real.exp (-(c * (|(t : ℝ) - k| - ((t : ℝ) - k) ^ 2 / N))) ≤
        r ^ K * r ^ (t - K - 1 - k) + r ^ K * r ^ k := by
    have hk' := Finset.mem_range.mp hk
    have hkt : (k : ℝ) ≤ t := by exact_mod_cast (by omega : k ≤ t)
    have htN : (t : ℝ) ≤ N := by exact_mod_cast (by omega : t ≤ N)
    rw [abs_of_nonneg (by linarith)]
    refine (exp_parabola_le hc.le (by linarith) (by linarith [k.cast_nonneg (α := ℝ)]) hN0).trans
      (add_le_add ?_ ?_)
    · rw [← Nat.cast_sub (by omega : k ≤ t), hpow, ← pow_add]
      exact pow_le_pow_of_le_one hr0 hr1.le (by omega)
    · have e : (N : ℝ) - ((t : ℝ) - k) = ((N - t + k : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : t ≤ N)]
        ring
      rw [e, hpow, ← pow_add]
      exact pow_le_pow_of_le_one hr0 hr1.le (by omega)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_reflect (fun k => r ^ k) (t - K), ← two_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgeom _) (pow_nonneg hr0 K))
    zero_le_two

variable [MeasurableSpace V] [BorelSpace V]

/-- The amplitude is bounded uniformly in the length and the anchors. -/
theorem exists_amplitude_le (a : I → V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (N : ℕ) (t : I → ℕ), (∀ i, t i < N) → amplitude N a t ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_prod_cell_le a
  refine ⟨C, hC, fun N t ht => ?_⟩
  have h1 : ∫⁻ ω, ∏ i, record (fun j => cell N (a i) j ω) (t i) ∂bridgeProb V ≤
      C * ENNReal.ofReal (Real.exp (rate N a t)) :=
    (lintegral_mono fun ω => Finset.prod_le_prod' fun i _ => record_le _ _).trans (h N t ht)
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  simp

/-- At nearly maximal anchors away from the ends the local amplitude exceeds the amplitude by an
amount exponentially small in the window length. -/
theorem exists_localAmplitude_le (a : I → V) (ha : ∀ i, a i ≠ 0) (D : ℝ) :
    ∃ (C : ℝ≥0∞) (r : ℝ), C ≠ ⊤ ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ (K N : ℕ) (t : I → ℕ) (F : ℝ), (∀ i, K ≤ t i ∧ t i + K < N) →
        (∀ s : I → ℕ, (∀ i, s i < N) → rate N a s ≤ F) → F - D ≤ rate N a t →
          localAmplitude K N a t ≤ amplitude N a t + C * ENNReal.ofReal (r ^ K) := by
  classical
  obtain ⟨C, hC, hover⟩ := exists_lintegral_overlap_le a
  rcases isEmpty_or_nonempty I with hI | hI
  · refine ⟨0, 0, ENNReal.zero_ne_top, le_rfl, zero_lt_one, fun K N t F _ _ _ => ?_⟩
    simp [localAmplitude, amplitude, rate, score]
  obtain ⟨i0, hi0⟩ := Finite.exists_min fun i => ‖a i‖
  let c : ℝ := ‖a i0‖ ^ 2 / 4
  have hc : 0 < c := by
    have := norm_pos_iff.mpr (ha i0)
    positivity
  let r := Real.exp (-(c / 2))
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨Fintype.card I * (C * ENNReal.ofReal (Real.exp D * (2 * (1 - r)⁻¹))), r,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top),
    (Real.exp_pos _).le, hr1, fun K N t F ht hF hD => ?_⟩
  have htN (i : I) : t i < N := by have := ht i; omega
  let E : I → ℕ → ℝ≥0∞ := fun i k => ∫⁻ ω, min (cell N (a i) (t i) ω) (cell N (a i) k ω) *
    ∏ l ∈ Finset.univ.erase i, cell N (a l) (t l) ω ∂bridgeProb V
  have hE (i : I) (k : ℕ) (hk : k ∈ Finset.range (t i - K)) : E i k ≤
      C * ENNReal.ofReal (Real.exp (rate N a t + D) *
        Real.exp (-(c * (|(t i : ℝ) - k| - ((t i : ℝ) - k) ^ 2 / N)))) := by
    have hk' := Finset.mem_range.mp hk
    have hkN : k < N := by have := htN i; omega
    refine (hover N t i k htN hkN).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : rate N a (Function.update t i k) ≤ F := hF _ fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact htN j
    have h2 := hF t htN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt hkN
    have hkt : (k : ℝ) ≤ t i := by exact_mod_cast (by omega : k ≤ t i)
    have htN' : (t i : ℝ) ≤ N := by exact_mod_cast (htN i).le
    have h3 : 0 ≤ |(t i : ℝ) - k| - ((t i : ℝ) - k) ^ 2 / N := by
      rw [abs_of_nonneg (by linarith), sub_nonneg, div_le_iff₀ hN0, sq]
      exact mul_le_mul_of_nonneg_left (by linarith [k.cast_nonneg (α := ℝ)]) (by linarith)
    have h4 : c ≤ ‖a i‖ ^ 2 / 4 := by
      have := pow_le_pow_left₀ (norm_nonneg (a i0)) (hi0 i) 2
      simp only [c]
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 h3
    change (rate N a t + rate N a (Function.update t i k)) / 2 - _ ≤ _
    linarith
  have hsum (i : I) : ∑ k ∈ Finset.range (t i - K), E i k ≤
      C * ENNReal.ofReal (Real.exp (rate N a t + D) * (2 * (r ^ K * (1 - r)⁻¹))) := by
    refine (Finset.sum_le_sum (hE i)).trans ?_
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity,
      ← Finset.mul_sum]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (sum_overlap_le hc (ht i).1 (ht i).2) (Real.exp_pos _).le)) _
  have hm (i : I) (k : ℕ) : Measurable (cell (V := V) N (a i) k) := measurable_cell _ _ _
  have hmain : ∫⁻ ω, ∏ i, localRecord K (fun j => cell N (a i) j ω) (t i) ∂bridgeProb V ≤
      ∫⁻ ω, ∏ i, record (fun j => cell N (a i) j ω) (t i) ∂bridgeProb V +
        ∑ i, ∑ k ∈ Finset.range (t i - K), E i k := by
    have hmE (i : I) (k : ℕ) : Measurable fun ω =>
        min (cell N (a i) (t i) ω) (cell N (a i) k ω) *
          ∏ l ∈ Finset.univ.erase i, cell N (a l) (t l) ω :=
      ((hm i _).min (hm i k)).mul (Finset.measurable_fun_prod _ fun l _ => hm l _)
    refine (lintegral_mono fun ω => prod_localRecord_le K (fun i j => cell N (a i) j ω) t).trans
      (le_of_eq ?_)
    rw [lintegral_add_left (Finset.measurable_fun_prod _ fun i _ => measurable_record (hm i) _),
      lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun k _ => hmE i k]
    congr 1
    exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ fun k _ => hmE i k
  rw [lintegral_prod_localRecord _ a fun i => (ht i).1] at hmain
  have hcancel : ENNReal.ofReal (Real.exp (-rate N a t)) *
      (ENNReal.ofReal (Real.exp (rate N a t)) * localAmplitude K N a t) =
        localAmplitude K N a t := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  rw [← hcancel]
  refine (mul_le_mul_right hmain _).trans ?_
  rw [mul_add, amplitude]
  refine add_le_add le_rfl ?_
  refine (mul_le_mul_right (Finset.sum_le_sum fun i _ => hsum i) _).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h6 : ENNReal.ofReal (Real.exp (-rate N a t)) *
      ENNReal.ofReal (Real.exp (rate N a t + D) * (2 * (r ^ K * (1 - r)⁻¹))) =
        ENNReal.ofReal (Real.exp D * (2 * (1 - r)⁻¹)) * ENNReal.ofReal (r ^ K) := by
    have h7 : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← mul_assoc, ← Real.exp_add, neg_add_cancel_left]
    congr 1
    ring
  rw [mul_left_comm, mul_left_comm _ C, h6]
  ring

end HearingTetrahedra.BridgeGerm
