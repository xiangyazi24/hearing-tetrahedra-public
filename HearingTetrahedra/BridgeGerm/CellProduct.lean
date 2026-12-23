import HearingTetrahedra.BridgeGerm.WindowVectors

/-!
# Products of cell suprema

The expected product of exponential suprema over unit cells is compared with the exponential moment
at the left ends of the cells.  Tilting by the latter shifts the increments inside each cell by a
bounded amount, so the comparison constant depends only on the directions.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The covariance of a bridge value with an increment of length at most one is bounded. -/
theorem abs_inner_pathVector_sub_le {N r s q : ℝ} (hN : 0 < N) (hr : r ∈ Set.Icc 0 N)
    (hs : 0 ≤ s) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hsq : s + q ≤ N) (y x : V) :
    |⟪pathVector N r y, pathVector N (s + q) x - pathVector N s x⟫| ≤ 2 * (‖y‖ * ‖x‖) := by
  have h1 : s + q ∈ Set.Icc (0 : ℝ) N := ⟨by linarith, hsq⟩
  have h2 : s ∈ Set.Icc (0 : ℝ) N := ⟨hs, by linarith⟩
  rw [inner_sub_right, inner_pathVector hN hr h1, inner_pathVector hN hr h2, ← sub_mul, abs_mul]
  refine mul_le_mul ?_ (abs_real_inner_le_norm y x) (abs_nonneg _) two_pos.le
  have h3 : 0 ≤ r / N := div_nonneg hr.1 hN.le
  have h4 : r / N ≤ 1 := (div_le_one hN).mpr hr.2
  have h5 : r * (s + q) / N = r / N * s + r / N * q := by ring
  have h6 : r * s / N = r / N * s := by ring
  have h7 : 0 ≤ r / N * q := mul_nonneg h3 hq
  have h8 : r / N * q ≤ 1 := mul_le_one₀ h4 hq hq1
  have h9 : 0 ≤ min r (s + q) - min r s := sub_nonneg.mpr (min_le_min le_rfl (by linarith))
  have h10 : min r (s + q) - min r s ≤ 1 := by
    rcases le_total r s with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right h]
      linarith [min_le_right r (s + q)]
  rw [h5, h6, abs_le]
  constructor <;> linarith

/-- A tilt which changes a functional by at most a factor. -/
theorem lintegral_exp_mul_le {ι H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Countable κ] (b : HilbertBasis ι ℝ H) (h : H) (k : κ → H) {F : (κ → ℝ) → ℝ≥0∞}
    (hF : Measurable F) {c : ℝ≥0∞} (hc : ∀ y, F (fun p => y p + ⟪h, k p⟫) ≤ c * F y) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (noise b h ω)) * F (fun p => noise b (k p) ω) ∂coordLaw ι ≤
      ENNReal.ofReal (Real.exp (‖h‖ ^ 2 / 2)) *
        (c * ∫⁻ ω, F (fun p => noise b (k p) ω) ∂coordLaw ι) := by
  have hkm : Measurable fun ω => F (fun p => noise b (k p) ω) :=
    hF.comp (measurable_pi_lambda _ fun p => measurable_noise _ _)
  rw [lintegral_exp_noise_mul b h k hF, ← lintegral_const_mul c hkm]
  exact mul_le_mul_right (lintegral_mono fun ω => hc _) _

/-- The product over finitely many rows of the suprema of exponentials. -/
def supProduct {L κ : Type*} [Fintype L] (y : L × κ → ℝ) : ℝ≥0∞ :=
  ∏ l, ⨆ q, ENNReal.ofReal (Real.exp (y (l, q)))

/-- The product of suprema is measurable. -/
theorem measurable_supProduct {L κ : Type*} [Fintype L] [Countable κ] :
    Measurable (supProduct (L := L) (κ := κ)) :=
  Finset.measurable_fun_prod _ fun l _ => Measurable.iSup fun q =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_pi_apply (l, q)))

/-- A bounded shift changes the product of suprema by at most a factor. -/
theorem supProduct_shift_le {L κ : Type*} [Fintype L] (y u : L × κ → ℝ) {B : L → ℝ}
    (hB : ∀ p, u p ≤ B p.1) :
    supProduct (fun p => y p + u p) ≤ (∏ l, ENNReal.ofReal (Real.exp (B l))) * supProduct y := by
  rw [supProduct, supProduct, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun l _ => iSup_le fun q => ?_
  rw [add_comm, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hB (l, q))))
    (le_iSup (fun q => ENNReal.ofReal (Real.exp (y (l, q)))) q)

/-- The value at a finite sum of representing vectors. -/
theorem ae_noise_sum {ι H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype L]
    (b : HilbertBasis ι ℝ H) (h : L → H) :
    ∀ᵐ ω ∂coordLaw ι, noise b (∑ l, h l) ω = ∑ l, noise b (h l) ω := by
  have h1 := noise_sum b Finset.univ (fun _ : L => (1 : ℝ)) h
  simp only [one_smul, one_mul] at h1
  exact h1

/-- The representing vectors of the increments inside unit cells. -/
def cellVector {L : Type*} (N : ℝ) (c : L → V) (s : L → ℕ) (p : L × UnitTime) : TimeSpace V :=
  pathVector N (s p.1 + (p.2 : ℚ)) (c p.1) - pathVector N (s p.1) (c p.1)

/-- A product of cell suprema is the exponential of the values at the left ends times the
suprema of the exponential increments. -/
theorem ae_prod_cell_eq {L : Type*} [Fintype L] (N : ℝ) (c : L → V) (s : L → ℕ) :
    ∀ᵐ ω ∂bridgeProb V, ∏ l, cell N (c l) (s l) ω =
      ENNReal.ofReal (Real.exp (noise (timeBasis V) (∑ l, pathVector N (s l) (c l)) ω)) *
        supProduct (fun p => noise (timeBasis V) (cellVector N c s p) ω) := by
  have hk : ∀ᵐ ω ∂bridgeProb V, ∀ p : L × UnitTime,
      noise (timeBasis V) (cellVector N c s p) ω =
        value N (c p.1) (s p.1 + (p.2 : ℚ)) ω - value N (c p.1) (s p.1) ω :=
    have := Finite.to_countable (α := L)
    ae_all_iff.mpr fun p => noise_sub (timeBasis V) _ _
  filter_upwards [hk, ae_noise_sum (timeBasis V) fun l => pathVector N (s l) (c l)] with ω h1 h2
  rw [h2, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  simp only [supProduct, h1]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [cell, ENNReal.mul_iSup]
  refine iSup_congr fun q => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  change _ = ENNReal.ofReal (Real.exp (value N (c l) (s l) ω + _))
  rw [add_sub_cancel]

variable [MeasurableSpace V] [BorelSpace V]

/-- The product of cell suprema has, up to a constant, the exponential moment at the left ends. -/
theorem exists_lintegral_prod_cell_le {L : Type*} [Fintype L] (c : L → V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (N : ℕ) (s : L → ℕ), (∀ l, s l < N) →
      ∫⁻ ω, ∏ l, cell N (c l) (s l) ω ∂bridgeProb V ≤
        C * ENNReal.ofReal (Real.exp (‖∑ l, pathVector N (s l) (c l)‖ ^ 2 / 2)) := by
  obtain ⟨D, hD, hDle⟩ := exists_lintegral_prod_iSup_exp_noise_le c
  let B : L → ℝ := fun l => ∑ m, 2 * (‖c m‖ * ‖c l‖)
  refine ⟨(∏ l, ENNReal.ofReal (Real.exp (B l))) * D,
    ENNReal.mul_ne_top (ENNReal.prod_ne_top fun l _ => ENNReal.ofReal_ne_top) hD, fun N s hs => ?_⟩
  have hq0 (q : UnitTime) : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2.1
  have hq1 (q : UnitTime) : ((q : ℚ) : ℝ) ≤ 1 := by exact_mod_cast q.2.2.le
  have hN (l : L) : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt (hs l)
  have hsN (l : L) : (s l : ℝ) + 1 ≤ N := by exact_mod_cast hs l
  have hsmem (l : L) : (s l : ℝ) ∈ Set.Icc (0 : ℝ) N := ⟨(s l).cast_nonneg, by linarith [hsN l]⟩
  have hB (p : L × UnitTime) :
      ⟪∑ l, pathVector N (s l) (c l), cellVector N c s p⟫ ≤ B p.1 := by
    refine (le_abs_self _).trans ?_
    rw [sum_inner]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ =>
      abs_inner_pathVector_sub_le (hN m) (hsmem m) (hsmem p.1).1 (hq0 p.2) (hq1 p.2)
        (by linarith [hsN p.1, hq1 p.2]) _ _)
  refine (lintegral_congr_ae (ae_prod_cell_eq N c s)).trans_le ?_
  have := Finite.to_countable (α := L)
  refine (lintegral_exp_mul_le (timeBasis V) _ (cellVector N c s) measurable_supProduct
    fun y => supProduct_shift_le y _ hB).trans ?_
  rw [mul_comm]
  refine mul_le_mul_left (mul_le_mul_right ?_ _) _
  refine hDle (1 / N) (fun l q => cellVector N c s (l, q)) (by positivity) ?_ fun l p q => ?_
  · rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact (div_le_one (by exact_mod_cast h)).mpr (by exact_mod_cast h)
  · have hmem (q : UnitTime) : (s l : ℝ) + (q : ℚ) ∈ Set.Icc (0 : ℝ) N :=
      ⟨by linarith [(hsmem l).1, hq0 q], by linarith [hsN l, hq1 q]⟩
    simp only [cellVector]
    rw [inner_pathVector_increments (hN l) (hsmem l) (hmem p) (hsmem l) (hmem q), overlap_self,
      min_eq_right (hq0 p), min_eq_left (hq0 q)]
    ring

end HearingTetrahedra.BridgeGerm
