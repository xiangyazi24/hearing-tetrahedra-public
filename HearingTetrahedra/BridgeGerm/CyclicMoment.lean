import HearingTetrahedra.BridgeGerm.CellOverlap
import HearingTetrahedra.BridgeGerm.CyclicTurn

/-!
# The exponential moment as a sum over the circle

The exponential moment of the sum of the projected maxima differs from the sum over all places of
the expected products of cyclic record increments by an amount that is exponentially small in the
window length, compared with the maximal exponential.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

/-- Replacing the factors of a product one at a time. -/
theorem prod_le_prod_add {I : Type*} [Fintype I] [DecidableEq I] {A B E U : I → ℝ≥0∞}
    (h : ∀ i, A i ≤ B i + E i) (hA : ∀ i, A i ≤ U i) (hB : ∀ i, B i ≤ U i) :
    ∏ i, A i ≤ ∏ i, B i + ∑ i, E i * ∏ l ∈ Finset.univ.erase i, U l := by
  have key (s : Finset I) : ∏ i ∈ s, A i ≤ ∏ i ∈ s, B i + ∑ i ∈ s, E i * ∏ l ∈ s.erase i, U l := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj,
        Finset.erase_insert hj]
      have h1 : ∑ i ∈ s, E i * ∏ l ∈ (insert j s).erase i, U l =
          U j * ∑ i ∈ s, E i * ∏ l ∈ s.erase i, U l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : j ≠ i := fun h => hj (h ▸ hi)
        rw [Finset.erase_insert_of_ne hij, Finset.prod_insert fun h =>
          hj (Finset.mem_of_mem_erase h), mul_left_comm]
      rw [h1]
      calc A j * ∏ i ∈ s, A i ≤ A j * (∏ i ∈ s, B i + ∑ i ∈ s, E i * ∏ l ∈ s.erase i, U l) :=
            mul_le_mul' le_rfl ih
        _ ≤ (B j + E j) * ∏ i ∈ s, B i + U j * ∑ i ∈ s, E i * ∏ l ∈ s.erase i, U l := by
            rw [mul_add]
            exact add_le_add (mul_le_mul' (h j) le_rfl) (mul_le_mul' (hA j) le_rfl)
        _ ≤ (B j * ∏ i ∈ s, B i + E j * ∏ i ∈ s, U i) +
              U j * ∑ i ∈ s, E i * ∏ l ∈ s.erase i, U l := by
            rw [add_mul]
            gcongr with i _
            exact hB i
        _ = _ := by rw [add_assoc]
  exact key Finset.univ

/-- Distant places on the circle are separated by at least half the distance after the correction
for the length of the circle. -/
theorem half_le_of_cyclicFar {N K j k : ℕ} (hj : j < N) (hk : k < N) (h : CyclicFar N K j k) :
    (K : ℝ) / 2 ≤ |(j : ℝ) - k| - ((j : ℝ) - k) ^ 2 / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt hj
  obtain ⟨h1, h2⟩ := h
  have key {d : ℝ} (hd : K ≤ d) (hd' : d + K ≤ N) : (K : ℝ) / 2 ≤ d - d ^ 2 / N := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have h3 : d - d ^ 2 / N = d * (N - d) / N := by
      field_simp
    rw [h3, le_div_iff₀ hN0]
    rcases le_total d (N / 2) with h4 | h4 <;> nlinarith
  rcases le_or_gt k j with hkj | hkj
  · have h3 : (j + (N - k)) % N = j - k := by
      rw [show j + (N - k) = j - k + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h3] at h1 h2
    have h4 : (k : ℝ) ≤ j := by exact_mod_cast hkj
    rw [abs_of_nonneg (by linarith)]
    refine key ?_ ?_
    · rw [← Nat.cast_sub hkj]
      exact_mod_cast h1
    · rw [← Nat.cast_sub hkj]
      exact_mod_cast h2
  · rw [Nat.mod_eq_of_lt (by omega)] at h1 h2
    have h4 : (j : ℝ) ≤ k := by exact_mod_cast hkj.le
    rw [abs_of_nonpos (by linarith), neg_sub, ← neg_sq, neg_sub]
    refine key ?_ ?_
    · rw [← Nat.cast_sub hkj.le]
      exact_mod_cast (by omega : K ≤ k - j)
    · rw [← Nat.cast_sub hkj.le]
      exact_mod_cast (by omega : k - j + K ≤ N)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- The sum over all places of the products of cyclic increments. -/
theorem sum_cyclicTerm [DecidableEq I] (N K : ℕ) (a : I → V) :
    ∑ t : I → Fin N, cyclicTerm N K a (fun i => t i) =
      ∫⁻ ω, ∏ i, ∑ j ∈ Finset.range N, cyclicRecord N K (fun k => cell N (a i) k ω) j
        ∂bridgeProb V := by
  simp only [cyclicTerm]
  rw [← lintegral_finsetSum _ fun t _ => Finset.measurable_fun_prod _ fun i _ =>
    measurable_cyclicRecord (fun k => measurable_cell _ _ k) N K _]
  refine lintegral_congr fun ω => ?_
  simp_rw [Finset.sum_range]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

variable [MeasurableSpace V] [BorelSpace V]

/-- The products with one minimum over distant places are exponentially small. -/
theorem exists_far_products_le [DecidableEq I] (a : I → V) (ha : ∀ i, a i ≠ 0) :
    ∃ (C : ℝ≥0∞) (c : ℝ), C ≠ ⊤ ∧ 0 < c ∧ ∀ (N K : ℕ) (F : ℝ),
      (∀ s : I → ℕ, (∀ i, s i < N) → rate N a s ≤ F) → ∀ i,
        ∫⁻ ω, farMinima N K (fun j => cell N (a i) j ω) *
          ∏ l ∈ Finset.univ.erase i, ∑ j ∈ Finset.range N, cell N (a l) j ω
            ∂bridgeProb V ≤
          C * N ^ (Fintype.card I + 1) * ENNReal.ofReal (Real.exp (F - c * K)) := by
  classical
  obtain ⟨C, hC, hover⟩ := exists_lintegral_overlap_le a
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨0, 1, ENNReal.zero_ne_top, one_pos, fun _ _ _ _ i => (hI.false i).elim⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_min fun i => ‖a i‖
  have hc : 0 < ‖a i0‖ ^ 2 / 8 := by
    have := norm_pos_iff.mpr (ha i0)
    positivity
  refine ⟨C, _, hC, hc, fun N K F hF i => ?_⟩
  let g (ω : BridgeSpace V) (l : I) (j : ℕ) : ℝ≥0∞ := if l = i then
    ∑ k ∈ (Finset.range N).filter fun k => CyclicFar N K j k,
      min (cell N (a i) j ω) (cell N (a i) k ω) else cell N (a l) j ω
  have hfar (ω : BridgeSpace V) : farMinima N K (fun j => cell N (a i) j ω) =
      ∑ j ∈ Finset.range N, g ω i j := by
    simp only [farMinima, g, if_true]
    rw [Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm
  have hexp (ω : BridgeSpace V) : farMinima N K (fun j => cell N (a i) j ω) *
      ∏ l ∈ Finset.univ.erase i, ∑ j ∈ Finset.range N, cell N (a l) j ω =
        ∑ t : I → Fin N, ∑ k ∈ (Finset.range N).filter fun k => CyclicFar N K (t i) k,
          min (cell N (a i) (t i) ω) (cell N (a i) k ω) *
            ∏ l ∈ Finset.univ.erase i, cell N (a l) (t l) ω := by
    have h1 : ∏ l ∈ Finset.univ.erase i, ∑ j ∈ Finset.range N, cell N (a l) j ω =
        ∏ l ∈ Finset.univ.erase i, ∑ j ∈ Finset.range N, g ω l j :=
      Finset.prod_congr rfl fun l hl => Finset.sum_congr rfl fun j _ => by
        simp only [g, if_neg (Finset.ne_of_mem_erase hl)]
    rw [hfar, h1, Finset.mul_prod_erase Finset.univ (fun l => ∑ j ∈ Finset.range N, g ω l j)
      (Finset.mem_univ i)]
    simp_rw [Finset.sum_range]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun l => g ω l (t l)) (Finset.mem_univ i)]
    simp only [g, if_true]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact Finset.prod_congr rfl fun l hl => by rw [if_neg (Finset.ne_of_mem_erase hl)]
  have hm (l : I) (j : ℕ) : Measurable (cell (V := V) N (a l) j) := measurable_cell _ _ _
  have hmt (t : I → Fin N) (k : ℕ) : Measurable fun ω =>
      min (cell N (a i) (t i) ω) (cell N (a i) k ω) *
        ∏ l ∈ Finset.univ.erase i, cell N (a l) (t l) ω :=
    ((hm i _).min (hm i k)).mul (Finset.measurable_fun_prod _ fun l _ => hm l _)
  calc _ = ∫⁻ ω, ∑ t : I → Fin N, ∑ k ∈ (Finset.range N).filter fun k => CyclicFar N K (t i) k,
        min (cell N (a i) (t i) ω) (cell N (a i) k ω) *
          ∏ l ∈ Finset.univ.erase i, cell N (a l) (t l) ω ∂bridgeProb V :=
        lintegral_congr fun ω => hexp ω
    _ = ∑ t : I → Fin N, ∑ k ∈ (Finset.range N).filter fun k => CyclicFar N K (t i) k,
        ∫⁻ ω, min (cell N (a i) (t i) ω) (cell N (a i) k ω) *
          ∏ l ∈ Finset.univ.erase i, cell N (a l) (t l) ω ∂bridgeProb V := by
        rw [lintegral_finsetSum _ fun t _ => Finset.measurable_fun_sum _ fun k _ => hmt t k]
        exact Finset.sum_congr rfl fun t _ => lintegral_finsetSum _ fun k _ => hmt t k
    _ ≤ ∑ _t : I → Fin N, ∑ _k ∈ Finset.range N,
          C * ENNReal.ofReal (Real.exp (F - ‖a i0‖ ^ 2 / 8 * K)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        refine le_trans (Finset.sum_le_sum fun k hk => ?_)
          (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
        have hkN := Finset.mem_range.mp hk1
        have ht (l : I) : ((t l : ℕ)) < N := (t l).2
        refine (hover N (fun l => t l) i k ht hkN).trans (mul_le_mul_right
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _)
        have h1 : rate N a (Function.update (fun l => (t l : ℕ)) i k) ≤ F := hF _ fun j => by
          rcases eq_or_ne j i with rfl | hj
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hj]
            exact ht j
        have h2 := hF (fun l => t l) ht
        have h3 := half_le_of_cyclicFar (ht i) hkN hk2
        have h4 := pow_le_pow_left₀ (norm_nonneg (a i0)) (hi0 i) 2
        have h5 : (K : ℝ) / 2 * ‖a i0‖ ^ 2 ≤
            (|((t i : ℕ) : ℝ) - k| - (((t i : ℕ) : ℝ) - k) ^ 2 / N) * ‖a i‖ ^ 2 :=
          mul_le_mul h3 h4 (sq_nonneg _) ((by positivity : (0 : ℝ) ≤ K / 2).trans h3)
        change (rate N a (fun l => t l) + rate N a (Function.update (fun l => (t l : ℕ)) i k)) / 2 -
          _ ≤ _
        linarith
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_range,
          Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, pow_succ]
        push_cast
        ring

/-- **The moment as a sum over the circle.** -/
theorem exists_cyclic_error [DecidableEq I] (a : I → V) (ha : ∀ i, a i ≠ 0) :
    ∃ (C : ℝ≥0∞) (c : ℝ), C ≠ ⊤ ∧ 0 < c ∧ ∀ (N K : ℕ) (F : ℝ), 0 < K → 4 * K ≤ N →
      (∀ s : I → ℕ, (∀ i, s i < N) → rate N a s ≤ F) →
        (∫⁻ ω, ∏ i, ENNReal.ofReal (Real.exp (√N * lineMax (a i) ω)) ∂bridgeProb V ≤
          ∑ t : I → Fin N, cyclicTerm N K a (fun i => t i) +
            C * N ^ (Fintype.card I + 3) * ENNReal.ofReal (Real.exp (F - c * K))) ∧
        ∑ t : I → Fin N, cyclicTerm N K a (fun i => t i) ≤
          ∫⁻ ω, ∏ i, ENNReal.ofReal (Real.exp (√N * lineMax (a i) ω)) ∂bridgeProb V +
            C * N ^ (Fintype.card I + 3) * ENNReal.ofReal (Real.exp (F - c * K)) := by
  classical
  obtain ⟨C, c, hC, hc, h⟩ := exists_far_products_le a ha
  refine ⟨Fintype.card I * C, c, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hC, hc,
    fun N K F hK hN hF => ?_⟩
  have hN0 : 0 < N := by omega
  let S (ω : BridgeSpace V) (i : I) : ℝ≥0∞ := (Finset.range N).sup fun j => cell N (a i) j ω
  let W (ω : BridgeSpace V) (i : I) : ℝ≥0∞ :=
    ∑ j ∈ Finset.range N, cyclicRecord N K (fun k => cell N (a i) k ω) j
  let U (ω : BridgeSpace V) (i : I) : ℝ≥0∞ := ∑ j ∈ Finset.range N, cell N (a i) j ω
  let E (ω : BridgeSpace V) (i : I) : ℝ≥0∞ := N ^ 2 * farMinima N K fun j => cell N (a i) j ω
  have hSW (ω) (i) : S ω i ≤ W ω i + E ω i :=
    (sup_and_sum_cyclicRecord_le hK hN fun j => cell N (a i) j ω).1
  have hWS (ω) (i) : W ω i ≤ S ω i + E ω i :=
    (sup_and_sum_cyclicRecord_le hK hN fun j => cell N (a i) j ω).2
  have hSU (ω) (i) : S ω i ≤ U ω i := Finset.sup_le fun j hj =>
    Finset.single_le_sum (f := fun j => cell N (a i) j ω) (fun _ _ => zero_le) hj
  have hWU (ω) (i) : W ω i ≤ U ω i := Finset.sum_le_sum fun j _ => cyclicRecord_le _ _ _ _
  have hm (l : I) (j : ℕ) : Measurable (cell (V := V) N (a l) j) := measurable_cell _ _ _
  have hmfar (i : I) : Measurable fun ω => farMinima N K fun j => cell N (a i) j ω := by
    unfold farMinima
    exact Finset.measurable_fun_sum _ fun p _ => (hm i _).min (hm i _)
  have hmE (i : I) : Measurable fun ω => E ω i * ∏ l ∈ Finset.univ.erase i, U ω l :=
    ((hmfar i).const_mul _).mul (Finset.measurable_fun_prod _ fun l _ =>
      Finset.measurable_fun_sum _ fun j _ => hm l j)
  have herr : ∫⁻ ω, ∑ i, E ω i * ∏ l ∈ Finset.univ.erase i, U ω l ∂bridgeProb V ≤
      Fintype.card I * C * N ^ (Fintype.card I + 3) * ENNReal.ofReal (Real.exp (F - c * K)) := by
    rw [lintegral_finsetSum _ fun i _ => hmE i]
    have h1 (i : I) : ∫⁻ ω, E ω i * ∏ l ∈ Finset.univ.erase i, U ω l ∂bridgeProb V ≤
        N ^ 2 * (C * N ^ (Fintype.card I + 1) * ENNReal.ofReal (Real.exp (F - c * K))) := by
      have h2 := lintegral_const_mul (μ := bridgeProb V) ((N : ℝ≥0∞) ^ 2)
        ((hmfar i).mul (Finset.measurable_fun_prod (Finset.univ.erase i) fun l _ =>
          Finset.measurable_fun_sum (Finset.range N) fun j _ => hm l j))
      refine (le_of_eq ?_).trans (mul_le_mul_right (h N K F hF i) ((N : ℝ≥0∞) ^ 2))
      exact (lintegral_congr fun ω => mul_assoc _ _ _).trans h2
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_add _ _ 3, pow_add _ _ 1]
    ring
  have hmS : Measurable fun ω => ∏ i, S ω i := Finset.measurable_fun_prod _ fun i _ => by
    simp only [S, Finset.sup_eq_iSup]
    exact Measurable.biSup _ (Finset.countable_toSet _) fun j _ => hm i j
  have hmW : Measurable fun ω => ∏ i, W ω i := Finset.measurable_fun_prod _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => measurable_cyclicRecord (hm i) N K j
  rw [lintegral_exp_lineMax hN0, sum_cyclicTerm]
  constructor
  · calc ∫⁻ ω, ∏ i, S ω i ∂bridgeProb V ≤
          ∫⁻ ω, (∏ i, W ω i + ∑ i, E ω i * ∏ l ∈ Finset.univ.erase i, U ω l) ∂bridgeProb V :=
          lintegral_mono fun ω => prod_le_prod_add (hSW ω) (hSU ω) (hWU ω)
      _ ≤ _ := by
          rw [lintegral_add_left hmW]
          exact add_le_add le_rfl herr
  · calc ∫⁻ ω, ∏ i, W ω i ∂bridgeProb V ≤
          ∫⁻ ω, (∏ i, S ω i + ∑ i, E ω i * ∏ l ∈ Finset.univ.erase i, U ω l) ∂bridgeProb V :=
          lintegral_mono fun ω => prod_le_prod_add (hWS ω) (hWU ω) (hSU ω)
      _ ≤ _ := by
          rw [lintegral_add_left hmS]
          exact add_le_add le_rfl herr

end HearingTetrahedra.BridgeGerm
