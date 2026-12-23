import HearingTetrahedra.BridgeGerm.CyclicRecords
import HearingTetrahedra.BridgeGerm.WindowRecord

/-!
# Turning the circle

When the directions sum to zero, the expected product of the cyclic record increments does not
change when all places are turned around the circle.  If no window reaches beyond the starting
point, the product of cyclic increments is the product of local increments.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

/-- Cyclic increments depend only on the values on the circle. -/
theorem cyclicRecord_congr {N K j : ℕ} {x y : ℕ → ℝ≥0∞} (hj : j < N) (h : ∀ k < N, x k = y k) :
    cyclicRecord N K x j = cyclicRecord N K y j := by
  have hN : 0 < N := (Nat.zero_le _).trans_lt hj
  rw [cyclicRecord, cyclicRecord, h j hj]
  congr 1
  exact Finset.sup_congr rfl fun k _ => h _ (Nat.mod_lt _ hN)

/-- Cyclic increments are homogeneous. -/
theorem cyclicRecord_mul (N K : ℕ) {c : ℝ≥0∞} (hc : c ≠ ⊤) (x : ℕ → ℝ≥0∞) (j : ℕ) :
    cyclicRecord N K (fun k => c * x k) j = c * cyclicRecord N K x j := by
  rw [cyclicRecord, cyclicRecord, ENNReal.mul_sub fun _ _ => hc]
  congr 1
  refine (Finset.apply_sup_eq_sup_comp (g := fun y => c * y) (fun y z => ?_) (by simp)).symm
  exact (mul_right_mono (a := c)).map_sup y z

/-- Cyclic increments of a turned sequence. -/
theorem cyclicRecord_turn (N K s : ℕ) (x : ℕ → ℝ≥0∞) (u : ℕ) :
    cyclicRecord N K (fun j => x ((s + j) % N)) u = cyclicRecord N K x ((s + u) % N) := by
  rw [cyclicRecord, cyclicRecord]
  congr 1
  refine Finset.sup_congr rfl fun k _ => ?_
  rw [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]

/-- Away from the starting point cyclic increments are local increments. -/
theorem cyclicRecord_eq_localRecord {N K k : ℕ} (x : ℕ → ℝ≥0∞) (hK : K ≤ k) (hk : k < N) :
    cyclicRecord N K x k = localRecord K x k := by
  have h := cyclicRecord_rotate (c := 0) x hK hk
  simp only [zero_add] at h
  rw [Nat.mod_eq_of_lt hk] at h
  rw [h, localRecord, localRecord, Nat.mod_eq_of_lt hk]
  congr 1
  refine Finset.sup_congr rfl fun l hl => ?_
  rw [Nat.mod_eq_of_lt ((mem_Ico.mp hl).2.trans hk)]

/-- Cyclic increments of measurable functions are measurable. -/
theorem measurable_cyclicRecord {Ω : Type*} [MeasurableSpace Ω] {x : ℕ → Ω → ℝ≥0∞}
    (hx : ∀ k, Measurable (x k)) (N K j : ℕ) :
    Measurable fun ω => cyclicRecord N K (fun k => x k ω) j := by
  have h : Measurable fun ω => (range K).sup fun k => x ((j + (N - 1 - k)) % N) ω := by
    simp only [Finset.sup_eq_iSup]
    exact Measurable.biSup _ (Finset.countable_toSet _) fun k _ => hx _
  exact (hx j).sub h

/-- The covariance of a bridge started at another time. -/
theorem turned_covariance {N s u v A B : ℝ} (hN : 0 < N)
    (hA0 : 0 ≤ A ∧ A ≤ N) (hB0 : 0 ≤ B ∧ B ≤ N)
    (hA : (s ≤ A ∧ A = s + u) ∨ (A ≤ s ∧ A = s + u - N))
    (hB : (s ≤ B ∧ B = s + v) ∨ (B ≤ s ∧ B = s + v - N)) :
    min A B - A * B / N - (min A s - A * s / N) - (min s B - s * B / N - (s - s * s / N)) =
      min u v - u * v / N := by
  rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hB with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [min_eq_right h1, min_eq_left h3, h2, h4, min_add_add_left]
    field_simp
    ring
  · rw [min_eq_right h1, min_eq_right h3, min_eq_right (h3.trans h1), h2, h4,
      min_eq_left (by linarith [hA0.2, hB0.1] : u ≤ v)]
    field_simp
    ring
  · rw [min_eq_left h1, min_eq_left h3, min_eq_left (h1.trans h3), h2, h4,
      min_eq_right (by linarith [hA0.1, hB0.2] : v ≤ u)]
    field_simp
    ring
  · rw [min_eq_left h1, min_eq_right h3, h2, h4, min_sub_sub_right, min_add_add_left]
    field_simp
    ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- The bridge started at another time has the same inner products. -/
theorem inner_turned_pathVector {N s j k : ℕ} {q r : ℝ} (hs : s < N) (hj : j < N) (hk : k < N)
    (hq : q ∈ Set.Ico (0 : ℝ) 1) (hr : r ∈ Set.Ico (0 : ℝ) 1) (x y : V) :
    ⟪pathVector N (((s + j) % N : ℕ) + q) x - pathVector N s x,
      pathVector N (((s + k) % N : ℕ) + r) y - pathVector N s y⟫ =
        ⟪pathVector N (j + q) x, pathVector N (k + r) y⟫ := by
  have hN : 0 < N := (Nat.zero_le _).trans_lt hs
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem {l : ℕ} {p : ℝ} (hl : l < N) (hp : p ∈ Set.Ico (0 : ℝ) 1) :
      (l : ℝ) + p ∈ Set.Icc (0 : ℝ) N := by
    have h1 : (l : ℝ) + 1 ≤ N := by exact_mod_cast hl
    exact ⟨add_nonneg l.cast_nonneg hp.1, by linarith [hp.2]⟩
  have hsm : (s : ℝ) ∈ Set.Icc (0 : ℝ) N := ⟨s.cast_nonneg, by exact_mod_cast hs.le⟩
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    inner_pathVector hN0 (hmem (Nat.mod_lt _ hN) hq) (hmem (Nat.mod_lt _ hN) hr),
    inner_pathVector hN0 (hmem (Nat.mod_lt _ hN) hq) hsm,
    inner_pathVector hN0 hsm (hmem (Nat.mod_lt _ hN) hr), inner_pathVector hN0 hsm hsm,
    inner_pathVector hN0 (hmem hj hq) (hmem hk hr)]
  have hwrap {l : ℕ} {p : ℝ} (hl : l < N) (hp : p ∈ Set.Ico (0 : ℝ) 1) :
      ((s : ℝ) ≤ ((s + l) % N : ℕ) + p ∧ (((s + l) % N : ℕ) : ℝ) + p = s + (l + p)) ∨
        ((((s + l) % N : ℕ) : ℝ) + p ≤ s ∧ (((s + l) % N : ℕ) : ℝ) + p = s + (l + p) - N) := by
    have h0 := (hmem hl hp).1
    have h1 := (hmem hl hp).2
    rcases lt_or_ge (s + l) N with h | h
    · left
      rw [Nat.mod_eq_of_lt h]
      push_cast
      exact ⟨by linarith, by ring⟩
    · right
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), Nat.cast_sub h]
      push_cast
      exact ⟨by linarith, by ring⟩
  have h := turned_covariance (u := j + q) (v := k + r) hN0
    (hmem (Nat.mod_lt _ hN) hq) (hmem (Nat.mod_lt _ hN) hr) (hwrap hj hq) (hwrap hk hr)
  rw [min_self]
  linear_combination (2 * ⟪x, y⟫) * h

/-- The vectors of one time sum to zero when the directions do. -/
theorem sum_pathVector_eq_zero {a : I → V} (ha : ∑ i, a i = 0) (N s : ℝ) :
    ∑ i, pathVector N s (a i) = 0 := by
  have h (u : ℝ) : ∑ i, increment (V := V) u 0 (a i) = 0 := by
    simp only [increment]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.sum_smul, ← Finset.mul_sum, ← inner_sum, ha]
    simp
  simp only [pathVector]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, h, h, smul_zero, sub_zero]

/-- The expected product of cyclic record increments. -/
def cyclicTerm (N K : ℕ) (a : I → V) (t : I → ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ∏ i, cyclicRecord N K (fun j => cell N (a i) j ω) (t i) ∂bridgeProb V

/-- **Invariance under turning.** -/
theorem cyclicTerm_turn {N K s : ℕ} (hs : s < N) {a : I → V} (ha : ∑ i, a i = 0) {u : I → ℕ}
    (hu : ∀ i, u i < N) : cyclicTerm N K a (fun i => (s + u i) % N) = cyclicTerm N K a u := by
  classical
  have hN : 0 < N := (Nat.zero_le _).trans_lt hs
  let κ := I × Fin N × UnitTime
  have hq (q : UnitTime) : ((q : ℚ) : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by exact_mod_cast q.2.1, by exact_mod_cast q.2.2⟩
  let X : (κ → ℝ) → I → ℕ → ℝ≥0∞ := fun y i j =>
    if h : j < N then ⨆ q : UnitTime, ENNReal.ofReal (Real.exp (y (i, ⟨j, h⟩, q))) else 0
  have hX (i : I) (j : ℕ) : Measurable fun y => X y i j := by
    simp only [X]
    split_ifs
    · exact Measurable.iSup fun q => by fun_prop
    · exact measurable_const
  let G : (κ → ℝ) → ℝ≥0∞ := fun y => ∏ i, cyclicRecord N K (X y i) (u i)
  have hG : Measurable G := Finset.measurable_fun_prod _ fun i _ =>
    measurable_cyclicRecord (hX i) N K (u i)
  have hgram := lintegral_noise_family_eq (timeBasis V) (timeBasis V)
    (fun p : κ => pathVector N (((s + p.2.1) % N : ℕ) + (p.2.2 : ℚ)) (a p.1) -
      pathVector N s (a p.1))
    (fun p : κ => pathVector N ((p.2.1 : ℕ) + (p.2.2 : ℚ)) (a p.1))
    (fun p r => inner_turned_pathVector hs p.2.1.2 r.2.1.2 (hq _) (hq _) _ _) hG
  have hright : ∫⁻ ω, G (fun p : κ => noise (timeBasis V)
      (pathVector N ((p.2.1 : ℕ) + (p.2.2 : ℚ)) (a p.1)) ω) ∂bridgeProb V =
        cyclicTerm N K a u := by
    refine lintegral_congr fun ω => Finset.prod_congr rfl fun i _ =>
      cyclicRecord_congr (hu i) fun k hk => ?_
    simp only [X, hk, dif_pos]
    rfl
  rw [← hright]
  refine Eq.trans (lintegral_congr_ae ?_) hgram
  have h1 : ∀ᵐ ω ∂bridgeProb V, ∀ p : κ, _ := ae_all_iff.mpr fun p => noise_sub (timeBasis V)
    (pathVector N (((s + p.2.1) % N : ℕ) + (p.2.2 : ℚ)) (a p.1)) (pathVector N s (a p.1))
  have h2 := ae_noise_sum (timeBasis V) fun i => pathVector (N : ℝ) s (a i)
  have h3 : ∀ᵐ ω ∂bridgeProb V, noise (timeBasis V) (0 : TimeSpace V) ω = 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero _ _ _
  rw [sum_pathVector_eq_zero ha] at h2
  filter_upwards [h1, h2, h3] with ω k1 k2 k3
  have hone : ∏ i, ENNReal.ofReal (Real.exp (-value N (a i) s ω)) = 1 := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
      Finset.sum_neg_distrib]
    have h4 : ∑ i, value N (a i) s ω = 0 := k2.symm.trans k3
    rw [h4, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
  rw [← one_mul (∏ i, _), ← hone, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← cyclicRecord_turn, ← cyclicRecord_mul N K ENNReal.ofReal_ne_top]
  refine cyclicRecord_congr (hu i) fun k hk => ?_
  simp only [X, hk, dif_pos]
  rw [cell, ENNReal.mul_iSup]
  refine iSup_congr fun q => ?_
  rw [k1 (i, ⟨k, hk⟩, q), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  simp only [value]
  ring

/-- Away from the starting point the expected product of cyclic increments is the exponential
moment at the anchors times the local amplitude. -/
theorem cyclicTerm_eq_localAmplitude {N K : ℕ} (a : I → V) {t : I → ℕ}
    (ht : ∀ i, K ≤ t i ∧ t i < N) :
    cyclicTerm N K a t = ENNReal.ofReal (Real.exp (rate N a t)) * localAmplitude K N a t := by
  rw [← lintegral_prod_localRecord (N : ℝ) a fun i => (ht i).1]
  exact lintegral_congr fun ω => Finset.prod_congr rfl fun i _ =>
    cyclicRecord_eq_localRecord _ (ht i).1 (ht i).2

end HearingTetrahedra.BridgeGerm
