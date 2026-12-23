import HearingTetrahedra.InsertionGerm.HalfLineExpansion

/-!
# Half-line sums with an arbitrary shift

The expansion of a half-line sum holds for every real shift, with an error that grows like a power
of the shift times an exponential of the shift at the scale of the mesh.
-/

noncomputable section

open Filter Finset MeasureTheory
open scoped Topology Nat

namespace HearingTetrahedra.InsertionGerm

/-- A decaying tower whose members grow at most exponentially in both directions. -/
structure TemperedTower (ψ : ℕ → ℝ → ℝ) : Prop extends DecayingTower ψ where
  /-- Exponential growth. -/
  growth : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |ψ j y| ≤ C * Real.exp |y|

variable {ψ : ℕ → ℝ → ℝ}

/-- The Taylor polynomial at the origin. -/
def towerPoly (ψ : ℕ → ℝ → ℝ) (j m : ℕ) (y : ℝ) : ℝ := ∑ i ∈ range m, ψ (j + i) 0 * y ^ i / i !

/-- The derivative of the Taylor polynomial. -/
theorem hasDerivAt_towerPoly (ψ : ℕ → ℝ → ℝ) (j m : ℕ) (y : ℝ) :
    HasDerivAt (towerPoly ψ j (m + 1)) (towerPoly ψ (j + 1) m y) y := by
  have h1 : HasDerivAt (towerPoly ψ j (m + 1)) (∑ i ∈ range (m + 1),
      ψ (j + i) 0 * (i * y ^ (i - 1)) / i !) y :=
    HasDerivAt.fun_sum fun i _ => ((hasDerivAt_pow i y).const_mul _).div_const _
  refine h1.congr_deriv ?_
  rw [Finset.sum_range_succ', towerPoly]
  simp only [CharP.cast_eq_zero, zero_mul, zero_div, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_sub_cancel, Nat.factorial_succ, show j + (i + 1) = j + 1 + i by ring]
  have h2 : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.succ_ne_zero
  have h3 : ((i ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  push_cast at h2 ⊢
  field_simp

/-- Taylor's formula for a tempered tower. -/
theorem TemperedTower.exists_taylor (h : TemperedTower ψ) (m j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |ψ j y - towerPoly ψ j m y| ≤ C * |y| ^ m * Real.exp |y| := by
  induction m generalizing j with
  | zero =>
    obtain ⟨C, hC, h1⟩ := h.growth j
    exact ⟨C, hC, fun y => by simpa [towerPoly] using h1 y⟩
  | succ m ih =>
    obtain ⟨C, hC, h1⟩ := ih (j + 1)
    refine ⟨C, hC, fun y => ?_⟩
    have h2 := (convex_uIcc (0 : ℝ) y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => ψ j x - towerPoly ψ j (m + 1) x)
      (f' := fun x => ψ (j + 1) x - towerPoly ψ (j + 1) m x) (C := C * |y| ^ m * Real.exp |y|)
      (fun x _ => ((h.hasDerivAt j x).sub (hasDerivAt_towerPoly ψ j m x)).hasDerivWithinAt)
      (fun x hx => ?_) Set.left_mem_uIcc Set.right_mem_uIcc
    · have h3 : towerPoly ψ j (m + 1) 0 = ψ j 0 := by
        rw [towerPoly, Finset.sum_range_succ']
        simp
      rw [h3, sub_self, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h2
      refine h2.trans (le_of_eq ?_)
      ring
    · have hx1 : |x| ≤ |y| := by
        have := Set.abs_sub_left_of_mem_uIcc hx
        simpa using this
      rw [Real.norm_eq_abs]
      refine (h1 x).trans ?_
      gcongr

/-- The half-line sums converge for every shift. -/
theorem DecayingTower.summable (h : DecayingTower ψ) (j : ℕ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    Summable fun g : ℕ => t * ψ j (t * (g + s)) := by
  obtain ⟨C, hC, h1⟩ := h.decay j
  obtain ⟨k, hk⟩ := exists_nat_ge (-s)
  refine (summable_nat_add_iff k).mp ((summable_term hC h1 ht (s := s + k) (by linarith)).congr
    fun g => ?_)
  push_cast
  ring_nf

/-- Moving the shift by one removes the first term. -/
theorem DecayingTower.halfSum_sub (h : DecayingTower ψ) (j : ℕ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    halfSum (ψ j) t (s + 1) - halfSum (ψ j) t s = -(t * ψ j (t * s)) := by
  have h1 := (h.summable j ht s).tsum_eq_zero_add
  rw [halfSum, halfSum, h1]
  have h2 : (fun g : ℕ => t * ψ j (t * (g + (s + 1)))) =
      fun g : ℕ => t * ψ j (t * ((g + 1 : ℕ) + s)) := by
    funext g
    push_cast
    ring_nf
  rw [h2]
  simp

/-- Bernoulli polynomials at points of distance one. -/
theorem bernoulliFun_add_one (n : ℕ) (s : ℝ) :
    bernoulliFun n (s + 1) = bernoulliFun n s + n * s ^ (n - 1) := by
  have h := congrArg (fun p => Polynomial.eval s (Polynomial.map (algebraMap ℚ ℝ) p))
    (Polynomial.bernoulli_comp_one_add_X n)
  simp only [Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X] at h
  rw [bernoulliFun, bernoulliFun, add_comm s 1, h]
  simp

/-- The approximating polynomials at points of distance one. -/
theorem halfPoly_sub (ψ : ℕ → ℝ → ℝ) (m : ℕ) (t s : ℝ) :
    halfPoly ψ 0 (m + 1) t (s + 1) - halfPoly ψ 0 (m + 1) t s =
      -(t * towerPoly ψ 1 m (t * s)) := by
  rw [halfPoly, halfPoly, ← Finset.sum_sub_distrib, Finset.sum_range_succ', towerPoly,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  simp only [bernoulliFun_zero, sub_self, add_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bernoulliFun_add_one, Nat.add_sub_cancel, Nat.factorial_succ, add_comm 1 i]
  have h2 : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.succ_ne_zero
  have h3 : ((i ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  push_cast at h2 ⊢
  field_simp
  ring

/-- **Expansion of the half-line sum for every shift.** -/
theorem TemperedTower.exists_expansion_shift (h : TemperedTower ψ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ s : ℝ,
      |halfSum (ψ 1) t s - halfPoly ψ 0 (m + 1) t s| ≤
        C * t ^ (m + 1) * (1 + |s|) ^ (m + 1) * Real.exp (t * (1 + |s|)) := by
  obtain ⟨A, hA, h1⟩ := h.toDecayingTower.exists_expansion (m + 1) 0
  obtain ⟨B, hB, h2⟩ := h.exists_taylor m 1
  refine ⟨A + B, by positivity, fun t ht s => ?_⟩
  have ht0 := ht.1
  let D : ℝ → ℝ := fun s => halfSum (ψ 1) t s - halfPoly ψ 0 (m + 1) t s
  have hstep (r : ℝ) (hr : |r| ≤ 1 + |s|) : |D (r + 1) - D r| ≤
      B * t ^ (m + 1) * (1 + |s|) ^ m * Real.exp (t * (1 + |s|)) := by
    have h3 : D (r + 1) - D r = -(t * (ψ 1 (t * r) - towerPoly ψ 1 m (t * r))) := by
      have h4 := h.toDecayingTower.halfSum_sub 1 ht0 r
      have h5 := halfPoly_sub ψ m t r
      simp only [D]
      linear_combination h4 - h5
    rw [h3, abs_neg, abs_mul, abs_of_pos ht0]
    have h6 : |t * r| ≤ t * (1 + |s|) := by
      rw [abs_mul, abs_of_pos ht0]
      exact mul_le_mul_of_nonneg_left hr ht0.le
    calc t * |ψ 1 (t * r) - towerPoly ψ 1 m (t * r)| ≤
          t * (B * |t * r| ^ m * Real.exp |t * r|) := mul_le_mul_of_nonneg_left (h2 _) ht0.le
      _ ≤ t * (B * (t * (1 + |s|)) ^ m * Real.exp (t * (1 + |s|))) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  set E := B * t ^ (m + 1) * (1 + |s|) ^ m * Real.exp (t * (1 + |s|)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hup (r : ℝ) (k : ℕ) (hr : ∀ i ≤ k, |r + i| ≤ 1 + |s|) : |D (r + k) - D r| ≤ k * E := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h3 := ih fun i hi => hr i (hi.trans k.le_succ)
      have h4 := hstep (r + k) (hr k k.le_succ)
      have h5 : r + (k + 1 : ℕ) = r + k + 1 := by push_cast; ring
      rw [h5, show D (r + k + 1) - D r = (D (r + k + 1) - D (r + k)) + (D (r + k) - D r) by ring]
      refine (abs_add_le _ _).trans ((add_le_add h4 h3).trans (le_of_eq ?_))
      push_cast
      ring
  have hbase : |D (Int.fract s)| ≤ A * t ^ (m + 1) :=
    h1 t ht _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hf0 := Int.fract_nonneg s
  have hf1 := (Int.fract_lt_one s).le
  have hs : s = Int.fract s + ⌊s⌋ := (Int.fract_add_floor s).symm
  have habs := neg_abs_le s
  have habs' := le_abs_self s
  have hdiff : |D s - D (Int.fract s)| ≤ (1 + |s|) * E := by
    rcases le_total 0 ⌊s⌋ with h3 | h3
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h3
      have hk' : (⌊s⌋ : ℝ) = k := by rw [hk]; simp
      have hs' : s = Int.fract s + k := by rw [← hk']; exact hs
      have h4 := hup (Int.fract s) k fun i hi => by
        have h5 : (i : ℝ) ≤ k := by exact_mod_cast hi
        have h6 : (0 : ℝ) ≤ i := i.cast_nonneg
        rw [abs_of_nonneg (by positivity)]
        linarith
      rw [← hs'] at h4
      exact h4.trans (mul_le_mul_of_nonneg_right (by linarith) hE0)
    · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat h3
      have hk' : (⌊s⌋ : ℝ) = -k := by rw [hk]; simp
      have hs' : Int.fract s = s + k := by linarith
      have h4 := hup s k fun i hi => by
        have h5 : (i : ℝ) ≤ k := by exact_mod_cast hi
        have h6 : (0 : ℝ) ≤ i := i.cast_nonneg
        rw [abs_le]
        constructor <;> linarith
      rw [← hs', abs_sub_comm] at h4
      exact h4.trans (mul_le_mul_of_nonneg_right (by linarith) hE0)
  have h7 : 1 ≤ (1 + |s|) ^ (m + 1) * Real.exp (t * (1 + |s|)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [abs_nonneg s]))
      (Real.one_le_exp (by positivity))
  calc |D s| = |D (Int.fract s) + (D s - D (Int.fract s))| := by ring_nf
    _ ≤ A * t ^ (m + 1) + (1 + |s|) * E := (abs_add_le _ _).trans (add_le_add hbase hdiff)
    _ ≤ A * t ^ (m + 1) * ((1 + |s|) ^ (m + 1) * Real.exp (t * (1 + |s|))) + (1 + |s|) * E :=
        add_le_add_left (le_mul_of_one_le_right (by positivity) h7) _
    _ = _ := by rw [hE]; ring

end HearingTetrahedra.InsertionGerm
