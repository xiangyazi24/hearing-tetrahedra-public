import HearingTetrahedra.ContactRate.WalkTilt

/-!
# The four projected maxima of a closed grid walk

The score of a walk is the sum over four directions of the largest projection of
the closed loop.  At fixed times it is linear in the increments.  When every cell
of a coarse grid is divided into equal parts, the score exceeds its value at the
coarse times by at most the running maxima inside the four cells and the running
maxima of the whole walk in directions divided by the number of cells.
-/

noncomputable section

open MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.ContactRate

open BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The coefficient of one increment in the loop sampled at four times. -/
def loopCoeff (a : Fin 4 → V) {n : ℕ} (j : Fin 4 → Fin n) (l : Fin n) : V :=
  ∑ i, ((if l < j i then 1 else 0) - ((j i : ℕ) : ℝ) / n) • a i

/-- A loop position as a sum over the increments. -/
theorem loop_eq_sum {n : ℕ} (d : Fin n → V) (j : Fin n) :
    loop d j = ∑ l, ((if l < j then 1 else 0) - ((j : ℕ) : ℝ) / n) • d l := by
  rw [loop, partialSum_eq_sum, partialSum_eq_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fin.val_last, if_pos l.isLt, Fin.val_castSucc, sub_smul]
  simp only [Fin.lt_def]
  split_ifs <;> simp

/-- The sampled loop is linear in the increments. -/
theorem sum_inner_loop (a : Fin 4 → V) {n : ℕ} (d : Fin n → V) (j : Fin 4 → Fin n) :
    ∑ i, ⟪a i, loop d (j i)⟫ = ∑ l, ⟪loopCoeff a j l, d l⟫ := by
  simp_rw [loop_eq_sum, loopCoeff, inner_sum, sum_inner, real_inner_smul_left,
    real_inner_smul_right]
  exact Finset.sum_comm

/-- The coefficients are bounded by the sum of the lengths of the directions. -/
theorem norm_loopCoeff_le (a : Fin 4 → V) {n : ℕ} (j : Fin 4 → Fin n) (l : Fin n) :
    ‖loopCoeff a j l‖ ≤ ∑ i, ‖a i‖ := by
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_smul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h => by
    subst h
    exact (j i).elim0)
  have h1 : ((j i : ℕ) : ℝ) / n ≤ 1 := (div_le_one hn).mpr (Nat.cast_le.mpr (j i).isLt.le)
  have h0 : 0 ≤ ((j i : ℕ) : ℝ) / n := by positivity
  rw [Real.norm_eq_abs, abs_le]
  split_ifs <;> constructor <;> linarith

/-- The sum of the four largest projections of the closed loop. -/
def score (a : Fin 4 → V) {n : ℕ} (d : Fin n → V) : ℝ :=
  ∑ i, ⨆ j : Fin n, ⟪a i, loop d j⟫

/-- The score is at least its value at four given times. -/
theorem le_score (a : Fin 4 → V) {n : ℕ} (d : Fin n → V) (j : Fin 4 → Fin n) :
    ∑ l, ⟪loopCoeff a j l, d l⟫ ≤ score a d := by
  rw [← sum_inner_loop]
  exact Finset.sum_le_sum fun i _ =>
    le_ciSup (Set.finite_range fun j : Fin n => ⟪a i, loop d j⟫).bddAbove (j i)

section Refinement

variable {N L : ℕ}

/-- The first fine time of a coarse cell. -/
def fine (hL : 0 < L) (m : Fin N) : Fin (N * L) := finProdFinEquiv (m, ⟨0, hL⟩)

/-- The increments inside a coarse cell. -/
def block (d : Fin (N * L) → V) (m : Fin N) (l : Fin L) : V := d (finProdFinEquiv (m, l))

/-- At coarse times the coefficients are constant in each cell. -/
theorem loopCoeff_fine (hL : 0 < L) (a : Fin 4 → V) (t : Fin 4 → Fin N) (m : Fin N) (l : Fin L) :
    loopCoeff a (fun i => fine hL (t i)) (finProdFinEquiv (m, l)) = loopCoeff a t m := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (finProdFinEquiv (m, l) < fine hL (t i)) ↔ m < t i := by
    simp only [Fin.lt_def, fine, finProdFinEquiv_apply_val, zero_add]
    constructor
    · intro h
      exact lt_of_mul_lt_mul_left ((Nat.le_add_left _ _).trans_lt h) (Nat.zero_le L)
    · intro h
      calc (l : ℕ) + L * m < L + L * m := Nat.add_lt_add_right l.isLt _
        _ = L * (m + 1) := by ring
        _ ≤ L * (t i) := Nat.mul_le_mul_left L h
  have h2 : (((fine hL (t i) : Fin (N * L)) : ℕ) : ℝ) / ((N * L : ℕ) : ℝ) = ((t i : ℕ) : ℝ) / N := by
    simp only [fine, finProdFinEquiv_apply_val, zero_add]
    have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    push_cast
    rw [mul_comm (N : ℝ) L, mul_div_mul_left _ _ hL']
  rw [h2]
  simp only [h1]

omit [InnerProductSpace ℝ V] in
/-- A partial sum which ends inside a cell. -/
theorem partialSum_block (d : Fin (N * L) → V) (m : Fin N) (l : Fin (L + 1)) :
    ∀ h : (l : ℕ) + L * m < N * L + 1,
      Fin.partialSum d ⟨(l : ℕ) + L * m, h⟩ =
        Fin.partialSum d ⟨L * m, (Nat.le_add_left _ _).trans_lt h⟩ +
          Fin.partialSum (block d m) l := by
  refine Fin.induction ?_ (fun k hk => ?_) l
  · intro h
    rw [Fin.partialSum_zero, add_zero]
    congr 2
    simp
  · intro h
    have he : (⟨((k.succ : Fin (L + 1)) : ℕ) + L * m, h⟩ : Fin (N * L + 1)) =
        (finProdFinEquiv (m, k)).succ := by
      apply Fin.ext
      simp only [Fin.val_succ, finProdFinEquiv_apply_val]
      ring
    have hc : (finProdFinEquiv (m, k) : Fin (N * L)).castSucc =
        ⟨((k.castSucc : Fin (L + 1)) : ℕ) + L * m, by
          have h0 := (finProdFinEquiv (m, k)).isLt
          rw [finProdFinEquiv_apply_val] at h0
          dsimp only at h0
          simp only [Fin.val_castSucc]
          omega⟩ := by
      apply Fin.ext
      simp
    rw [he, Fin.partialSum_succ, hc, hk, Fin.partialSum_succ, add_assoc]
    rfl

/-- One projection of the loop compared with its value at the start of the cell. -/
theorem inner_loop_le (hL : 0 < L) (a : V) (d : Fin (N * L) → V) (m : Fin N) (l : Fin L) :
    ⟪a, loop d (finProdFinEquiv (m, l))⟫ ≤ ⟪a, loop d (fine hL m)⟫ +
      (runMax a (block d m) + runMax (-(N : ℝ)⁻¹ • a) d) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr m.pos
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hlt := (finProdFinEquiv (m, l)).isLt
  rw [finProdFinEquiv_apply_val] at hlt
  dsimp only at hlt
  have h1 : Fin.partialSum d (finProdFinEquiv (m, l)).castSucc =
      Fin.partialSum d (fine hL m).castSucc + Fin.partialSum (block d m) l.castSucc := by
    have h := partialSum_block d m l.castSucc (by simp only [Fin.val_castSucc]; omega)
    have e1 : (finProdFinEquiv (m, l)).castSucc =
        ⟨((l.castSucc : Fin (L + 1)) : ℕ) + L * m, by simp only [Fin.val_castSucc]; omega⟩ :=
      Fin.ext (by simp)
    have e2 : (fine hL m).castSucc = ⟨L * m, by omega⟩ := Fin.ext (by simp [fine])
    rw [e1, e2]
    exact h
  have h2 : (((finProdFinEquiv (m, l) : Fin (N * L)) : ℕ) : ℝ) / ((N * L : ℕ) : ℝ) =
      (((fine hL m : Fin (N * L)) : ℕ) : ℝ) / ((N * L : ℕ) : ℝ) + ((l : ℕ) : ℝ) / L * (N : ℝ)⁻¹ := by
    simp only [fine, finProdFinEquiv_apply_val]
    push_cast
    field_simp
    ring
  have h3 : ⟪a, Fin.partialSum (block d m) l.castSucc⟫ ≤ runMax a (block d m) := le_runMax _ _ _
  have h4 : ⟪-(N : ℝ)⁻¹ • a, Fin.partialSum d (Fin.last _)⟫ ≤ runMax (-(N : ℝ)⁻¹ • a) d :=
    le_runMax _ _ _
  have h5 := runMax_nonneg (-(N : ℝ)⁻¹ • a) d
  have h6 : 0 ≤ ((l : ℕ) : ℝ) / L := by positivity
  have h7 : ((l : ℕ) : ℝ) / L ≤ 1 := (div_le_one hL').mpr (Nat.cast_le.mpr l.isLt.le)
  have h8 : ((l : ℕ) : ℝ) / L * ⟪-(N : ℝ)⁻¹ • a, Fin.partialSum d (Fin.last _)⟫ ≤
      runMax (-(N : ℝ)⁻¹ • a) d := by
    refine (mul_le_mul_of_nonneg_left h4 h6).trans ?_
    exact mul_le_of_le_one_left h5 h7
  rw [real_inner_smul_left] at h8
  simp only [loop, h1, h2, inner_sub_right, inner_add_right, real_inner_smul_right]
  linarith

/-- The oscillation of the score inside four given cells. -/
def oscillation (a : Fin 4 → V) (t : Fin 4 → Fin N) (d : Fin (N * L) → V) : ℝ :=
  ∑ i, (runMax (a i) (block d (t i)) + runMax (-(N : ℝ)⁻¹ • a i) d)

/-- The score is at most a sampled score plus the oscillation in the sampled cells. -/
theorem score_le (hN : 0 < N) (hL : 0 < L) (a : Fin 4 → V) (d : Fin (N * L) → V) :
    ∃ t : Fin 4 → Fin N, score a d ≤
      ∑ l, ⟪loopCoeff a (fun i => fine hL (t i)) l, d l⟫ + oscillation a t d := by
  have : Nonempty (Fin (N * L)) := ⟨⟨0, Nat.mul_pos hN hL⟩⟩
  have h (i : Fin 4) : ∃ q : Fin N × Fin L,
      ⟪a i, loop d (finProdFinEquiv q)⟫ = ⨆ j : Fin (N * L), ⟪a i, loop d j⟫ := by
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j : Fin (N * L) => ⟪a i, loop d j⟫)
    exact ⟨finProdFinEquiv.symm j, by rw [Equiv.apply_symm_apply]; exact hj⟩
  choose q hq using h
  refine ⟨fun i => (q i).1, ?_⟩
  rw [← sum_inner_loop, oscillation, ← Finset.sum_add_distrib, score]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← hq i]
  exact inner_loop_le hL (a i) d (q i).1 (q i).2

/-- The oscillation changes by a bounded amount under a bounded drift. -/
theorem oscillation_add_le (hN : 0 < N) (hL : 0 < L) (a : Fin 4 → V) (t : Fin 4 → Fin N)
    (d h : Fin (N * L) → V) {M : ℝ} (hM : 0 ≤ M) (hh : ∀ l, ‖h l‖ ≤ M / L) :
    oscillation a t (d + h) ≤ oscillation a t d + 2 * M * ∑ i, ‖a i‖ := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hML : 0 ≤ M / L := by positivity
  rw [oscillation, oscillation, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : runMax (a i) (block (d + h) (t i)) ≤ runMax (a i) (block d (t i)) + ‖a i‖ * M := by
    refine (runMax_add_le (a i) (block d (t i)) (block h (t i))).trans ?_
    refine add_le_add le_rfl ((runMax_le (a i) hML fun l => hh _).trans (le_of_eq ?_))
    field_simp
  have h2 : runMax (-(N : ℝ)⁻¹ • a i) (d + h) ≤ runMax (-(N : ℝ)⁻¹ • a i) d + ‖a i‖ * M := by
    refine (runMax_add_le _ d h).trans ?_
    refine add_le_add le_rfl ((runMax_le _ hML hh).trans (le_of_eq ?_))
    rw [norm_smul, norm_neg, norm_inv, Real.norm_natCast]
    push_cast
    field_simp
  linarith

end Refinement

end HearingTetrahedra.ContactRate
