import HearingTetrahedra.InsertionGerm.OddReading
import HearingTetrahedra.InsertionGerm.OrderCombination

/-!
# The odd coefficients of one order

The one-dimensional sums of an order have an expansion in odd powers of the mesh besides the
constant.  The coefficients are those of the corresponding sum of exponentials in the drift.
-/

noncomputable section

open Filter Finset MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

namespace NormalFrame

variable {k l₀ : Fin (n + 1)} {d : ℕ} (F : NormalFrame a σ k l₀ d)

/-- The constant term of the one-dimensional sums. -/
def constCoeff (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m : ℕ) : ℝ :=
  F.combine B m (fun _ _ => 0) fun _ => √Real.pi / (2 * F.height)

/-- The growth of the constants in the index. -/
def growthBound (n M m : ℕ) : ℝ :=
  ((m : ℝ) ^ 2 + 2) * (1 + shortLength n (m ^ 2)) ^ (3 * M + 2)

/-- The constants have moderate growth. -/
theorem moderate_growthBound (n M : ℕ) : Moderate (growthBound n M) := by
  have h : Moderate fun m => 1 + (shortLength n (m ^ 2) : ℝ) := by
    refine ((moderate_const 1).add ((moderate_const ((n : ℝ) + 1)).mul
      ((moderate_id.pow 2).add (moderate_const 1)))).mono fun m => le_of_eq ?_
    rw [abs_of_nonneg (by positivity), shortLength]
    push_cast
    ring
  exact ((moderate_id.pow 2).add (moderate_const 2)).mul (h.pow _)

/-- The growth of the constants is at least one. -/
theorem one_le_growthBound (n M m : ℕ) : 1 ≤ growthBound n M m :=
  one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg (m : ℝ)])
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (shortLength n (m ^ 2))]))

/-- **Bounds for the coefficients.** -/
theorem exists_coeff_bound (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, |F.constCoeff B m| ≤ K * growthBound n M m ∧
      ∀ j, |F.orderCoeff B M m j| ≤ K * growthBound n M m := by
  have hh : 0 < F.height := F.height_pos
  obtain ⟨C, hC, h1⟩ := F.exists_combine_error B
  obtain ⟨K₁, hK₁, h2⟩ := exists_near_uniform hh M
  obtain ⟨K₂, hK₂, h3⟩ := exists_far_uniform hh M
  set c := √Real.pi / (2 * F.height) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨(K₁ + K₂ + c) * C, by positivity, fun m => ?_⟩
  set P : ℝ := (shortLength n (m ^ 2) : ℝ) with hP
  have hPm := shortLength_ge n m
  rw [← hP] at hPm
  have hP1 : 1 ≤ P := by linarith [sq_nonneg (m : ℝ)]
  have hb1 : 1 ≤ (1 + P) ^ (3 * M + 2) := one_le_pow₀ (by linarith)
  have hAm : (1 : ℝ) ≤ (m ^ 2 + 1 : ℕ) := by push_cast; linarith [sq_nonneg (m : ℝ)]
  have hq0 {x q : ℝ} (hq : x ^ 2 ≤ P / 2 * q) : 1 ≤ Real.exp (q / 6) := by
    refine Real.one_le_exp ?_
    by_contra h
    have h5 : P / 2 * q < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith [sq_nonneg x]
  have hA : (K₁ + K₂ + c) * (1 + P) ^ (3 * M + 2) = K₁ * (1 + P) ^ (3 * M + 2) +
      K₂ * (1 + P) ^ (3 * M + 2) + c * (1 + P) ^ (3 * M + 2) := by ring
  have hK₁' : 0 ≤ K₁ * (1 + P) ^ (3 * M + 2) := by positivity
  have hK₂' : 0 ≤ K₂ * (1 + P) ^ (3 * M + 2) := by positivity
  have hc' : c ≤ c * (1 + P) ^ (3 * M + 2) := le_mul_of_one_le_right hc0 hb1
  have hsum (f : ℕ → ℝ → ℝ) (f' : ℝ → ℝ) (hf : ∀ g, Measurable (f g)) (hf' : Measurable f')
      (h : ∀ x q : ℝ, x ^ 2 ≤ P / 2 * q → (∀ g ≤ m ^ 2, |f g x| ≤
        (K₁ + K₂ + c) * (1 + P) ^ (3 * M + 2) * Real.exp (q / 6)) ∧
          |f' x| ≤ (K₁ + K₂ + c) * (1 + P) ^ (3 * M + 2) * Real.exp (q / 6)) :
      |F.combine B m f f'| ≤ (K₁ + K₂ + c) * C * growthBound n M m := by
    have h4 := h1 m ℕ ∅ (fun _ => 0) f f' (fun _ _ _ => 0) (fun _ _ => 0)
      ((K₁ + K₂ + c) * (1 + P) ^ (3 * M + 2)) 0 (by positivity) le_rfl hf hf'
      (fun _ _ => measurable_const) (fun _ => measurable_const) fun x q hq => by
        simpa using h x q hq
    rw [sum_empty, sub_zero] at h4
    refine h4.trans (le_of_eq ?_)
    rw [growthBound, ← hP]
    ring
  refine ⟨hsum _ _ (fun _ => measurable_const) measurable_const fun x q hq => ⟨fun g _ => ?_, ?_⟩,
    fun j => hsum _ _
      (fun g => (measurable_nearCoeff M P _).comp (measurable_const.sub measurable_id))
      ((measurable_farCoeff M F.height P _).comp
        (measurable_const.sub (measurable_id.div_const _))) fun x q hq => ⟨fun g hg => ?_, ?_⟩⟩
  · rw [abs_zero]
    positivity
  · rw [abs_of_nonneg hc0]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (hq0 hq))
    linarith
  · have hg' : (g : ℝ) ≤ P := by
      have : (g : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hg
      linarith
    refine ((h2 P g x q hP1 (Nat.cast_nonneg g) hg' hq).2.1 j).trans ?_
    gcongr
    linarith
  · refine ((h3 P (m ^ 2 + 1 : ℕ) x q hP1 hAm (by push_cast; exact hPm) hq).2.1 j).trans ?_
    gcongr
    linarith

/-- **Expansion of the one-dimensional sums.** -/
theorem exists_reduced_expansion (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (M : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (shortLength n (m ^ 2) : ℝ) * t ≤ 1 / 2 → 2 * F.height * t ≤ 1 →
        |F.reduced B m t - (planeMass F.dir * F.constCoeff B m + ∑ i ∈ range M, planeMass F.dir *
          (heatFactor i * F.orderCoeff B M m (2 * i + 1)) * t ^ (2 * i + 1))| ≤
            K * growthBound n M m * t ^ (2 * M + 1) := by
  have hh : 0 < F.height := F.height_pos
  obtain ⟨C, hC, h1⟩ := F.exists_combine_error B
  obtain ⟨K₁, hK₁, h2⟩ := exists_near_uniform hh M
  obtain ⟨K₂, hK₂, h3⟩ := exists_far_uniform hh M
  refine ⟨|planeMass F.dir| * ((K₁ + K₂) * C), by positivity,
    fun m t ht hPt hht => ?_⟩
  set P : ℝ := (shortLength n (m ^ 2) : ℝ) with hP
  have hPm := shortLength_ge n m
  rw [← hP] at hPm
  have hP1 : 1 ≤ P := by linarith [sq_nonneg (m : ℝ)]
  have hb0 : 0 ≤ (1 + P) ^ (3 * M + 2) := by positivity
  let c₀ : ℝ := F.constCoeff B m
  have ht0 := ht.1
  have ht' := pow_nonneg ht0.le (2 * M + 1)
  let c : Option ℕ → ℝ := fun i => i.elim 1 fun i => heatFactor i * t ^ (2 * i + 1)
  let κ : Option ℕ → ℕ → ℝ → ℝ := fun i g x =>
    i.elim 0 fun i => nearCoeff M P (g * F.height - x) (2 * i + 1)
  let κ' : Option ℕ → ℝ → ℝ := fun i x =>
    i.elim (√Real.pi / (2 * F.height)) fun i =>
      farCoeff M F.height P ((m ^ 2 + 1 : ℕ) - x / F.height) (2 * i + 1)
  let A' : ℝ := (K₁ + K₂) * (1 + P) ^ (3 * M + 2) + √Real.pi / (2 * F.height)
  have hPt2 : P * t ^ 2 ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ P * t)]
  have hAm : (1 : ℝ) ≤ (m ^ 2 + 1 : ℕ) := by push_cast; linarith [sq_nonneg (m : ℝ)]
  have hκm (i : Option ℕ) (g : ℕ) : Measurable (κ i g) := by
    cases i with
    | none => exact measurable_const
    | some i => exact (measurable_nearCoeff M P _).comp (measurable_const.sub measurable_id)
  have hκm' (i : Option ℕ) : Measurable (κ' i) := by
    cases i with
    | none => exact measurable_const
    | some i =>
      exact (measurable_farCoeff M F.height P _).comp
        (measurable_const.sub (measurable_id.div_const _))
  have h4 := h1 m (Option ℕ) (insertNone (range M)) c
    (fun g x => nearGauss P (g * F.height - x) t)
    (fun x => farGauss F.height P ((m ^ 2 + 1 : ℕ) - x / F.height) t) κ κ'
    ((K₁ + K₂) * (1 + P) ^ (3 * M + 2) * t ^ (2 * M + 1)) A' (by positivity) (by positivity)
    (fun g => (measurable_nearGauss P t).comp (measurable_const.sub measurable_id))
    (measurable_farGauss (by linarith) ht0 hPt2 hh hAm)
    hκm hκm'
    fun x q hq => by
      have hq0 : 0 ≤ q := by
        by_contra h
        have h5 : P / 2 * q < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.mp h)
        linarith [sq_nonneg x]
      have hE : 1 ≤ Real.exp (q / 6) := Real.one_le_exp (by positivity)
      have hc0 : √Real.pi / (2 * F.height) ≤ A' * Real.exp (q / 6) := by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hE)
        simp only [A']
        exact le_add_of_nonneg_left (by positivity)
      refine ⟨fun g hg => ⟨?_, fun i => ?_⟩, ?_, fun i => ?_⟩
      · have hg' : (g : ℝ) ≤ P := by
          have : (g : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hg
          linarith
        have h5 := (h2 P g x q hP1 (Nat.cast_nonneg g) hg' hq).1 t ⟨ht0.le, ht.2⟩ hPt2
        rw [sum_insertNone]
        simp only [c, κ, Option.elim, mul_zero, zero_add]
        refine h5.trans ?_
        gcongr
        linarith
      · cases i with
        | none =>
          simp only [κ, Option.elim, abs_zero]
          positivity
        | some i =>
          have hg' : (g : ℝ) ≤ P := by
            have : (g : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hg
            linarith
          refine ((h2 P g x q hP1 (Nat.cast_nonneg g) hg' hq).2.1 _).trans ?_
          have : K₁ * (1 + P) ^ (3 * M + 2) ≤ A' := by
            have h6 : 0 ≤ K₂ * (1 + P) ^ (3 * M + 2) := by positivity
            have h7 : 0 ≤ √Real.pi / (2 * F.height) := by positivity
            simp only [A']
            linarith
          gcongr
      · have h5 := (h3 P (m ^ 2 + 1 : ℕ) x q hP1 hAm (by push_cast; exact hPm) hq).1 t ht hPt hht
        rw [sum_insertNone]
        simp only [c, κ', Option.elim, one_mul]
        refine h5.trans ?_
        gcongr
        linarith
      · cases i with
        | none =>
          simp only [κ', Option.elim]
          rw [abs_of_nonneg (by positivity)]
          exact hc0
        | some i =>
          refine ((h3 P (m ^ 2 + 1 : ℕ) x q hP1 hAm (by push_cast; exact hPm) hq).2.1 _).trans ?_
          have : K₂ * (1 + P) ^ (3 * M + 2) ≤ A' := by
            have h6 : 0 ≤ K₁ * (1 + P) ^ (3 * M + 2) := by positivity
            have h7 : 0 ≤ √Real.pi / (2 * F.height) := by positivity
            simp only [A']
            linarith
          gcongr
  rw [sum_insertNone] at h4
  have h5 : c none * F.combine B m (κ none) (κ' none) = c₀ := one_mul _
  have h6 (i : ℕ) : c (some i) * F.combine B m (κ (some i)) (κ' (some i)) =
      heatFactor i * t ^ (2 * i + 1) * F.orderCoeff B M m (2 * i + 1) := rfl
  rw [h5] at h4
  simp only [h6] at h4
  rw [reduced_eq]
  rw [growthBound, ← hP]
  have h7 : planeMass F.dir * F.constCoeff B m + ∑ i ∈ range M, planeMass F.dir *
      (heatFactor i * F.orderCoeff B M m (2 * i + 1)) * t ^ (2 * i + 1) = planeMass F.dir *
        (F.constCoeff B m + ∑ i ∈ range M,
          heatFactor i * t ^ (2 * i + 1) * F.orderCoeff B M m (2 * i + 1)) := by
    rw [mul_add, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [h7, ← mul_sub, abs_mul]
  refine (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans (le_of_eq ?_)
  ring

/-- **Expansion of the sum of exponentials in the drift.** -/
theorem exists_driftSum_expansion (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (M : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (l : ℝ), 0 < l →
      (1 + shortLength n (m ^ 2) : ℝ) * l ≤ 1 → 2 * F.height * l ≤ 1 →
        |l * F.driftSum B m l - ∑ j ∈ range (2 * M + 1), F.orderCoeff B M m j * l ^ j| ≤
          K * growthBound n M m * l ^ (2 * M + 1) := by
  classical
  have hh : 0 < F.height := F.height_pos
  obtain ⟨C, hC, h1⟩ := F.exists_combine_error B
  obtain ⟨K₁, hK₁, h2⟩ := exists_near_uniform hh M
  obtain ⟨K₂, hK₂, h3⟩ := exists_far_uniform hh M
  refine ⟨(K₁ + K₂) * C, by positivity, fun m l hl hPl hhl => ?_⟩
  set P : ℝ := (shortLength n (m ^ 2) : ℝ) with hP
  have hPm := shortLength_ge n m
  rw [← hP] at hPm
  have hP1 : 1 ≤ P := by linarith [sq_nonneg (m : ℝ)]
  have hb0 : 0 ≤ (1 + P) ^ (3 * M + 2) := by positivity
  have hl' := pow_nonneg hl.le (2 * M + 1)
  have hAm : (1 : ℝ) ≤ (m ^ 2 + 1 : ℕ) := by push_cast; linarith [sq_nonneg (m : ℝ)]
  have h4 := h1 m ℕ (range (2 * M + 1)) (fun j => l ^ j)
    (fun g x => l * nearExp P (g * F.height - x) l)
    (fun x => l * farExp F.height P ((m ^ 2 + 1 : ℕ) - x / F.height) l)
    (fun j g x => nearCoeff M P (g * F.height - x) j)
    (fun j x => farCoeff M F.height P ((m ^ 2 + 1 : ℕ) - x / F.height) j)
    ((K₁ + K₂) * (1 + P) ^ (3 * M + 2) * l ^ (2 * M + 1)) ((K₁ + K₂) * (1 + P) ^ (3 * M + 2))
    (by positivity) (by positivity)
    (fun g => ((measurable_nearExp P l).comp (measurable_const.sub measurable_id)).const_mul l)
    (((measurable_farExp hh hl P).comp
      (measurable_const.sub (measurable_id.div_const _))).const_mul l)
    (fun j g => (measurable_nearCoeff M P _).comp (measurable_const.sub measurable_id))
    (fun j => (measurable_farCoeff M F.height P _).comp
      (measurable_const.sub (measurable_id.div_const _)))
    fun x q hq => by
      refine ⟨fun g hg => ?_, ?_⟩
      · have hg' : (g : ℝ) ≤ P := by
          have : (g : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hg
          linarith
        obtain ⟨-, h5, h6⟩ := h2 P g x q hP1 (Nat.cast_nonneg g) hg' hq
        refine ⟨(h6 _ l rfl hl.le hPl).trans ?_, fun i => (h5 i).trans ?_⟩ <;> gcongr <;> linarith
      · obtain ⟨-, h5, h6⟩ := h3 P (m ^ 2 + 1 : ℕ) x q hP1 hAm (by push_cast; exact hPm) hq
        refine ⟨(h6 l hl hPl hhl).trans ?_, fun i => (h5 i).trans ?_⟩ <;> gcongr <;> linarith
  have h5 : F.combine B m (fun g x => l * nearExp P (g * F.height - x) l)
      (fun x => l * farExp F.height P ((m ^ 2 + 1 : ℕ) - x / F.height) l) =
        l * F.driftSum B m l := by
    simp only [driftSum, combine, mean, mul_left_comm _ l, integral_const_mul, mul_add, mul_sum,
      mul_ite, mul_zero, hP]
  have h6 : ∑ j ∈ range (2 * M + 1), l ^ j * F.combine B m
      (fun g x => nearCoeff M P (g * F.height - x) j)
        (fun x => farCoeff M F.height P ((m ^ 2 + 1 : ℕ) - x / F.height) j) =
          ∑ j ∈ range (2 * M + 1), F.orderCoeff B M m j * l ^ j :=
    sum_congr rfl fun j _ => mul_comm _ _
  rw [h5, h6] at h4
  rw [growthBound, ← hP]
  refine h4.trans (le_of_eq ?_)
  ring

end NormalFrame

end HearingTetrahedra.InsertionGerm
