import HearingTetrahedra.CumulativeOrders.BallsArea

/-!
# Positive slack in the three balanced normal orders
The slack is positive for a singleton diameter and for a strict maximizer.
-/

noncomputable section
namespace HearingTetrahedra.CumulativeOrders
namespace AltitudeOrders

open FourFacePaths TetraGram CumulativeOrders
open Module InnerProductGeometry
open WithLp
open scoped RealInnerProductSpace BigOperators

/-- Excess squared distance of either intermediate point over the midpoint radius squared. -/
def normalSlack (B : Fin 3 → Point) (n : Point) (i : Fin 3) : ℝ :=
  ‖B i‖ ^ 2 - ⟪n, B i⟫

/-- The three source orders; the first step is the distinguished singleton. -/
def rows (B : Fin 3 → Point) (n : Point) : Fin 3 → Fin 4 → Point :=
  cumulativeOrdersOfSteps (![n, -B 0, -B 1, -B 2] : Face → Point)

/-- The first extra point in each row is the complement of this step. -/
private def left : Fin 3 → Fin 3 := ![0, 0, 1]

/-- The second extra point in each row is this step. -/
private def right : Fin 3 → Fin 3 := ![1, 2, 2]

/-- The pair of extra labels in the orders is 01, 02, 12 in that order. -/
private theorem row_eq (B : Fin 3 → Point) (n : Point) (hs : n = ∑ i, B i) (k : Fin 3) :
    rows B n k = (![0, n, n - B (left k), B (right k)] : Fin 4 → Point) := by
  subst n
  funext j
  fin_cases k <;> fin_cases j <;>
    simp [rows, cumulativeOrdersOfSteps, cumulativeOrders, left, right, Fin.sum_univ_three,
      Matrix.cons_val] <;> abel

/-- A finite exact winner set, including assigned attained minima for losing rows. -/
def StrictMaxCount (P : Fin 3 → Fin 4 → Point) (m : ℕ) : Prop :=
  ∃ (r : Fin 3 → ℝ) (I : Finset (Fin 3)),
    (∀ k, MinimumRadius (P k) (r k)) ∧ I.card = m ∧
    (∀ k, k ∈ I ↔ ∀ j, r j ≤ r k) ∧
    ∀ k ∈ I, ∃ O, PositiveBall (P k) O (r k)

/-- A positive ball has the least radius. -/
theorem min_of_positive {P : Fin 4 → Point} {O : Point} {r : ℝ}
    (h : PositiveBall P O r) : MinimumRadius P r := by
  obtain ⟨he, w, hw, hs, hm⟩ := h
  exact minimumRadius_of_sphere_weights P O (fun j => (he j).le) (fun j : Fin 4 => j)
    w (fun j => (hw j).le) hs hm he (by decide)

/-- Expansion of the squared distance to the midpoint. -/
private theorem mid_sq (x n : Point) :
    ‖x - (1 / 2 : ℝ) • n‖ ^ 2 =
      (‖n‖ / 2) ^ 2 + (‖x‖ ^ 2 - ⟪n, x⟫) := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm n x, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

/-- Nonpositive slack means membership in the closed diameter ball. -/
private theorem mid_test (x n : Point) :
    ‖x - (1 / 2 : ℝ) • n‖ ≤ ‖n‖ / 2 ↔ ‖x‖ ^ 2 - ⟪n, x⟫ ≤ 0 := by
  have h := mid_sq x n
  constructor
  · intro hle
    have hh := pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith
  · intro hle
    by_contra! hgt
    have hp : 0 < ‖x - (1 / 2 : ℝ) • n‖ + ‖n‖ / 2 := by linarith [norm_nonneg n]
    nlinarith [mul_pos (sub_pos.mpr hgt) hp]

/-- A point and its complement have the same distance from the midpoint. -/
private theorem complement (n x : Point) :
    ‖(n - x) - (1 / 2 : ℝ) • n‖ = ‖x - (1 / 2 : ℝ) • n‖ := by
  rw [show n - x - (1 / 2 : ℝ) • n = -(x - (1 / 2 : ℝ) • n) by module, norm_neg]

/-- At most half the endpoint distance forces the enclosing center to be the midpoint. -/
private theorem center_eq_mid (O n : Point) (h₀ : ‖(0 : Point) - O‖ ≤ ‖n‖ / 2)
    (h₁ : ‖n - O‖ ≤ ‖n‖ / 2) : O = (1 / 2 : ℝ) • n := by
  rw [zero_sub, norm_neg] at h₀
  have p := pow_le_pow_left₀ (norm_nonneg _) h₀ 2
  have q := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  rw [norm_sub_sq_real] at q
  have h := mid_sq O n
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  nlinarith only [p, q, h, sq_nonneg ‖O - (1 / 2 : ℝ) • n‖]

/-- All slacks are nonpositive exactly when the midpoint encloses all three rows. -/
private theorem mid_encloses_iff (B : Fin 3 → Point) (n : Point) (hs : n = ∑ i, B i) :
    (∀ k, Encloses (rows B n k) ((1 / 2 : ℝ) • n) (‖n‖ / 2)) ↔
      ∀ i, normalSlack B n i ≤ 0 := by
  constructor
  · intro he i
    apply (mid_test (B i) n).mp
    fin_cases i
    · change ‖B 0 - (1 / 2 : ℝ) • n‖ ≤ ‖n‖ / 2
      have h := he 0 2
      rw [row_eq B n hs 0] at h
      change ‖(n - B 0) - (1 / 2 : ℝ) • n‖ ≤ ‖n‖ / 2 at h
      rw [complement] at h
      exact h
    · change ‖B 1 - (1 / 2 : ℝ) • n‖ ≤ ‖n‖ / 2
      have h := he 0 3
      rw [row_eq B n hs 0] at h
      change ‖B 1 - (1 / 2 : ℝ) • n‖ ≤ ‖n‖ / 2 at h
      exact h
    · change ‖B 2 - (1 / 2 : ℝ) • n‖ ≤ ‖n‖ / 2
      have h := he 1 3
      rw [row_eq B n hs 1] at h
      change ‖B 2 - (1 / 2 : ℝ) • n‖ ≤ ‖n‖ / 2 at h
      exact h
  · intro h k j
    rw [row_eq B n hs k]
    fin_cases j
    · change ‖(0 : Point) - (1 / 2 : ℝ) • n‖ ≤ ‖n‖ / 2
      rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      linarith
    · change ‖n - (1 / 2 : ℝ) • n‖ ≤ ‖n‖ / 2
      rw [show n - (1 / 2 : ℝ) • n = (1 / 2 : ℝ) • n by module, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      linarith
    · change ‖(n - B (left k)) - (1 / 2 : ℝ) • n‖ ≤ _
      rw [complement]
      exact (mid_test _ _).mpr (h _)
    · exact (mid_test _ _).mpr (h _)

/-- The maximum attained radius exceeds the singleton radius iff some slack is positive. -/
theorem radius_gap_iff_pos_slack (B : Fin 3 → Point) (n : Point) (hs : n = ∑ i, B i)
    (r : Fin 3 → ℝ) (hr : ∀ k, MinimumRadius (rows B n k) (r k)) :
    (∃ k, ‖n‖ / 2 < r k) ↔ ∃ i, 0 < normalSlack B n i := by
  constructor
  · rintro ⟨k, hk⟩
    by_contra! h
    exact hk.not_ge ((hr k).2 _ _ ((mid_encloses_iff B n hs).mpr h k))
  · rintro ⟨i, hi⟩
    by_contra! h
    have hall : ∀ k, Encloses (rows B n k) ((1 / 2 : ℝ) • n) (‖n‖ / 2) := by
      intro k
      obtain ⟨O, hO⟩ := (hr k).1
      have h₀ := (hO 0).trans (h k)
      have h₁ := (hO 1).trans (h k)
      rw [row_eq B n hs k] at h₀ h₁
      have hM := center_eq_mid O n h₀ h₁
      rw [← hM]
      exact fun j => (hO j).trans (h k)
    exact hi.not_ge ((mid_encloses_iff B n hs).mp hall i)

/-- A signed translation preserves the norm of a point difference. -/
private theorem norm_signed_sub {ε : ℝ} (hε : |ε| = 1) (t p q : Point) :
    ‖(ε • p + t) - (ε • q + t)‖ = ‖p - q‖ := by
  rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, hε, one_mul]

/-- A signed translation and a vertex permutation preserve the minimum radius. -/
private theorem min_signed {P Q : Fin 4 → Point} {r ε : ℝ} {t : Point}
    (h : MinimumRadius P r) (hε : |ε| = 1) (τ : Equiv.Perm (Fin 4))
    (hQ : ∀ i, Q i = ε • P (τ i) + t) : MinimumRadius Q r := by
  have he : ε * ε = 1 := by
    have hh := congrArg (fun x : ℝ => x ^ 2) hε
    rw [sq_abs, one_pow, pow_two] at hh
    exact hh
  let e : Point ≃ Point :=
    ⟨fun p => ε • p + t, fun p => ε • (p - t),
      fun p => by
        change ε • (ε • p + t - t) = p
        rw [add_sub_cancel_right, smul_smul, he, one_smul],
      fun p => by
        change ε • (ε • (p - t)) + t = p
        rw [smul_smul, he, one_smul, sub_add_cancel]⟩
  exact h.congr_order e τ (norm_signed_sub hε t) hQ

/-- A signed translation and a vertex permutation preserve positive sphere weights. -/
private theorem pos_signed {P Q : Fin 4 → Point} {O t : Point} {r ε : ℝ}
    (h : PositiveBall P O r) (hε : |ε| = 1) (τ : Equiv.Perm (Fin 4))
    (hQ : ∀ i, Q i = ε • P (τ i) + t) : PositiveBall Q (ε • O + t) r := by
  obtain ⟨hsph, w, hw, hsum, hcen⟩ := h
  refine ⟨fun i => ?_, w ∘ τ, fun i => hw (τ i), (Equiv.sum_comp τ w).trans hsum, ?_⟩
  · rw [hQ, norm_signed_sub hε]
    exact hsph (τ i)
  · calc
      ∑ i, (w ∘ τ) i • Q i = ∑ i, w (τ i) • (ε • P (τ i) + t) := by
        exact Finset.sum_congr rfl (fun i _ => by simp only [Function.comp_apply, hQ])
      _ = ∑ i, w i • (ε • P i + t) := Equiv.sum_comp τ (fun i => w i • (ε • P i + t))
      _ = (∑ i, ε • (w i • P i)) + ∑ i, w i • t := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by rw [smul_add, smul_comm (w i) ε])
      _ = ε • O + t := by
        rw [← Finset.smul_sum, hcen, ← Finset.sum_smul, hsum, one_smul]

/-- Reversal, translation and permutation act on the entire winner set by pullback. -/
theorem StrictMaxCount.congr_signed_orders {P Q : Fin 3 → Fin 4 → Point} {m : ℕ}
    (h : StrictMaxCount P m) (σ : Equiv.Perm (Fin 3))
    (hQ : ∀ i, ∃ (ε : ℝ) (t : Point) (τ : Equiv.Perm (Fin 4)),
      |ε| = 1 ∧ ∀ j, Q i j = ε • P (σ i) (τ j) + t) : StrictMaxCount Q m := by
  classical
  obtain ⟨r, I, hmin, hc, hI, hp⟩ := h
  let J := I.map σ.symm.toEmbedding
  have hJ (i : Fin 3) : i ∈ J ↔ σ i ∈ I := by
    change i ∈ I.map σ.symm.toEmbedding ↔ _
    constructor
    · intro hi
      obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hi
      have hx : σ.symm a = i := he
      rw [← hx, σ.apply_symm_apply]
      exact ha
    · intro hi
      exact Finset.mem_map.mpr ⟨σ i, hi, σ.symm_apply_apply i⟩
  refine ⟨r ∘ σ, J, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨ε, t, τ, hε, he⟩ := hQ i
    exact min_signed (hmin (σ i)) hε τ he
  · simpa [J] using hc
  · intro i
    rw [hJ, hI]
    constructor
    · intro hall j
      exact hall (σ j)
    · intro hall j
      simpa only [Function.comp_apply, σ.apply_symm_apply] using hall (σ.symm j)
  · intro i hi
    obtain ⟨O, hO⟩ := hp (σ i) ((hJ i).mp hi)
    obtain ⟨ε, t, τ, hε, he⟩ := hQ i
    exact ⟨ε • O + t, pos_signed hO hε τ he⟩

/-- Swapping adjacent step labels permutes the three unoriented orders,
with a signed translation and vertex relabeling in each order. -/
private theorem strictMaxCount_adjacent_swap {m : ℕ} (u : Face → Point) (hu : u 0 + u 1 + u 2 + u 3 = 0)
    (h : StrictMaxCount (cumulativeOrdersOfSteps u) m) (i : Fin 3) :
    StrictMaxCount (cumulativeOrdersOfSteps (u ∘ Equiv.swap i.castSucc i.succ)) m := by
  have hlast : u 3 = -(u 0 + u 1 + u 2) := eq_neg_of_add_eq_zero_right hu
  fin_cases i
  · change StrictMaxCount (cumulativeOrdersOfSteps (u ∘ Equiv.swap 0 1)) m
    apply h.congr_signed_orders (Equiv.swap 0 1)
    intro j
    fin_cases j
    · exact ⟨-1, u 0 + u 1, Equiv.swap 0 2, by norm_num, by
        intro k
        fin_cases k <;> simp [cumulativeOrdersOfSteps, cumulativeOrders,
          Equiv.swap_apply_def, Matrix.cons_val] <;> abel⟩
    · refine ⟨-1, u 0 + u 1, Equiv.swap 0 2, by norm_num, ?_⟩
      intro k
      fin_cases k <;> simp [cumulativeOrdersOfSteps, cumulativeOrders,
        Equiv.swap_apply_def, Matrix.cons_val] <;> abel
    · refine ⟨-1, u 0 + u 1 + u 2, (Equiv.swap 0 3).trans (Equiv.swap 1 2),
        by norm_num, ?_⟩
      intro k
      fin_cases k <;> simp [cumulativeOrdersOfSteps, cumulativeOrders,
        Equiv.swap_apply_def, Matrix.cons_val] <;> abel
  · change StrictMaxCount (cumulativeOrdersOfSteps (u ∘ Equiv.swap 1 2)) m
    apply h.congr_signed_orders (Equiv.swap 1 2)
    intro j
    fin_cases j
    · refine ⟨-1, u 0, (Equiv.swap 0 1).trans (Equiv.swap 2 3), by norm_num, ?_⟩
      intro k
      fin_cases k <;> simp [cumulativeOrdersOfSteps, cumulativeOrders,
        Equiv.swap_apply_def, Matrix.cons_val]
      abel
    · refine ⟨1, 0, Equiv.refl _, by norm_num, ?_⟩
      intro k
      fin_cases k <;> simp [cumulativeOrdersOfSteps, cumulativeOrders,
        Equiv.swap_apply_def, Matrix.cons_val]
      abel
    · refine ⟨1, 0, Equiv.refl _, by norm_num, ?_⟩
      intro k
      fin_cases k <;> simp [cumulativeOrdersOfSteps, cumulativeOrders,
        Equiv.swap_apply_def, Matrix.cons_val]
      abel
  · change StrictMaxCount (cumulativeOrdersOfSteps (u ∘ Equiv.swap 2 3)) m
    apply h.congr_signed_orders (Equiv.swap 0 1)
    intro j
    fin_cases j
    · refine ⟨1, 0, Equiv.refl _, by norm_num, ?_⟩
      intro k
      fin_cases k <;> simp [cumulativeOrdersOfSteps, cumulativeOrders,
        Equiv.swap_apply_def, Matrix.cons_val, hlast]
    · refine ⟨1, 0, Equiv.refl _, by norm_num, ?_⟩
      intro k
      fin_cases k <;> simp [cumulativeOrdersOfSteps, cumulativeOrders,
        Equiv.swap_apply_def, Matrix.cons_val, hlast]
    · refine ⟨-1, u 0, (Equiv.swap 0 1).trans (Equiv.swap 2 3), by norm_num, ?_⟩
      intro k
      fin_cases k <;> simp [cumulativeOrdersOfSteps, cumulativeOrders,
        Equiv.swap_apply_def, Matrix.cons_val, hlast]
      abel

/-- For balanced step vectors the full strict winner count is independent of
the initial labeling of the four vectors. -/
theorem strictMaxCount_cumulative_relabel {m : ℕ} (u : Face → Point) (hu : u 0 + u 1 + u 2 + u 3 = 0)
    (h : StrictMaxCount (cumulativeOrdersOfSteps u) m) (σ : Equiv.Perm Face) :
    StrictMaxCount (cumulativeOrdersOfSteps (u ∘ σ)) m := by
  refine Submonoid.induction_of_closure_eq_top_right (M := Equiv.Perm Face)
    (motive := fun ρ => StrictMaxCount (cumulativeOrdersOfSteps (u ∘ ρ)) m)
    (Equiv.Perm.mclosure_swap_castSucc_succ 3) σ ?_ ?_
  · have hId : u ∘ (1 : Equiv.Perm Face) = u := by
      funext i
      rfl
    simpa only [hId] using h
  · intro ρ _ hψ hρ
    obtain ⟨i, rfl⟩ := hψ
    apply strictMaxCount_adjacent_swap (u ∘ ρ) ?_ hρ i
    simpa only [Fin.sum_univ_four, Function.comp_apply, hu] using Equiv.sum_comp ρ u

/-- The multiplicity on the three unoriented orders of the outward area vectors. In the strict case, multiplicity two gives the type `interior 1` and multiplicity three the type `interior 2`. -/
def ShapeStrictMaxCount (v : Face → Point) (m : ℕ) : Prop :=
  StrictMaxCount (cumulativeOrdersOfSteps
    (fun i => toLp 2 (AreaNormals.outwardAreaVector v i))) m

/-- Shape-level winner data may be read in any face order, retaining every tied maximum. -/
theorem ShapeStrictMaxCount.at_order {v : Face → Point} {m : ℕ}
    (h : ShapeStrictMaxCount v m) (σ : Equiv.Perm Face) :
    StrictMaxCount (cumulativeOrdersOfSteps
      (fun i => toLp 2 (AreaNormals.outwardAreaVector v (σ i)))) m := by
  apply strictMaxCount_cumulative_relabel _ ?_ h σ
  have hb := congrArg (toLp 2) (AreaNormals.outward_balance v (Equiv.refl Face))
  simpa only [Equiv.refl_apply, toLp_add, toLp_zero] using hb

end AltitudeOrders
end HearingTetrahedra.CumulativeOrders
