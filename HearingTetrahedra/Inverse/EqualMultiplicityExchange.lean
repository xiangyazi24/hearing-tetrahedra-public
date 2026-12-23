import HearingTetrahedra.Inverse.SecondKeyGeometry
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Exchange of roles on two crossing partitions

Two quadruples of areas have the same paired sums on two crossing partitions, but the roles of
the two openings are exchanged on the first one.  If both contrasts are nonzero, the quadruples
agree.  The second part supplies the common labeling of two crossing partitions of the four
faces.
-/

noncomputable section

namespace HearingTetrahedra.Inverse

open TetraGram AreaNormals.PairedGram

/-- The two exchange identities and the common area product are contradictory
for nonzero contrasts of either sign. -/
theorem exchange_contradiction {s p q a b : ℝ}
    (hs : 0 < s) (hp : p ≠ 0) (hq : q ≠ 0) (hne : a ≠ b)
    (hdp : 0 < denom (s + p)) (hdm : 0 < denom (s - p))
    (h₁ : xprod s p q a * denom (s - p) = yprod s p q b * denom (s + p))
    (h₂ : xprod s p q b * denom (s - p) = yprod s p q a * denom (s + p))
    (hP : xprod s p q a * yprod s p q a = xprod s p q b * yprod s p q b)
    (ha : |a| < 2) (hb : |b| < 2) : False := by
  have hne' : -a ≠ -b := fun h => hne (neg_injective h)
  have ha' : |-a| < 2 := by rwa [abs_neg]
  have hb' : |-b| < 2 := by rwa [abs_neg]
  -- a positive first contrast allows either sign of the second one
  have main : ∀ {p a b : ℝ}, 0 < p → a ≠ b → |a| < 2 → |b| < 2 →
      0 < denom (s + p) → 0 < denom (s - p) →
      xprod s p q a * denom (s - p) = yprod s p q b * denom (s + p) →
      xprod s p q b * denom (s - p) = yprod s p q a * denom (s + p) →
      xprod s p q a * yprod s p q a = xprod s p q b * yprod s p q b → False := by
    intro p a b hp hne ha hb hdp hdm h₁ h₂ hP
    rcases lt_or_gt_of_ne hq with hq' | hq'
    · have hx (r : ℝ) : xprod s p (-q) (-r) = xprod s p q r := by unfold xprod; ring
      have hy (r : ℝ) : yprod s p (-q) (-r) = yprod s p q r := by unfold yprod; ring
      exact exclude_second_key (a := -a) (b := -b) hs hp (neg_pos.mpr hq')
        (fun h => hne (neg_injective h)) hdp hdm
        (by rw [hx, hy]; exact h₁) (by rw [hx, hy]; exact h₂)
        (by rw [hx, hy, hx, hy]; exact hP) (by rwa [abs_neg]) (by rwa [abs_neg])
    · exact exclude_second_key hs hp hq' hne hdp hdm h₁ h₂ hP ha hb
  rcases lt_or_gt_of_ne hp with hp' | hp'
  · have hx (r : ℝ) : xprod s (-p) q (-r) = yprod s p q r := by unfold xprod yprod; ring
    have hy (r : ℝ) : yprod s (-p) q (-r) = xprod s p q r := by unfold xprod yprod; ring
    have e1 : s + -p = s - p := by ring
    have e2 : s - -p = s + p := by ring
    exact main (neg_pos.mpr hp') hne' ha' hb' (by rwa [e1]) (by rwa [e2])
      (by rw [hx, hy, e1, e2]; exact h₂.symm) (by rw [hx, hy, e1, e2]; exact h₁.symm)
      (by rw [hx, hy, hx, hy]; linear_combination hP)
  · exact main hp' hne ha hb hdp hdm h₁ h₂ hP

/-- The strict triangle inequality for one pair of areas with unit resultant. -/
theorem pair_difference_lt {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x < 1)
    (h : (a + b) ^ 2 - 1 = 2 * (a * b) * (1 + x)) : |a - b| < 1 := by
  have hp : 0 < (a * b) * (1 - x) := mul_pos (mul_pos ha hb) (by linarith)
  apply abs_lt_of_sq_lt_sq _ zero_le_one
  nlinarith

/-- Exchanged roles on the first of two crossing partitions, unit resultant. -/
theorem areas_eq_of_exchange_unit {A B : Face → ℝ} {x y : ℝ}
    (posA : ∀ i, 0 < A i) (posB : ∀ i, 0 < B i)
    (hx : x < 1) (hx' : -1 < x) (hy : y < 1) (hy' : -1 < y)
    (hs : A 0 + A 1 + (A 2 + A 3) = B 0 + B 1 + (B 2 + B 3))
    (h01 : A 0 + A 1 = B 0 + B 1) (h02 : A 0 + A 2 = B 0 + B 2)
    (a01 : (A 0 + A 1) ^ 2 - 1 = 2 * (A 0 * A 1) * (1 + x))
    (a23 : (A 2 + A 3) ^ 2 - 1 = 2 * (A 2 * A 3) * (1 + y))
    (b01 : (B 0 + B 1) ^ 2 - 1 = 2 * (B 0 * B 1) * (1 + y))
    (b23 : (B 2 + B 3) ^ 2 - 1 = 2 * (B 2 * B 3) * (1 + x))
    (hprod : A 0 * A 1 * (A 2 * A 3) = B 0 * B 1 * (B 2 * B 3))
    (hp : A 0 + A 1 ≠ A 2 + A 3) (hq : A 0 + A 2 ≠ A 1 + A 3) : ∀ i, A i = B i := by
  have hr : hadamardR A = hadamardR B := by
    by_contra hne
    have sS : hadamardS A = hadamardS B := by unfold hadamardS; linarith
    have sP : hadamardP A = hadamardP B := by unfold hadamardP; linarith
    have sQ : hadamardQ A = hadamardQ B := by unfold hadamardQ; linarith
    have x1 := hadamard_xprod A
    have y1 := hadamard_yprod A
    have x2 := hadamard_xprod_second A B sS sP sQ
    have y2 := hadamard_yprod_second A B sS sP sQ
    have dp := hadamard_denom_plus A
    have dm := hadamard_denom_minus A
    have h23 : A 2 + A 3 = B 2 + B 3 := by linarith
    have bound {C : Face → ℝ} (h1 : |C 0 - C 1| < 1) (h2 : |C 2 - C 3| < 1) :
        |hadamardR C| < 2 := by
      unfold hadamardR
      rw [abs_lt] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    refine exchange_contradiction (s := hadamardS A) (p := hadamardP A) (q := hadamardQ A)
      ?_ ?_ ?_ hne ?_ ?_ ?_ ?_ ?_
      (bound (pair_difference_lt (posA 0) (posA 1) hx a01)
        (pair_difference_lt (posA 2) (posA 3) hy a23))
      (bound (pair_difference_lt (posB 0) (posB 1) hy b01)
        (pair_difference_lt (posB 2) (posB 3) hx b23))
    · unfold hadamardS
      linarith [posA 0, posA 1, posA 2, posA 3]
    · unfold hadamardP
      intro h
      apply hp
      linarith
    · unfold hadamardQ
      intro h
      apply hq
      linarith
    · rw [dp, a01]
      exact mul_pos (mul_pos two_pos (mul_pos (posA 0) (posA 1))) (by linarith)
    · rw [dm, a23]
      exact mul_pos (mul_pos two_pos (mul_pos (posA 2) (posA 3))) (by linarith)
    · rw [x1, y2, dm, dp, a23, h01, b01]
      linear_combination 2 * (1 + y) * hprod
    · rw [x2, y1, dm, dp, a01, h23, b23]
      linear_combination -(2 * (1 + x)) * hprod
    · rw [x1, y1, x2, y2]
      exact hprod
  unfold hadamardR at hr
  intro i
  fin_cases i
  · change A 0 = B 0
    linarith
  · change A 1 = B 1
    linarith
  · change A 2 = B 2
    linarith
  · change A 3 = B 3
    linarith

/-- Exchanged roles on the first of two crossing partitions, with an arbitrary
positive common resultant. -/
theorem areas_eq_of_exchange {A B : Face → ℝ} {Q x y : ℝ} (hQ : 0 < Q)
    (posA : ∀ i, 0 < A i) (posB : ∀ i, 0 < B i)
    (hx : x < 1) (hx' : -1 < x) (hy : y < 1) (hy' : -1 < y)
    (hs : A 0 + A 1 + (A 2 + A 3) = B 0 + B 1 + (B 2 + B 3))
    (h01 : A 0 + A 1 = B 0 + B 1) (h02 : A 0 + A 2 = B 0 + B 2)
    (a01 : (A 0 + A 1) ^ 2 - Q ^ 2 = 2 * (A 0 * A 1) * (1 + x))
    (a23 : (A 2 + A 3) ^ 2 - Q ^ 2 = 2 * (A 2 * A 3) * (1 + y))
    (b01 : (B 0 + B 1) ^ 2 - Q ^ 2 = 2 * (B 0 * B 1) * (1 + y))
    (b23 : (B 2 + B 3) ^ 2 - Q ^ 2 = 2 * (B 2 * B 3) * (1 + x))
    (hprod : A 0 * A 1 * (A 2 * A 3) = B 0 * B 1 * (B 2 * B 3))
    (hp : A 0 + A 1 ≠ A 2 + A 3) (hq : A 0 + A 2 ≠ A 1 + A 3) : ∀ i, A i = B i := by
  have sum_eq {a b c d : ℝ} (h : a + b = c + d) : a / Q + b / Q = c / Q + d / Q := by
    rw [← add_div, ← add_div, h]
  have sq_eq {a b z : ℝ} (h : (a + b) ^ 2 - Q ^ 2 = 2 * (a * b) * (1 + z)) :
      (a / Q + b / Q) ^ 2 - 1 = 2 * (a / Q * (b / Q)) * (1 + z) := by
    field_simp
    linear_combination h
  have ne_div {a b c d : ℝ} (h : a + b ≠ c + d) : a / Q + b / Q ≠ c / Q + d / Q := by
    rw [← add_div, ← add_div]
    intro he
    exact h ((div_left_inj' hQ.ne').mp he)
  have h := areas_eq_of_exchange_unit (A := fun i => A i / Q) (B := fun i => B i / Q)
    (fun i => div_pos (posA i) hQ) (fun i => div_pos (posB i) hQ) hx hx' hy hy'
    (by
      have := congrArg (fun z : ℝ => z / Q) hs
      simpa only [add_div] using this)
    (sum_eq h01) (sum_eq h02) (sq_eq a01) (sq_eq a23) (sq_eq b01) (sq_eq b23)
    (by
      field_simp
      linear_combination hprod)
    (ne_div hp) (ne_div hq)
  intro i
  exact (div_left_inj' hQ.ne').mp (h i)

/-- Two ordered pairs of faces have the same members. -/
def SamePair (a b c d : Face) : Prop := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

instance (a b c d : Face) : Decidable (SamePair a b c d) := by
  unfold SamePair
  infer_instance

/-- A symmetric expression takes the same value on equal pairs. -/
theorem SamePair.apply_eq {a b c d : Face} (h : SamePair a b c d) {α : Type*}
    (f : Face → Face → α) (hf : ∀ i j, f i j = f j i) : f a b = f c d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact hf _ _

/-- Relabeling preserves equality of pairs. -/
theorem SamePair.map {a b c d : Face} (h : SamePair a b c d) (σ : Face → Face) :
    SamePair (σ a) (σ b) (σ c) (σ d) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Two ordered pair partitions of four labels agree, are exchanged, or cross;
crossing partitions have a common labeling. -/
private theorem pair_partition_cases : ∀ i j k l : Face,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    (SamePair i j 0 1 ∧ SamePair k l 2 3) ∨ (SamePair i j 2 3 ∧ SamePair k l 0 1) ∨
      ∃ a b c d : Face, (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
        SamePair a b 0 1 ∧ SamePair c d 2 3 ∧ SamePair a c i j ∧ SamePair b d k l := by
  intro i j k l hij hik hil hjk hjl hkl
  have h : (SamePair i j 0 1 ∧ SamePair k l 2 3) ∨ (SamePair i j 2 3 ∧ SamePair k l 0 1) ∨
      (let a := if i = 0 ∨ i = 1 then i else j
       let c := if i = 0 ∨ i = 1 then j else i
       let b := if k = 0 ∨ k = 1 then k else l
       let d := if k = 0 ∨ k = 1 then l else k
       (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
        SamePair a b 0 1 ∧ SamePair c d 2 3 ∧ SamePair a c i j ∧ SamePair b d k l) := by
    revert i j k l
    decide
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨_, _, _, _, h⟩)

/-- Two face orderings give the same opposite partition, the exchanged one, or
crossing partitions with a common labeling. -/
theorem face_partition_cases (ρ τ : Equiv.Perm Face) :
    (SamePair (τ 0) (τ 1) (ρ 0) (ρ 1) ∧ SamePair (τ 2) (τ 3) (ρ 2) (ρ 3)) ∨
    (SamePair (τ 0) (τ 1) (ρ 2) (ρ 3) ∧ SamePair (τ 2) (τ 3) (ρ 0) (ρ 1)) ∨
    ∃ e : Equiv.Perm Face,
      SamePair (e 0) (e 1) (ρ 0) (ρ 1) ∧ SamePair (e 2) (e 3) (ρ 2) (ρ 3) ∧
      SamePair (e 0) (e 2) (τ 0) (τ 1) ∧ SamePair (e 1) (e 3) (τ 2) (τ 3) := by
  have ne {i j : Face} (h : i ≠ j) : ρ.symm (τ i) ≠ ρ.symm (τ j) :=
    ρ.symm.injective.ne (τ.injective.ne h)
  have back (i : Face) : ρ (ρ.symm (τ i)) = τ i := ρ.apply_symm_apply _
  rcases pair_partition_cases (ρ.symm (τ 0)) (ρ.symm (τ 1)) (ρ.symm (τ 2)) (ρ.symm (τ 3))
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨a, b, c, d, hd, h1, h2, h3, h4⟩
  · left
    have h1' := h1.map ρ
    have h2' := h2.map ρ
    simp only [back] at h1' h2'
    exact ⟨h1', h2'⟩
  · right; left
    have h1' := h1.map ρ
    have h2' := h2.map ρ
    simp only [back] at h1' h2'
    exact ⟨h1', h2'⟩
  · right; right
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hd
    have hinj : Function.Injective ![a, b, c, d] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    let σ : Equiv.Perm Face := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
    have h3' := h3.map ρ
    have h4' := h4.map ρ
    simp only [back] at h3' h4'
    exact ⟨σ.trans ρ, h1.map ρ, h2.map ρ, h3', h4'⟩

end HearingTetrahedra.Inverse
