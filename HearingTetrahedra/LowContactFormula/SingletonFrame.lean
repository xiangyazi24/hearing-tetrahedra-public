import HearingTetrahedra.LowContactFormula.PairFrame
import HearingTetrahedra.LowContactFormula.SingletonWall
import HearingTetrahedra.LowContactFormula.TripleGeometry

/-!
# The transverse frame of a singleton

The three labels opposite a singleton are projected to the plane orthogonal to the singleton.  The
directions of the projections are the unit normals of the walls, and the plane is measured in units
of half the length of the singleton.
-/

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

open TetraGram CumulativeOrders ContactTypes LowContact

variable {a : Fin 4 → Point}

/-- The distance of the wall of a label. -/
def tripleWall (a : Fin 4 → Point) (i : Fin 3) : ℝ :=
  -tripleExcess a i / √(gramMinor (a 0) (triple a i))

/-- A frame of the plane orthogonal to the singleton, with the directions of the three labels. -/
structure TripleFrame (a : Fin 4 → Point) (e : Fin 2 → Point) (α : Fin 3 → ℝ) : Prop where
  orthonormal : Orthonormal ℝ e
  perp : ∀ k, ⟪e k, a 0⟫ = 0
  /-- The frame completes the singleton. -/
  split : ∀ v : Point, ‖v‖ ^ 2 = ⟪(‖a 0‖)⁻¹ • a 0, v⟫ ^ 2 + ∑ k, ⟪e k, v⟫ ^ 2
  first : ∀ i, ‖a 0‖ * ⟪e 0, triple a i⟫ = √(gramMinor (a 0) (triple a i)) * Real.cos (α i)
  second : ∀ i, ‖a 0‖ * ⟪e 1, triple a i⟫ = √(gramMinor (a 0) (triple a i)) * Real.sin (α i)

/-- Polar coordinates of a point of the plane. -/
private theorem exists_angle {x y m : ℝ} (h : x ^ 2 + y ^ 2 = m) :
    ∃ α : ℝ, x = √m * Real.cos α ∧ y = √m * Real.sin α := by
  let z : ℂ := ⟨x, y⟩
  have h1 : ‖z‖ = √m := by
    rw [← h, ← Real.sqrt_sq (norm_nonneg z), ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    congr 1
    ring
  refine ⟨Complex.arg z, ?_, ?_⟩
  · rw [← h1, Complex.norm_mul_cos_arg]
  · rw [← h1, Complex.norm_mul_sin_arg]

/-- **The transverse frame exists.** -/
theorem exists_tripleFrame (hm : ∀ i, 0 < gramMinor (a 0) (triple a i)) :
    ∃ e α, TripleFrame a e α := by
  have hdef (u v : Point) : gramMinor u v = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := rfl
  have hA0 : a 0 ≠ 0 := fun h => by
    have h1 := hm 0
    rw [hdef, h, norm_zero, inner_zero_left] at h1
    norm_num at h1
  have hL : 0 < ‖a 0‖ := norm_pos_iff.mpr hA0
  set b₁ := triple a 0 with hb₁
  let y : Point := ‖a 0‖ ^ 2 • b₁ - ⟪a 0, b₁⟫ • a 0
  have hAy : ⟪a 0, y⟫ = 0 := by
    simp only [y]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hy : y ≠ 0 := fun h0 => by
    have h4 : ⟪b₁, y⟫ = gramMinor (a 0) b₁ := by
      simp only [y]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm (a 0) b₁, hdef]
      ring
    rw [h0, inner_zero_right] at h4
    exact (hm 0).ne h4
  obtain ⟨b, hb0, -⟩ := exists_adapted_basis (by simp) hA0 hy hAy
  have hbA (i : Fin 3) (hi : i ≠ 0) : ⟪b i, a 0⟫ = 0 := by
    have h1 : a 0 = ‖a 0‖ • b 0 := by rw [hb0, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    rw [h1, real_inner_smul_right, b.orthonormal.2 hi, mul_zero]
  have hsplit (v : Point) : ‖v‖ ^ 2 = ⟪(‖a 0‖)⁻¹ • a 0, v⟫ ^ 2 +
      ∑ k : Fin 2, ⟪b k.succ, v⟫ ^ 2 := by
    rw [Fin.sum_univ_two, ← hb0]
    exact norm_sq_basis b v
  have h1 (i : Fin 3) : (‖a 0‖ * ⟪b 1, triple a i⟫) ^ 2 + (‖a 0‖ * ⟪b 2, triple a i⟫) ^ 2 =
      gramMinor (a 0) (triple a i) := by
    have h2 := hsplit (triple a i)
    rw [Fin.sum_univ_two, real_inner_smul_left] at h2
    change _ = _ + (⟪b 1, triple a i⟫ ^ 2 + ⟪b 2, triple a i⟫ ^ 2) at h2
    rw [hdef, h2]
    field_simp
    ring
  choose α h3 h4 using fun i => exists_angle (h1 i)
  refine ⟨fun k => b k.succ, α, ?_, fun k => hbA _ (Fin.succ_ne_zero k), hsplit, h3, h4⟩
  exact b.orthonormal.comp _ (Fin.succ_injective 2)

/-- The place in the frame, in units of half the length of the singleton. -/
def unitShift (a : Fin 4 → Point) (z : ℝ × ℝ) : ℝ × ℝ := (‖a 0‖ / 2 * z.1, ‖a 0‖ / 2 * z.2)

namespace TripleFrame

variable {e : Fin 2 → Point} {α : Fin 3 → ℝ}

/-- The inner product of the displacement with a label, in the coordinates of the frame. -/
theorem inner_shift (F : TripleFrame a e α) (z : ℝ × ℝ) (i : Fin 3) :
    2 * ⟪frameShift e (unitShift a z), triple a i⟫ = √(gramMinor (a 0) (triple a i)) *
      (z.1 * Real.cos (α i) + z.2 * Real.sin (α i)) := by
  have h1 := F.first i
  have h2 := F.second i
  rw [frameShift, unitShift, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linear_combination z.1 * h1 + z.2 * h2

/-- The inner product of two labels in the frame. -/
theorem inner_labels (F : TripleFrame a e α) (hA : a 0 ≠ 0) (i j : Fin 3) :
    ‖a 0‖ ^ 2 * ⟪triple a i, triple a j⟫ - ⟪a 0, triple a i⟫ * ⟪a 0, triple a j⟫ =
      √(gramMinor (a 0) (triple a i)) * √(gramMinor (a 0) (triple a j)) *
        Real.cos (α j - α i) := by
  have hL : ‖a 0‖ ≠ 0 := norm_ne_zero_iff.mpr hA
  have h1 := F.split (triple a i + triple a j)
  have h2 := F.split (triple a i)
  have h3 := F.split (triple a j)
  rw [norm_add_sq_real] at h1
  simp only [Fin.sum_univ_two, inner_add_right, real_inner_smul_left] at h1 h2 h3
  have h4 : ‖a 0‖ ^ 2 * ⟪triple a i, triple a j⟫ - ⟪a 0, triple a i⟫ * ⟪a 0, triple a j⟫ =
      (‖a 0‖ * ⟪e 0, triple a i⟫) * (‖a 0‖ * ⟪e 0, triple a j⟫) +
        (‖a 0‖ * ⟪e 1, triple a i⟫) * (‖a 0‖ * ⟪e 1, triple a j⟫) := by
    have h5 : ⟪triple a i, triple a j⟫ = (‖a 0‖)⁻¹ * ⟪a 0, triple a i⟫ *
        ((‖a 0‖)⁻¹ * ⟪a 0, triple a j⟫) + (⟪e 0, triple a i⟫ * ⟪e 0, triple a j⟫ +
          ⟪e 1, triple a i⟫ * ⟪e 1, triple a j⟫) := by linarith
    rw [h5]
    field_simp
    ring
  rw [h4, F.first, F.first, F.second, F.second, Real.cos_sub]
  ring

/-- A vector without transverse components is a multiple of the singleton. -/
private theorem eq_smul (F : TripleFrame a e α) (hA : a 0 ≠ 0) {v : Point}
    (h0 : ⟪e 0, v⟫ = 0) (h1 : ⟪e 1, v⟫ = 0) : ∃ t : ℝ, v = t • a 0 := by
  have hL : ‖a 0‖ ≠ 0 := norm_ne_zero_iff.mpr hA
  refine ⟨⟪a 0, v⟫ / ‖a 0‖ ^ 2, ?_⟩
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, F.split]
  rw [Fin.sum_univ_two, inner_sub_right, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, F.perp, F.perp, h0, h1, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- **No two walls are parallel.** -/
theorem sin_ne_zero (F : TripleFrame a e α) (hA : a 0 ≠ 0) (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin 3 => a j.succ)
    (hm : ∀ i, 0 < gramMinor (a 0) (triple a i)) {i j : Fin 3} (hij : i ≠ j) :
    Real.sin (α i - α j) ≠ 0 := by
  intro h
  have hs (l) := Real.sqrt_pos.mpr (hm l)
  set mi := √(gramMinor (a 0) (triple a i))
  set mj := √(gramMinor (a 0) (triple a j))
  set c := Real.cos (α i - α j)
  have hci : Real.cos (α i) = c * Real.cos (α j) := by
    have h1 : α i = α i - α j + α j := by ring
    conv_lhs => rw [h1, Real.cos_add, h]
    ring
  have hsi : Real.sin (α i) = c * Real.sin (α j) := by
    have h1 : α i = α i - α j + α j := by ring
    conv_lhs => rw [h1, Real.sin_add, h]
    ring
  have hL : ‖a 0‖ ≠ 0 := norm_ne_zero_iff.mpr hA
  have h0 : ⟪e 0, mj • triple a i - (c * mi) • triple a j⟫ = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hL
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination mj * F.first i - (c * mi) * F.first j + mj * mi * hci
  have h1 : ⟪e 1, mj • triple a i - (c * mi) • triple a j⟫ = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hL
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination mj * F.second i - (c * mi) * F.second j + mj * mi * hsi
  obtain ⟨t, ht⟩ := F.eq_smul hA h0 h1
  have h2 : a 0 = -∑ l, triple a l := by rw [sum_triple ha, neg_neg]
  have h3 : ∑ l : Fin 3, ((if l = i then mj else 0) - (if l = j then c * mi else 0) + t) •
      a l.succ = 0 := by
    simp only [add_smul, sub_smul, sum_add_distrib, sum_sub_distrib, ite_smul, zero_smul,
      sum_ite_eq', mem_univ, if_true, ← smul_sum]
    change mj • triple a i - (c * mi) • triple a j + t • ∑ l, triple a l = 0
    rw [ht, h2, smul_neg, neg_add_cancel]
  have h4 := Fintype.linearIndependent_iff.mp hb _ h3
  have hthird : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k, hki, hkj⟩ := hthird i j
  have h5 := h4 k
  have h6 := h4 i
  rw [if_neg hki, if_neg hkj] at h5
  rw [if_pos rfl, if_neg hij] at h6
  linarith [hs j]

/-- The frame after an exchange of the labels. -/
theorem relabel (F : TripleFrame a e α) (i : Fin 3) :
    TripleFrame (fun l => a (Equiv.swap 1 i.succ l)) e fun j => α (Equiv.swap 0 i j) := by
  have hzero : ∀ i : Fin 3, (Equiv.swap (1 : Fin 4) i.succ) 0 = 0 := by decide
  have hsucc : ∀ i j : Fin 3, (Equiv.swap (1 : Fin 4) i.succ) j.succ = (Equiv.swap 0 i j).succ := by
    decide
  have h0 := hzero i
  have h1 (j : Fin 3) : triple (fun l => a (Equiv.swap 1 i.succ l)) j =
      triple a (Equiv.swap 0 i j) := by
    change a _ = a _
    rw [hsucc]
  refine ⟨F.orthonormal, fun k => ?_, fun v => ?_, fun j => ?_, fun j => ?_⟩
  · rw [h0, F.perp]
  · rw [h0, F.split]
  · rw [h1]
    rw [h0, F.first]
  · rw [h1]
    rw [h0, F.second]

end TripleFrame

end HearingTetrahedra.LowContactFormula
