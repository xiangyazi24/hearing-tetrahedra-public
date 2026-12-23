import HearingTetrahedra.FirstActive.Altitude
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The dual frame at an altitude foot

Three normal vectors `B` and dual vertices `P` in a three-dimensional inner-product space. This
module develops the displacement and inner-product formulas for the variation of an altitude.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open scoped RealInnerProductSpace
open Module

/-- Three dual families make the normals linearly independent by pairing
any vanishing linear combination with each dual vertex. -/
theorem linearIndependent_of_dual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B P : Fin 3 → E}
    (hdual : ∀ l m, ⟪B l, P m⟫ = if l = m then (1 : ℝ) else 0) :
    LinearIndependent ℝ B := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have hp : ⟪∑ m, c m • B m, P l⟫ = 0 := by rw [hc, inner_zero_left]
  rw [sum_inner] at hp
  rw [Finset.sum_eq_single l] at hp
  · simpa only [real_inner_smul_left, hdual, if_pos rfl, ite_true, mul_one] using hp
  · intro m _ hml
    rw [real_inner_smul_left, hdual m l, if_neg hml, mul_zero]
  · exact fun hl => (hl (Finset.mem_univ l)).elim

/-- The largest signed normal at index `i` decomposes into the point on the
opposite edge `p` and a complementary face point `q`; their difference is `z`.
The summed normal pairing is the required directional displacement. -/
theorem dual_displacement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B P : Fin 3 → E} (bP : Basis (Fin 3) ℝ E) {n z : E} {i : Fin 3}
    (hn : n = ∑ m, B m)
    (hdual : ∀ l m, ⟪B l, P m⟫ = if l = m then (1 : ℝ) else 0) :
    let p := ⟪B i, z⟫ • P i
    let q := -∑ m ∈ Finset.univ.erase i, ⟪B m, z⟫ • P m
    p - q = z ∧ ⟪n, p + q⟫ = ⟪2 • B i - n, z⟫ := by
  let p := ⟪B i, z⟫ • P i
  let q := -∑ m ∈ Finset.univ.erase i, ⟪B m, z⟫ • P m
  change p - q = z ∧ ⟪n, p + q⟫ = ⟪2 • B i - n, z⟫
  have hLI := linearIndependent_of_dual (P := P) hdual
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E := by
    simpa only [Fintype.card_fin] using (finrank_eq_card_basis bP).symm
  let bB := basisOfLinearIndependentOfCardEqFinrank hLI hcard
  have hp (l : Fin 3) : ⟪B l, p⟫ = if l = i then ⟪B i, z⟫ else 0 := by
    dsimp only [p]
    rw [real_inner_smul_right, hdual]
    split_ifs <;> simp
  have hq (l : Fin 3) : ⟪B l, q⟫ =
      if l = i then 0 else -⟪B l, z⟫ := by
    dsimp only [q]
    by_cases hl : l = i
    · subst l
      rw [inner_neg_right, inner_sum]
      simp only [real_inner_smul_right, hdual]
      simp only [ite_true, neg_eq_zero]
      have hzero : (∑ m ∈ Finset.univ.erase i, ⟪B m, z⟫ * (if i = m then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        simp only [Finset.mem_erase] at hm
        rw [if_neg (Ne.symm hm.1), mul_zero]
      simp only [hzero]
    · have hmi : l ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩
      simp only [if_neg hl, inner_neg_right, inner_sum, real_inner_smul_right, hdual]
      rw [Finset.sum_eq_single l]
      · simp only [ite_true, mul_one]
      · intro m _ hml
        rw [if_neg (Ne.symm hml), mul_zero]
      · exact fun h => (h hmi).elim
  have hpq (l : Fin 3) : ⟪B l, p + q⟫ =
      if l = i then ⟪B i, z⟫ else -⟪B l, z⟫ := by
    rw [inner_add_right, hp, hq]
    split_ifs <;> simp
  refine ⟨InnerProductSpace.ext_inner_left_basis bB (fun l => ?_), ?_⟩
  · change ⟪bB l, p - q⟫ = ⟪bB l, z⟫
    rw [show bB l = B l from congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hLI hcard) l,
      inner_sub_right, hp, hq]
    by_cases hl : l = i <;> subst_vars <;> simp_all
  · have hnp : ⟪n, p + q⟫ =
        (∑ m ∈ Finset.univ.erase i, -⟪B m, z⟫) + ⟪B i, z⟫ := by
      rw [hn, sum_inner]
      simp only [hpq]
      calc
        (∑ m, if m = i then ⟪B i, z⟫ else -⟪B m, z⟫) =
            (∑ m ∈ Finset.univ.erase i,
              if m = i then ⟪B i, z⟫ else -⟪B m, z⟫) +
              (if i = i then ⟪B i, z⟫ else -⟪B i, z⟫) :=
          (Finset.sum_erase_add (s := Finset.univ)
            (f := fun m : Fin 3 => if m = i then ⟪B i, z⟫ else -⟪B m, z⟫)
            (a := i) (Finset.mem_univ i)).symm
        _ = (∑ m ∈ Finset.univ.erase i, -⟪B m, z⟫) + ⟪B i, z⟫ := by
          simp only [ite_true]
          congr 1
          apply Finset.sum_congr rfl
          intro m hm
          simp only [Finset.mem_erase] at hm
          simp only [if_neg hm.1]
    calc
      _ = (∑ m ∈ Finset.univ.erase i, -⟪B m, z⟫) + ⟪B i, z⟫ := hnp
      _ = 2 * ⟪B i, z⟫ -
          ((∑ m ∈ Finset.univ.erase i, ⟪B m, z⟫) + ⟪B i, z⟫) := by
        simp only [Finset.sum_neg_distrib]
        ring
      _ = _ := by
        rw [hn, inner_sub_left,
          show (∑ m, B m) = (∑ m ∈ Finset.univ.erase i, B m) + B i from
            (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm,
          inner_add_left, sum_inner]
        simp only [two_smul, inner_add_left]
        ring

end HearingTetrahedra.FirstActive
