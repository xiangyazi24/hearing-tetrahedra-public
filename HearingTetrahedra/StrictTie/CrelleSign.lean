import HearingTetrahedra.ContactTypes.Certificates
import HearingTetrahedra.StrictTie.OutwardGram
import HearingTetrahedra.AreaNormals.CrelleRelation
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# The direct Crelle sign on two tied strict orders

Two equal-radius positive four-contact configurations that interchange the last two steps have
equal, strictly negative Crelle numerators. This is the full-radius tie sign.
-/

noncomputable section
namespace HearingTetrahedra.StrictTie.Outward

open TetraGram CumulativeOrders StrictTie Matrix WithLp ContactTypes AreaNormals.CrelleRelation
open scoped RealInnerProductSpace BigOperators InnerProductSpace

/-- Interchanging the last two steps of a positive equal-radius pair gives
the same Crelle numerator, and that numerator is strictly negative. -/
theorem swapped_numerator_eq_neg (X Z Y O U : Point) (r : ℝ)
    (hO : PositiveBall (![0, X, Z, Y] : Face → Point) O r)
    (hU : PositiveBall (![0, X, Z, Z - Y] : Face → Point) U r)
    (hind : LinearIndependent ℝ (![X, Z, Y] : Fin 3 → Point)) :
    numerator (![0, X, Z, Y] : Face → Point) =
        numerator (![0, X, Z, Z - Y] : Face → Point) ∧
      numerator (![0, X, Z, Y] : Face → Point) < 0 := by
  have hswap := swapped_dot_neg X Z Y O U r r hO hU hind
  obtain ⟨ho, wo, hwo, -, hmo⟩ := hO
  obtain ⟨hu, wu, hwu, -, hmu⟩ := hU
  let x : ℝ := ‖X‖ ^ 2
  let z : ℝ := ‖Z‖ ^ 2
  let y : ℝ := ‖Y‖ ^ 2
  let u : ℝ := ⟪X, Z⟫_ℝ
  let v : ℝ := ⟪X, Y⟫_ℝ
  let m : ℝ := ⟪Z, Y⟫_ℝ
  let N₀ : ℝ := numerator (![0, X, Z, Y] : Face → Point)
  let N₁ : ℝ := numerator (![0, X, Z, Z - Y] : Face → Point)
  have eO : wo 1 • X + wo 2 • Z + wo 3 • Y = O := by
    simpa [Fin.sum_univ_four] using hmo
  have eU : wu 1 • X + wu 2 • Z + wu 3 • (Z - Y) = U := by
    simpa [Fin.sum_univ_four] using hmu
  have ho0 : ‖O‖ = r := by simpa using ho 0
  have hu0 : ‖U‖ = r := by simpa using hu 0
  have contact {p o : Point} {radius : ℝ}
      (h0 : ‖o‖ = radius) (hp : ‖p - o‖ = radius) :
      2 * ⟪p, o⟫_ℝ = ‖p‖ ^ 2 := by
    have h := norm_sub_sq_real p o
    rw [h0, hp] at h
    linarith
  have hox := contact ho0 (show ‖X - O‖ = r from ho 1)
  have hoz := contact ho0 (show ‖Z - O‖ = r from ho 2)
  have hux := contact hu0 (show ‖X - U‖ = r from hu 1)
  have huz := contact hu0 (show ‖Z - U‖ = r from hu 2)
  let e : Fin 2 ↪ Fin 3 := ⟨![0, 1], by decide⟩
  have hXZ : LinearIndependent ℝ (![X, Z] : Fin 2 → Point) := by
    have h := hind.comp e e.injective
    have heq : (fun x : Fin 2 => (![X, Z, Y] : Fin 3 → Point)
        ((![0, 1] : Fin 2 → Fin 3) x)) = ![X, Z] := by
      funext i
      fin_cases i <;> rfl
    change LinearIndependent ℝ (fun x : Fin 2 => (![X, Z, Y] : Fin 3 → Point)
      ((![0, 1] : Fin 2 → Fin 3) x)) at h
    rw [heq] at h
    exact h
  have hx : 0 < x := by
    dsimp [x]
    exact sq_pos_of_pos (norm_pos_iff.mpr (by
      simpa using hXZ.ne_zero (0 : Fin 2)))
  have hz : 0 < z := by
    dsimp [z]
    exact sq_pos_of_pos (norm_pos_iff.mpr (by
      simpa using hXZ.ne_zero (1 : Fin 2)))
  let G : ℝ := x * z - u ^ 2
  have hG : 0 < G := by
    have h := (Matrix.posDef_gram_of_linearIndependent hXZ).det_pos
    simpa [G, x, z, u, Matrix.det_fin_two, Matrix.gram,
      real_inner_self_eq_norm_sq, real_inner_comm, pow_two] using h
  have hcx : 2 * (wo 1 * x + wo 2 * u + wo 3 * v) = x := by
    have h := hox
    rw [← eO] at h
    simpa only [x, u, v, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] using h
  have hcz : 2 * (wo 1 * u + wo 2 * z + wo 3 * m) = z := by
    have h := hoz
    rw [← eO] at h
    simpa only [z, u, m, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm Z X] using h
  have hcxU : 2 * (wu 1 * x + wu 2 * u + wu 3 * (u - v)) = x := by
    have h := hux
    rw [← eU] at h
    simpa only [x, u, v, inner_add_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq] using h
  have hczU : 2 * (wu 1 * u + wu 2 * z + wu 3 * (z - m)) = z := by
    have h := huz
    rw [← eU] at h
    simpa only [z, u, m, inner_add_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm Z X] using h
  let L : ℝ := z * (x - u) / (2 * G)
  let q : ℝ := (z * v - u * m) / G
  have hLeq : 2 * L * G = z * (x - u) := by
    dsimp [L]
    field_simp [hG.ne']
  have hLO : L = wo 1 + wo 3 * q := by
    dsimp [L, q]
    field_simp [hG.ne']
    linear_combination u * hcz - z * hcx
  have hLU : L = wu 1 - wu 3 * q := by
    dsimp [L, q]
    field_simp [hG.ne']
    linear_combination u * hczU - z * hcxU
  have hLcomb : (wu 3 + wo 3) * L = wu 3 * wo 1 + wo 3 * wu 1 := by
    linear_combination (wu 3) * hLO + (wo 3) * hLU
  have hLpos : 0 < L := by
    have hp : 0 < (wu 3 + wo 3) * L := by
      rw [hLcomb]
      exact add_pos (mul_pos (hwu 3) (hwo 1)) (mul_pos (hwo 3) (hwu 1))
    exact pos_of_mul_pos_right hp (add_pos (hwu 3) (hwo 3)).le
  have hzxu : 0 < z * (x - u) := by
    rw [← hLeq]
    exact mul_pos (mul_pos (by norm_num) hLpos) hG
  have hxu : 0 < x - u := pos_of_mul_pos_right hzxu hz.le
  have hmy : m - y < 0 := by
    rw [inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq] at hswap
    dsimp [m, y]
    linarith
  have hT : 0 < (u - x) * (m - y) := mul_pos_of_neg_of_neg (by linarith) hmy
  have hsum : N₀ + N₁ = -4 * ((u - x) * (m - y)) := by
    dsimp [N₀, N₁]
    simp [numerator, x, y, u, m, norm_sub_sq_real, inner_sub_right, real_inner_comm]
    ring
  let P : ℝ := ‖X‖ * ‖Z - X‖ * ‖Y - Z‖ * ‖Y‖
  let D : ℝ := minors x z y u v m
  have hZY : (Z - Y) - Z = -Y := by module
  have hZZY : Z - (Z - Y) = Y := by abel
  have hnum₀ : N₀ = ‖Z‖ ^ 2 * ‖X - Y‖ ^ 2 -
      ‖X‖ ^ 2 * ‖Y - Z‖ ^ 2 - ‖Y‖ ^ 2 * ‖Z - X‖ ^ 2 := by
    simp only [N₀, numerator, Matrix.cons_val, zero_sub, norm_neg, norm_sub_rev]
  have hnum₁ : N₁ = ‖Z‖ ^ 2 * ‖X - (Z - Y)‖ ^ 2 -
      ‖X‖ ^ 2 * ‖(Z - Y) - Z‖ ^ 2 - ‖Z - Y‖ ^ 2 * ‖Z - X‖ ^ 2 := by
    simp only [N₁, numerator, Matrix.cons_val, zero_sub, norm_neg, norm_sub_rev, hZY, hZZY]
  have hC₀raw := four_contact X Z Y O (wo 1) (wo 2) (wo 3) r
    eO.symm ho0 (show ‖X - O‖ = r from ho 1) (show ‖Z - O‖ = r from ho 2)
    (show ‖Y - O‖ = r from ho 3)
  have hC₁raw := four_contact X Z (Z - Y) U (wu 1) (wu 2) (wu 3) r
    eU.symm hu0 (show ‖X - U‖ = r from hu 1) (show ‖Z - U‖ = r from hu 2)
    (show ‖(Z - Y) - U‖ = r from hu 3)
  have hprod : ‖X‖ * ‖Z - X‖ * ‖(Z - Y) - Z‖ * ‖Z - Y‖ = P := by
    simp only [hZY, norm_neg, norm_sub_rev Z Y, P]
    ring
  have hminor : minors (‖X‖ ^ 2) (‖Z‖ ^ 2) (‖Z - Y‖ ^ 2)
      ⟪X, Z⟫_ℝ ⟪X, Z - Y⟫_ℝ ⟪Z, Z - Y⟫_ℝ = D := by
    simp [D, x, y, z, u, v, m, minors, norm_sub_sq_real, inner_sub_right]
    ring
  rw [hprod, hminor] at hC₁raw
  have hC₀ : CrelleEquation P D r N₀ := by
    rw [hnum₀]
    simpa only [P, D, x, y, z, u, v, m] using hC₀raw
  have hC₁ : CrelleEquation P D r N₁ := by
    rw [hnum₁]
    exact hC₁raw
  unfold CrelleEquation at hC₀ hC₁
  have hsq : N₀ ^ 2 = N₁ ^ 2 := by nlinarith only [hC₀, hC₁]
  have hsumneg : N₀ + N₁ < 0 := by
    rw [hsum]
    exact mul_neg_of_neg_of_pos (by norm_num) hT
  have hfactor : (N₀ + N₁) * (N₀ - N₁) = 0 := by linear_combination hsq
  have heq : N₀ = N₁ := by
    have hd := (mul_eq_zero.mp hfactor).resolve_left hsumneg.ne
    exact sub_eq_zero.mp hd
  refine ⟨heq, ?_⟩
  have hval : N₀ = -2 * ((u - x) * (m - y)) := by
    linear_combination (1 / 2) * hsum + (1 / 2) * heq
  change N₀ < 0
  rw [hval]
  exact mul_neg_of_neg_of_pos (by norm_num) hT

end HearingTetrahedra.StrictTie.Outward
