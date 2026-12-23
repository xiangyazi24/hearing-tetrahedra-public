import HearingTetrahedra.BridgeGerm.BlockExpansion
import HearingTetrahedra.BridgeGerm.LatticeShift

/-!
# Lattice sums on dyadic ranges

Gaussian tails in the index of a dyadic range are smaller than every power of the mesh.  Hence finite
lattice sums over boxes that grow with the index have expansions in the mesh with constant bounds, whatever
the shifts along full lines.
-/

noncomputable section

open Filter MeasureTheory MvPolynomial Finset
open scoped RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

/-- Gaussian tails are smaller than powers of the mesh. -/
theorem exists_tail_le (J k : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m N : ℕ,
    InBlock J m N → Real.exp (-(c * (m : ℝ) ^ 2)) * (N : ℝ) ^ k ≤ C * mesh N ^ (J + 1) := by
  let a : ℕ := k + (J + 1)
  refine ⟨((J : ℝ) + 4) ^ a * Real.exp ((a : ℝ) ^ 2 / (4 * c)), by positivity, fun m N hN => ?_⟩
  have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have h1 : 1 ≤ mesh N * N := by
    have h2 : mesh N * N = √(N : ℝ) := by
      have h3 : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      rw [mesh, inv_mul_eq_div, div_eq_iff h3, Real.mul_self_sqrt (by linarith)]
    rw [h2]
    exact Real.one_le_sqrt.mpr hN1
  have h2 : (N : ℝ) ^ a ≤ ((J : ℝ) + 4) ^ a * Real.exp (m * a) := by
    have h3 : (N : ℝ) ≤ (J + 4) * 2 ^ m := by exact_mod_cast hN.2
    have h4 : (2 : ℝ) ^ m ≤ Real.exp m := by
      rw [← Real.exp_one_pow m]
      exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) m
    calc (N : ℝ) ^ a ≤ ((J + 4) * Real.exp m) ^ a := pow_le_pow_left₀ (by linarith)
          (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) a
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul, mul_comm (a : ℝ)]
  have h5 : Real.exp (-(c * (m : ℝ) ^ 2)) * Real.exp (m * a) ≤ Real.exp ((a : ℝ) ^ 2 / (4 * c)) := by
    rw [← Real.exp_add, Real.exp_le_exp, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * c * m - a)]
  calc Real.exp (-(c * (m : ℝ) ^ 2)) * (N : ℝ) ^ k ≤
        Real.exp (-(c * (m : ℝ) ^ 2)) * (N : ℝ) ^ k * (mesh N * N) ^ (J + 1) :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
    _ = Real.exp (-(c * (m : ℝ) ^ 2)) * (N : ℝ) ^ a * mesh N ^ (J + 1) := by
        rw [mul_pow, pow_add]
        ring
    _ ≤ Real.exp (-(c * (m : ℝ) ^ 2)) * (((J : ℝ) + 4) ^ a * Real.exp (m * a)) *
          mesh N ^ (J + 1) := by
        have := pow_nonneg (mesh_nonneg N) (J + 1)
        gcongr
    _ = ((J : ℝ) + 4) ^ a * (Real.exp (-(c * (m : ℝ) ^ 2)) * Real.exp (m * a)) *
          mesh N ^ (J + 1) := by ring
    _ ≤ _ := by
        have := pow_nonneg (mesh_nonneg N) (J + 1)
        gcongr

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Shifts and index sets of the box of size `m`: the shifts vanish along half-lines, and the sets contain
all lattice points of the box. -/
structure BoxData (H : Finset (Fin d)) (J m : ℕ) where
  /-- The shift of the lattice. -/
  shift : ℕ → Fin d → ℝ
  /-- The lattice points. -/
  points : ℕ → Finset (Fin d → ℤ)
  /-- Shifts lie in the cube. -/
  shift_mem : ∀ N, InBlock J m N → shift N ∈ Set.Icc (0 : Fin d → ℝ) 1
  /-- Shifts vanish along half-lines. -/
  shift_zero : ∀ N, InBlock J m N → ∀ i ∈ H, shift N i = 0
  /-- The points lie in the region. -/
  inOrthant : ∀ N, InBlock J m N → ∀ g ∈ points N, InOrthant H g
  /-- The points lie in the box. -/
  le_box : ∀ N, InBlock J m N → ∀ g ∈ points N, ∀ i, |mesh N * (g i + shift N i)| ≤ m
  /-- All points of the box are included. -/
  mem_points : ∀ N, InBlock J m N → ∀ g, InOrthant H g →
    (∀ i, |mesh N * (g i + shift N i)| ≤ m) → g ∈ points N

/-- The scaled lattice points. -/
def BoxData.point {H : Finset (Fin d)} {J m : ℕ} (B : BoxData H J m) (N : ℕ) (g : Fin d → ℤ)
    (i : Fin d) : ℝ := mesh N * (g i + B.shift N i)

/-- **Expansion of lattice sums over boxes.** -/
theorem exists_blockApprox_lattice {b : Fin d → V} (hb : LinearIndependent ℝ b)
    (H : Finset (Fin d)) (J : ℕ) (p : MvPolynomial (Fin d) ℝ) : ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (m : ℕ) (B : BoxData H J m), BlockApprox J m Λ fun N =>
        mesh N ^ d * ∑ g ∈ B.points N, polyGauss b p (B.point N g) := by
  obtain ⟨c, hc, htail⟩ := exists_finite_sum_error hb H
  obtain ⟨C₁, hC₁, h1⟩ := htail p
  obtain ⟨C₂, hC₂, h2⟩ := exists_latticeSum_expansion hb H (J + 1) p
  obtain ⟨C₃, hC₃, h3⟩ := exists_tail_le J 0 hc
  let q : ℕ → ℝ := fun j => latticeCoeff b H j p 0
  refine ⟨∑ j ∈ range (J + 1), |q j| + (C₁ * C₃ + C₂), by positivity, fun m B =>
    ⟨q, fun j hj => ?_, fun N hN => ?_⟩⟩
  · have := Finset.single_le_sum (f := fun j => |q j|) (fun j _ => abs_nonneg _) hj
    have h4 : 0 ≤ C₁ * C₃ + C₂ := by positivity
    exact this.trans (by linarith)
  · have hN0 : 0 < N := (pow_pos two_pos m).trans_le hN.1
    have hx : mesh N ∈ Set.Ioc (0 : ℝ) 1 := ⟨mesh_pos hN0, mesh_le_one N⟩
    have k1 := h1 _ hx _ (B.shift_mem N hN) m (B.points N) m.cast_nonneg (B.inOrthant N hN)
      (B.mem_points N hN)
    have k2 := h2 _ hx _ (B.shift_mem N hN)
    have k3 := h3 m N hN
    rw [pow_zero, mul_one] at k3
    have k4 (j : ℕ) : latticeCoeff b H j p (B.shift N) = q j :=
      latticeCoeff_congr hb j p fun i hi => B.shift_zero N hN i hi
    simp only [k4] at k2
    have hx' := pow_nonneg hx.1.le (J + 1)
    calc _ ≤ C₁ * Real.exp (-(c * (m : ℝ) ^ 2)) + C₂ * mesh N ^ (J + 1) := by
          refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add k1 k2))
          congr 1
          exact (sub_add_sub_cancel _ _ _).symm
      _ ≤ C₁ * (C₃ * mesh N ^ (J + 1)) + C₂ * mesh N ^ (J + 1) := by gcongr
      _ = (C₁ * C₃ + C₂) * mesh N ^ (J + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => abs_nonneg _)) hx'

end HearingTetrahedra.BridgeGerm
