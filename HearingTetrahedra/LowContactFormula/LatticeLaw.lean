import HearingTetrahedra.LowContactFormula.LineSum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Gaussian sums over lines and planes of a lattice

The sum of a displaced Gaussian over a line or a plane of a lattice is the
Gaussian of the transverse component of the displacement, up to a relative error
which is exponentially small in the inverse of the exponent.
-/

noncomputable section

open Real
open scoped RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {r : ℕ}

/-- The transverse coordinates of a vector. -/
def transverse (e : Fin r → V) (v : V) : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun c => ⟪e c, v⟫

theorem norm_sq_transverse (e : Fin r → V) (v : V) : ‖transverse e v‖ ^ 2 = ∑ c, ⟪e c, v⟫ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [transverse]

theorem transverse_add (e : Fin r → V) (v w : V) :
    transverse e (v + w) = transverse e v + transverse e w := by
  ext c
  simp [transverse, inner_add_right]

theorem transverse_sub (e : Fin r → V) (v w : V) :
    transverse e (v - w) = transverse e v - transverse e w := by
  ext c
  simp [transverse, inner_sub_right]

theorem transverse_smul (e : Fin r → V) (x : ℝ) (v : V) :
    transverse e (x • v) = x • transverse e v := by
  ext c
  simp [transverse, real_inner_smul_right]

/-- The points `p` are summed like a full lattice of dimension `d` with the transverse
directions `e`. -/
structure LatticeLaw {J : Type*} (p : J → V) (e : Fin r → V) (d : ℕ) (κ C c b₀ : ℝ) : Prop where
  /-- The density is positive. -/
  density_pos : 0 < κ
  /-- The constant of the error is nonnegative. -/
  const_nonneg : 0 ≤ C
  /-- The rate of the error is positive. -/
  rate_pos : 0 < c
  /-- The range of exponents is nonempty. -/
  range_pos : 0 < b₀
  /-- The Gaussians are summable. -/
  summable : ∀ b, 0 < b → ∀ v, Summable fun j => exp (-(b * ‖p j + v‖ ^ 2))
  /-- The sum with its relative error. -/
  law : ∀ b, 0 < b → b ≤ b₀ → ∀ v,
    |∑' j, exp (-(b * ‖p j + v‖ ^ 2)) - κ * (√b)⁻¹ ^ d * exp (-(b * ‖transverse e v‖ ^ 2))| ≤
      κ * (√b)⁻¹ ^ d * exp (-(b * ‖transverse e v‖ ^ 2)) * (C * exp (-(c / b)))

/-- Sums along one line with the direction in coordinates. -/
theorem abs_line_sub_le {α : ℝ} (hα : α ≠ 0) {b : ℝ} (hb : 0 < b) (hb0 : b ≤ π ^ 2 / α ^ 2) (y : ℝ)
    :
    Summable (fun j : ℤ => exp (-(b * (α * j + y) ^ 2))) ∧
      |∑' j : ℤ, exp (-(b * (α * j + y) ^ 2)) - √π / |α| * (√b)⁻¹| ≤
        √π / |α| * (√b)⁻¹ * (4 * exp (-(π ^ 2 / α ^ 2 / b))) := by
  have hα2 : 0 < α ^ 2 := by positivity
  have hA : 0 < b * α ^ 2 := by positivity
  have h1 (j : ℤ) : exp (-(b * (α * j + y) ^ 2)) = exp (-(b * α ^ 2 * (j + y / α) ^ 2)) := by
    congr 2
    field_simp
  have h2 : √(π / (b * α ^ 2)) = √π / |α| * (√b)⁻¹ := by
    rw [sqrt_div pi_pos.le, sqrt_mul hb.le, sqrt_sq_eq_abs]
    have := (sqrt_pos.mpr hb).ne'
    field_simp
  have h3 := abs_tsum_gaussian_sub_le hA ((le_div_iff₀ hα2).mp hb0) (y / α)
  rw [h2, show π ^ 2 / (b * α ^ 2) = π ^ 2 / α ^ 2 / b by field_simp] at h3
  simp only [h1]
  exact ⟨summable_gaussian hA _, h3⟩

/-- A displaced Gaussian along a line is summable. -/
theorem summable_line {α : ℝ} (hα : α ≠ 0) {b : ℝ} (hb : 0 < b) (y : ℝ) :
    Summable fun j : ℤ => exp (-(b * (α * j + y) ^ 2)) := by
  have hα2 : 0 < α ^ 2 := by positivity
  refine (summable_gaussian (mul_pos hb hα2) (y / α)).congr fun j => ?_
  congr 2
  field_simp

/-- Sums along a line are bounded uniformly in the displacement. -/
theorem exists_line_le {α : ℝ} (hα : α ≠ 0) {b : ℝ} (hb : 0 < b) :
    ∃ M, ∀ y : ℝ, ∑' j : ℤ, exp (-(b * (α * j + y) ^ 2)) ≤ M := by
  -- the sum is periodic, so it suffices to bound it on one period
  refine ⟨∑' j : ℤ, exp (α ^ 2 * b) * exp (-(b / 2 * (α * j + 0) ^ 2)), fun y => ?_⟩
  let k : ℤ := ⌊y / α⌋
  have hk : |y - α * k| ≤ |α| := by
    have h5 : y - α * k = α * Int.fract (y / α) := by
      rw [← Int.self_sub_floor, mul_sub, mul_div_cancel₀ _ hα]
    rw [h5, abs_mul, abs_of_nonneg (a := Int.fract (y / α)) (Int.fract_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le
  have h1 : Summable fun j : ℤ => exp (α ^ 2 * b) * exp (-(b / 2 * (α * j + 0) ^ 2)) :=
    (summable_line hα (half_pos hb) 0).mul_left _
  have h2 : Summable fun j : ℤ => exp (-(b * (α * ((j - k : ℤ) : ℝ) + y) ^ 2)) :=
    (Equiv.subRight k).summable_iff.mpr (summable_line hα hb y)
  have h3 : ∑' j : ℤ, exp (-(b * (α * ((j - k : ℤ) : ℝ) + y) ^ 2)) =
      ∑' j : ℤ, exp (-(b * (α * j + y) ^ 2)) :=
    (Equiv.subRight k).tsum_eq fun j : ℤ => exp (-(b * (α * j + y) ^ 2))
  rw [← h3]
  refine h2.tsum_le_tsum (fun j => ?_) h1
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  push_cast
  have h6 : α * (j - k) + y = α * j + (y - α * k) := by ring
  have h7 : (y - α * k) ^ 2 ≤ α ^ 2 := sq_le_sq.mpr hk
  rw [h6]
  nlinarith [mul_nonneg hb.le (sq_nonneg (α * j + 2 * (y - α * k))),
    mul_le_mul_of_nonneg_left h7 hb.le]

/-- A displaced Gaussian along a plane is summable. -/
theorem summable_plane {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) {b : ℝ} (hb : 0 < b) (γ y y' : ℝ) :
    Summable fun j : ℤ × ℤ =>
      exp (-(b * (α * j.2 + (γ * j.1 + y)) ^ 2)) * exp (-(b * (β * j.1 + y') ^ 2)) := by
  obtain ⟨M, hM⟩ := exists_line_le hα hb
  let F : ℤ → ℤ → ℝ := fun j i => exp (-(b * (α * i + (γ * j + y)) ^ 2))
  let G : ℤ → ℝ := fun j => exp (-(b * (β * j + y') ^ 2))
  have hF (j i : ℤ) : 0 ≤ F j i := (exp_pos _).le
  have hG (j : ℤ) : 0 ≤ G j := (exp_pos _).le
  let f : ℤ × ℤ → ℝ := fun j => F j.1 j.2 * G j.1
  have hf : 0 ≤ f := fun j => mul_nonneg (hF _ _) (hG _)
  change Summable f
  refine (summable_prod_of_nonneg hf).mpr ⟨fun j => (summable_line hα hb (γ * j + y)).mul_right (G
      j), ?_⟩
  have h1 : (fun j => ∑' i, f (j, i)) = fun j => (∑' i, F j i) * G j :=
    funext fun j => tsum_mul_right (f := F j) (a := G j)
  rw [h1]
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (tsum_nonneg (hF j)) (hG j)) (fun j => ?_)
    ((summable_line hβ hb y').mul_left M)
  exact mul_le_mul_of_nonneg_right (hM (γ * j + y)) (hG j)

/-- **Sums along a line.** -/
theorem latticeLaw_line {u : V} {e : Fin r → V}
    (hV : ∀ v : V, ‖v‖ ^ 2 = ⟪u, v⟫ ^ 2 + ∑ c, ⟪e c, v⟫ ^ 2) {α : ℝ} (hα : α ≠ 0) {D : V}
    (hu : ⟪u, D⟫ = α) (he : ∀ c, ⟪e c, D⟫ = 0) :
    LatticeLaw (fun j : ℤ => (j : ℝ) • D) e 1 (√π / |α|) 4 (π ^ 2 / α ^ 2) (π ^ 2 / α ^ 2) := by
  have hπ := pi_pos
  have hsplit (b : ℝ) (v : V) (j : ℤ) : exp (-(b * ‖(j : ℝ) • D + v‖ ^ 2)) =
      exp (-(b * (α * j + ⟪u, v⟫) ^ 2)) * exp (-(b * ‖transverse e v‖ ^ 2)) := by
    rw [← exp_add, hV, norm_sq_transverse]
    congr 1
    simp only [inner_add_right, real_inner_smul_right, he, hu, mul_zero, zero_add]
    ring
  refine ⟨by positivity, by norm_num, by positivity, by positivity, fun b hb v => ?_,
    fun b hb hb0 v => ?_⟩
  · simp only [hsplit]
    exact (summable_line hα hb _).mul_right _
  · simp only [hsplit, tsum_mul_right, pow_one]
    have h := (abs_line_sub_le hα hb hb0 ⟪u, v⟫).2
    rw [← sub_mul, abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans (le_of_eq ?_)
    ring

/-- **Sums along a plane.** -/
theorem latticeLaw_plane {u u' : V} {e : Fin r → V}
    (hV : ∀ v : V, ‖v‖ ^ 2 = ⟪u, v⟫ ^ 2 + (⟪u', v⟫ ^ 2 + ∑ c, ⟪e c, v⟫ ^ 2)) {α β γ : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {D D' : V} (h1 : ⟪u, D⟫ = α) (h2 : ⟪u', D⟫ = 0)
    (he : ∀ c, ⟪e c, D⟫ = 0) (h3 : ⟪u, D'⟫ = γ) (h4 : ⟪u', D'⟫ = β) (he' : ∀ c, ⟪e c, D'⟫ = 0) :
    ∃ C c b₀, LatticeLaw (fun j : ℤ × ℤ => (j.1 : ℝ) • D' + (j.2 : ℝ) • D) e 2 (π / (|α| * |β|))
      C c b₀ := by
  have hπ := pi_pos
  let c := min (π ^ 2 / α ^ 2) (π ^ 2 / β ^ 2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hsplit (b : ℝ) (v : V) (j : ℤ × ℤ) :
      exp (-(b * ‖(j.1 : ℝ) • D' + (j.2 : ℝ) • D + v‖ ^ 2)) =
        exp (-(b * (α * j.2 + (γ * j.1 + ⟪u, v⟫)) ^ 2)) *
          (exp (-(b * (β * j.1 + ⟪u', v⟫) ^ 2)) * exp (-(b * ‖transverse e v‖ ^ 2))) := by
    rw [← exp_add, ← exp_add, hV, norm_sq_transverse]
    congr 1
    simp only [inner_add_right, real_inner_smul_right, he, he', h1, h2, h3, h4, mul_zero, zero_add]
    ring
  have hsum (b : ℝ) (hb : 0 < b) (v : V) := summable_plane hα hβ hb γ ⟪u, v⟫ ⟪u', v⟫
  refine ⟨24, c, c, by positivity, by norm_num, hc, hc, fun b hb v => ?_, fun b hb hb0 v => ?_⟩
  · simp only [hsplit, ← mul_assoc]
    exact (hsum b hb v).mul_right _
  · simp only [hsplit, ← mul_assoc, tsum_mul_right]
    rw [(hsum b hb v).tsum_prod]
    simp only [tsum_mul_right]
    set A := √π / |α| * (√b)⁻¹
    set B := √π / |β| * (√b)⁻¹
    set ε := exp (-(c / b))
    have hA : 0 ≤ A := by positivity
    have hB : 0 ≤ B := by positivity
    have hε0 : 0 ≤ ε := (exp_pos _).le
    have hε1 : ε ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hAB : π / (|α| * |β|) * (√b)⁻¹ ^ 2 = A * B := by
      simp only [A, B]
      have := mul_self_sqrt hπ.le
      field_simp
      rw [sq, this]
    have hF (j : ℤ) := (abs_line_sub_le hα hb (hb0.trans (min_le_left _ _)) (γ * j + ⟪u, v⟫)).2
    obtain ⟨hs, hG⟩ := abs_line_sub_le hβ hb (hb0.trans (min_le_right _ _)) ⟪u', v⟫
    have e1 : exp (-(π ^ 2 / α ^ 2 / b)) ≤ ε :=
      exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (min_le_left _ _) hb.le))
    have e2 : exp (-(π ^ 2 / β ^ 2 / b)) ≤ ε :=
      exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (min_le_right _ _) hb.le))
    set F : ℤ → ℝ := fun j => ∑' i : ℤ, exp (-(b * (α * i + (γ * j + ⟪u, v⟫)) ^ 2))
    set G : ℤ → ℝ := fun j => exp (-(b * (β * j + ⟪u', v⟫) ^ 2))
    have hF' (j : ℤ) : |F j - A| ≤ A * (4 * ε) := (hF j).trans (by gcongr)
    have hG' : |∑' j, G j - B| ≤ B * (4 * ε) := hG.trans (by gcongr)
    have hFG : Summable fun j => (F j - A) * G j := by
      refine Summable.of_norm_bounded (hs.mul_left (A * (4 * ε))) fun j => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hF' j) (exp_pos _).le
    have h5 : ∑' j, F j * G j = ∑' j, (F j - A) * G j + A * ∑' j, G j := by
      rw [← tsum_mul_left, ← hFG.tsum_add (hs.mul_left A)]
      exact tsum_congr fun j => by ring
    have h6 : |∑' j, (F j - A) * G j| ≤ A * (4 * ε) * ∑' j, G j := by
      rw [← tsum_mul_left]
      refine tsum_of_norm_bounded (f := fun j => (F j - A) * G j)
        (hs.mul_left (A * (4 * ε))).hasSum fun j => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hF' j) (exp_pos _).le
    have h7 : ∑' j, G j ≤ 5 * B := by
      have := (abs_le.mp hG').2
      nlinarith
    have h8 : |∑' j, F j * G j - A * B| ≤ A * B * (24 * ε) := by
      rw [h5, show ∑' j, (F j - A) * G j + A * ∑' j, G j - A * B =
        ∑' j, (F j - A) * G j + A * (∑' j, G j - B) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul A, abs_of_nonneg hA]
      have h9 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ A * (4 * ε))
      have h10 := mul_le_mul_of_nonneg_left hG' hA
      linarith
    rw [hAB, ← sub_mul, abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_right h8 (exp_pos _).le).trans (le_of_eq ?_)
    ring

end HearingTetrahedra.LowContactFormula
