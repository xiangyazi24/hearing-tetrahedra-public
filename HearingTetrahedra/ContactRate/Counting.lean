import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Counting bounds for the maximum of a finite Gaussian family

Square roots of the individual weights give the Gaussian half-tilt moments. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace HearingTetrahedra.ContactRate

/-- A finite maximum dominates a scaled quadratic expression, also on an empty table. -/
theorem max_minorant {ι : Type*} (s : Finset ι) (f : ι → ℝ) (m t : ℝ)
    (ht : 0 ≤ t) (hf : ∀ i ∈ s, 0 ≤ f i) (hm : ∀ i ∈ s, f i ≤ m) :
    (2*t)*(∑ i ∈ s, f i * f i) - t^2*(∑ i ∈ s, ∑ j ∈ s, f i * f j) ≤ m^2 := by
  classical
  have h : (∑ i ∈ s, f i * f i) ≤ m * ∑ i ∈ s, f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hm i hi) (hf i hi)
  have fac : (∑ i ∈ s, ∑ j ∈ s, f i * f j) = (∑ i ∈ s, f i)^2 := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  rw [fac]
  have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht)
  nlinarith only [h',sq_nonneg (m - t*(∑ i ∈ s, f i))]

/-- The integrated minorant involves only individual moments and pairwise overlaps. -/
theorem integral_max_minorant {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (m : Ω → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hf : ∀ x i, i ∈ s → 0 ≤ f i x) (hm : ∀ x i, i ∈ s → f i x ≤ m x)
    (hM : Integrable (fun x => m x ^ 2) μ)
    (hK : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x => f i x * f j x) μ) :
    (2*t)*(∑ i ∈ s, ∫ x, f i x * f i x ∂μ) -
      t^2*(∑ i ∈ s, ∑ j ∈ s, ∫ x, f i x * f j x ∂μ) ≤ ∫ x, m x ^ 2 ∂μ := by
  classical
  let a : Ω → ℝ := fun x => ∑ i ∈ s, f i x * f i x
  let b : Ω → ℝ := fun x => ∑ i ∈ s, ∑ j ∈ s, f i x * f j x
  have ha : Integrable a μ := integrable_finsetSum s fun i hi => hK i hi i hi
  have hb : Integrable b μ := integrable_finsetSum s fun i hi =>
    integrable_finsetSum s fun j hj => hK i hi j hj
  have h := integral_mono ((ha.const_mul (2*t)).sub (hb.const_mul (t^2))) hM
    (show (fun x => (2*t)*a x - t^2*b x) ≤ (fun x => m x ^ 2) from
      fun x => max_minorant s (fun i => f i x) (m x) t ht (hf x) (hm x))
  change (∫ x, (2*t)*a x - t^2*b x ∂μ) ≤ (∫ x, m x ^ 2 ∂μ) at h
  rw [integral_sub (ha.const_mul (2*t)) (hb.const_mul (t^2)),
    integral_const_mul, integral_const_mul] at h
  have ea : (∫ x, a x ∂μ) = ∑ i ∈ s, ∫ x, f i x * f i x ∂μ :=
    integral_finsetSum s fun i hi => hK i hi i hi
  have eb : (∫ x, b x ∂μ) = ∑ i ∈ s, ∑ j ∈ s, ∫ x, f i x * f j x ∂μ := by
    change (∫ x, ∑ i ∈ s, ∑ j ∈ s, f i x * f j x ∂μ) = _
    rw [integral_finsetSum s (fun i hi => integrable_finsetSum s (fun j hj => hK i hi j hj))]
    exact Finset.sum_congr rfl fun i hi => integral_finsetSum s fun j hj => hK i hi j hj
  rwa [ea,eb] at h

/-- Row and diagonal estimates give an explicit cardinality gain in the maximum. -/
theorem cardinal_gain {ι : Type*} (s : Finset ι) (a : ι → ℝ) (k : ι → ι → ℝ)
    (L D V : ℝ) (hL : 0 ≤ L) (hD : 0 < D)
    (diag : ∀ i ∈ s, L ≤ a i) (row : ∀ i ∈ s, ∑ j ∈ s, k i j ≤ D)
    (minor : ∀ t : ℝ, 0 ≤ t → (2*t)*(∑ i ∈ s, a i) -
      t^2*(∑ i ∈ s, ∑ j ∈ s, k i j) ≤ V) :
    (s.card : ℝ)*L^2/D ≤ V := by
  have A : (s.card : ℝ)*L ≤ ∑ i ∈ s, a i := by simpa using (Finset.sum_le_sum diag)
  have B : (∑ i ∈ s, ∑ j ∈ s, k i j) ≤ (s.card : ℝ)*D := by simpa using (Finset.sum_le_sum row)
  have t : 0 ≤ L/D := div_nonneg hL hD.le
  calc
    (s.card : ℝ)*L^2/D = (2*(L/D))*((s.card:ℝ)*L) - (L/D)^2*((s.card:ℝ)*D) := by
      field_simp [ne_of_gt hD]
      ring
    _ ≤ (2*(L/D))*(∑ i ∈ s, a i) - (L/D)^2*(∑ i ∈ s, ∑ j ∈ s, k i j) := by
      exact sub_le_sub (mul_le_mul_of_nonneg_left A (mul_nonneg (by norm_num) t))
        (mul_le_mul_of_nonneg_left B (sq_nonneg _))
    _ ≤ V := minor _ t

/-- A finite subseries of a geometric series is bounded uniformly in its last term. -/
theorem geometric_subsum (s : Finset ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    (∑ i ∈ s, r^i) ≤ 1/(1-r) := by
  let D := s.sup id + 1
  have incl : s ⊆ Finset.range D := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
  calc
    (∑ i ∈ s, r^i) ≤ ∑ i ∈ Finset.range D, r^i :=
      Finset.sum_le_sum_of_subset_of_nonneg incl (fun i _ _ => pow_nonneg hr i)
    _ ≤ 1/(1-r) := by
      apply (le_div_iff₀ (sub_pos.mpr hr')).mpr
      rw [geom_sum_mul_neg]
      linarith [pow_nonneg hr D]

/-- Absolute separation between natural-number grid sites. -/
def natSep (a b : ℕ) := (a-b) + (b-a)

/-- A centered geometric kernel has bounded row sum on any integer truncation. -/
theorem centered_geometric_subsum (s : Finset ℕ) (k : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) :
    (∑ i ∈ s, r^(natSep i k)) ≤ 2/(1-r) := by
  classical
  let u := s.filter (fun i => i ≤ k)
  let v := s.filter (fun i => ¬ i ≤ k)
  have inj₁ : Set.InjOn (fun i : ℕ => natSep i k) (↑u : Set ℕ) := by
    intro i hi j hj eq
    have hi' : i ≤ k := (Finset.mem_filter.mp hi).2
    have hj' : j ≤ k := (Finset.mem_filter.mp hj).2
    change (i-k) + (k-i) = (j-k) + (k-j) at eq
    omega
  have inj₂ : Set.InjOn (fun i : ℕ => natSep i k) (↑v : Set ℕ) := by
    intro i hi j hj eq
    have hi' : ¬ i ≤ k := (Finset.mem_filter.mp hi).2
    have hj' : ¬ j ≤ k := (Finset.mem_filter.mp hj).2
    change (i-k) + (k-i) = (j-k) + (k-j) at eq
    omega
  have left := geometric_subsum (u.image (fun i => natSep i k)) hr hr'
  have right := geometric_subsum (v.image (fun i => natSep i k)) hr hr'
  rw [Finset.sum_image inj₁] at left
  rw [Finset.sum_image inj₂] at right
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => i ≤ k)]
  change (∑ i ∈ u, r^(natSep i k)) + (∑ i ∈ v, r^(natSep i k)) ≤ _
  linarith only [left,right,show (2:ℝ)/(1-r) = 1/(1-r) + 1/(1-r) by ring]

/-- Separate coordinate bounds remain valid after restricting the set of tuples. -/
theorem sum_le_product_of_lane_bounds {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : Finset (ι → κ)) (v : (ι → κ) → ℝ) (g : ι → κ → ℝ) (B : ι → ℝ)
    (hg : ∀ i j, 0 ≤ g i j) (cap : ∀ x ∈ s, v x ≤ ∏ i, g i (x i))
    (price : ∀ i, ∑ j, g i j ≤ B i) :
    (∑ x ∈ s, v x) ≤ ∏ i, B i := by
  classical
  calc
    _ ≤ ∑ x ∈ s, ∏ i, g i (x i) := Finset.sum_le_sum cap
    _ ≤ ∑ x : ι → κ, ∏ i, g i (x i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => Finset.prod_nonneg fun i _ => hg i (x i))
    _ = ∏ i, ∑ j, g i j := (Fintype.prod_sum g).symm
    _ ≤ ∏ i, B i := Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun j _ => hg i j)
      (fun i _ => price i)

/-- Casting integer separation recovers ordinary real absolute distance. -/
theorem natSep_cast (i k : ℕ) : (natSep i k : ℝ) = |(i:ℝ)-(k:ℝ)| := by
  rcases le_total i k with h | h
  · have hh : (i:ℝ) ≤ k := by exact_mod_cast h
    rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    simp only [natSep, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
    ring
  · have hh : (k:ℝ) ≤ i := by exact_mod_cast h
    rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    simp [natSep, Nat.sub_eq_zero_of_le h, Nat.cast_sub h]

/-- The reciprocal geometric deficit for a lane of scale B is at most B+1. -/
theorem inv_exp_deficit {B : ℝ} (hB : 0 < B) :
    1/(1-Real.exp (-(1/B))) ≤ B+1 := by
  have pos : 0 < (1:ℝ)/B := by positivity
  have hr : Real.exp (-(1/B)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h : (B+1) * Real.exp (-(1/B)) ≤ B := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/B)) hB.le
    have cancel : B * (1/B) = 1 := by field_simp
    nlinarith only [h',cancel]
  apply (div_le_iff₀ (sub_pos.mpr hr)).mpr
  nlinarith only [h]

/-- The sum of a shifted Gaussian on any truncated integer lane is O(B),
uniformly in the center, where B is the width. -/
theorem shifted_gaussian_subsum (s : Finset ℕ) {B μ : ℝ} (k : ℕ)
    (hB : 1 ≤ B) (hk : |(k:ℝ)-μ| ≤ 1) :
    (∑ i ∈ s, Real.exp (-(((i:ℝ)-μ)/B)^2)) ≤ 4*Real.exp (5/4:ℝ)*B := by
  have pos : 0 < B := by linarith
  let q := Real.exp (-(1/B))
  have qpos : 0 ≤ q := (Real.exp_pos _).le
  have qlt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (one_div_pos.mpr pos))
  have bound (i : ℕ) : Real.exp (-(((i:ℝ)-μ)/B)^2) ≤ Real.exp (5/4:ℝ)*q^natSep i k := by
    have sep : (natSep i k : ℝ) ≤ |(i:ℝ)-μ|+1 := by
      rw [natSep_cast]
      calc
        |(i:ℝ)-(k:ℝ)| = |((i:ℝ)-μ)+(μ-(k:ℝ))| := by congr 1; ring
        _ ≤ |(i:ℝ)-μ| + |μ-(k:ℝ)| := abs_add_le _ _
        _ ≤ _ := by rw [abs_sub_comm μ (k:ℝ)]; linarith
    have sep' := div_le_div_of_nonneg_right sep pos.le
    rw [add_div] at sep'
    have small : (1:ℝ)/B ≤ 1 := (div_le_one pos).mpr hB
    have square : (|(i:ℝ)-μ|/B)^2 = (((i:ℝ)-μ)/B)^2 := by rw [div_pow,div_pow,sq_abs]
    have yy := sq_nonneg (|(i:ℝ)-μ|/B-(1/2:ℝ))
    have ab : |(i:ℝ)-μ|/B ≤ (((i:ℝ)-μ)/B)^2+1/4 := by nlinarith only [yy,square]
    dsimp only [q]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [show (natSep i k : ℝ)*(-(1/B)) = -((natSep i k : ℝ)/B) by ring]
    linarith only [sep',small,ab]
  have lane := centered_geometric_subsum s k qpos qlt
  have dd : 1/(1-q) ≤ B+1 := inv_exp_deficit pos
  have geo : 2/(1-q) ≤ 2*(B+1) := by nlinarith only [dd,show 2/(1-q) = 2*(1/(1-q)) by ring]
  calc
    _ ≤ ∑ i ∈ s, Real.exp (5/4:ℝ)*q^(natSep i k) := Finset.sum_le_sum (fun i _ => bound i)
    _ = Real.exp (5/4:ℝ)*(∑ i ∈ s, q^(natSep i k)) := (Finset.mul_sum ..).symm
    _ ≤ Real.exp (5/4:ℝ)*(2*(B+1)) := mul_le_mul_of_nonneg_left (lane.trans geo) (Real.exp_pos _).le
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hB (Real.exp_pos (5/4:ℝ)).le]

/-- The free gaps in one lower-bound box. Adding H keeps every selected
contact gap open, including those of zero barycentric weight. -/
def freeGap {ι : Type*} (base : ι → ℕ) (H : ℕ) (z : ι → Fin H) (i : ι) : ℕ :=
  base i + H + (z i).val

/-- An enclosed lower box leaves a common tail of length R after every last
jump, for all the permitted translations at once. -/
theorem gapCode_room {ι : Type*} [Fintype ι] (N U H R : ℕ) (base : ι → ℕ)
    (cap : U + (∑ i, base i) + Fintype.card ι * (2*H) + R ≤ N)
    (x : Fin U × (ι → Fin H)) :
    x.1.val + (∑ i, freeGap base H x.2 i) + R ≤ N ∧
      (N - ∑ i, freeGap base H x.2 i) + (∑ i, freeGap base H x.2 i) = N := by
  have b : (∑ i, freeGap base H x.2 i) ≤ (∑ i, base i) + Fintype.card ι * (2*H) := by
    calc
      _ ≤ ∑ i, (base i + 2*H) := Finset.sum_le_sum fun i _ => by
        have := (x.2 i).isLt
        unfold freeGap
        omega
      _ = _ := by simp [Finset.sum_add_distrib]
  have o := x.1.isLt
  constructor <;> omega

/-- Rounding a free center down, then translating within its H-box, makes
an error of at most 2H in that coordinate. -/
theorem freeGap_error {ι : Type*} (base : ι → ℕ) (H : ℕ) (z : ι → Fin H)
    (i : ι) (v : ℝ) (lo : (base i : ℝ) ≤ v) (hi : v ≤ (base i : ℝ) + 1) :
    |(freeGap base H z i : ℝ)-v| ≤ 2*(H:ℝ) := by
  have zh : ((z i).val : ℝ) < (H:ℝ) := by exact_mod_cast (z i).isLt
  have Hpos : 1 ≤ H := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (z i).isLt)
  have Hr : (1:ℝ) ≤ H := by exact_mod_cast Hpos
  have zn : (0:ℝ) ≤ (z i).val := by positivity
  simp only [freeGap, Nat.cast_add]
  rw [abs_of_nonneg (by linarith)]
  linarith

end HearingTetrahedra.ContactRate
