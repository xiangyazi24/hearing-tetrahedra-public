import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Straight lines folded into a wedge

A line in the plane that misses the edge of a wedge is folded into the wedge by folding the
azimuth with a triangular wave. The folded line consists of straight pieces of the same speed,
and at a wall of the wedge the component of the velocity along the wall is continuous. The fold
extends continuously to the lines through the edge.
-/

noncomputable section

open Set Filter
open scoped Topology ComplexConjugate

namespace HearingTetrahedra.Wave.OrbitCover

/-- The azimuth folded into the interval from zero to `π / ν`. -/
def foldAngle (ν θ : ℝ) : ℝ := Real.arccos (Real.cos (ν * θ)) / ν

/-- The folded azimuth depends continuously on the azimuth. -/
theorem continuous_foldAngle (ν : ℝ) : Continuous (foldAngle ν) := by
  unfold foldAngle
  exact (Real.continuous_arccos.comp (Real.continuous_cos.comp
    (continuous_const.mul continuous_id))).div_const ν

/-- The folded azimuth lies in the wedge. -/
theorem foldAngle_mem {ν : ℝ} (hν : 0 < ν) (θ : ℝ) : foldAngle ν θ ∈ Icc 0 (Real.pi / ν) :=
  ⟨div_nonneg (Real.arccos_nonneg _) hν.le, div_le_div_of_nonneg_right (Real.arccos_le_pi _) hν.le⟩

/-- An azimuth in the wedge with the same cosine is the folded azimuth. -/
theorem eq_foldAngle {ν : ℝ} (hν : 0 < ν) {α θ : ℝ} (hα : α ∈ Icc 0 (Real.pi / ν))
    (h : Real.cos (ν * α) = Real.cos (ν * θ)) : α = foldAngle ν θ := by
  have h1 : ν * α ≤ Real.pi := by
    rw [mul_comm]
    exact (le_div_iff₀ hν).mp hα.2
  rw [foldAngle, ← h, Real.arccos_cos (mul_nonneg hν.le hα.1) h1, mul_div_cancel_left₀ _ hν.ne']

/-- The folded azimuth is linear with slope one or minus one on both sides of every azimuth, and
the slopes differ only at a wall. -/
theorem foldAngle_sides {ν : ℝ} (hν : 0 < ν) (θ : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      (∀ ω ∈ Icc 0 η, foldAngle ν (θ + ω) = foldAngle ν θ + s₁ * ω) ∧
      (∀ ω ∈ Icc (-η) 0, foldAngle ν (θ + ω) = foldAngle ν θ + s₂ * ω) ∧
      (s₁ = s₂ ∨ foldAngle ν θ = 0 ∨ foldAngle ν θ = Real.pi / ν) := by
  have hπ := Real.pi_pos
  set k : ℤ := ⌊ν * θ / (2 * Real.pi)⌋ with hk
  set y : ℝ := ν * θ - k * (2 * Real.pi) with hy
  have hy0 : 0 ≤ y := by
    have h1 := Int.floor_le (ν * θ / (2 * Real.pi))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hy1 : y < 2 * Real.pi := by
    have h1 := Int.lt_floor_add_one (ν * θ / (2 * Real.pi))
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  have f0 (ω : ℝ) : foldAngle ν (θ + ω) = Real.arccos (Real.cos (y + ν * ω)) / ν := by
    rw [foldAngle, ← Real.cos_sub_int_mul_two_pi (ν * (θ + ω)) k]
    congr 3
    rw [hy]
    ring
  have f1 := f0 0
  rw [add_zero, mul_zero, add_zero] at f1
  have a1 {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ Real.pi) : Real.arccos (Real.cos x) = x :=
    Real.arccos_cos h1 h2
  have a2 {x : ℝ} (h1 : Real.pi ≤ x) (h2 : x ≤ 2 * Real.pi) :
      Real.arccos (Real.cos x) = 2 * Real.pi - x := by
    rw [← Real.cos_two_pi_sub]
    exact Real.arccos_cos (by linarith) (by linarith)
  have a3 {x : ℝ} (h1 : -Real.pi ≤ x) (h2 : x ≤ 0) : Real.arccos (Real.cos x) = -x := by
    rw [← Real.cos_neg]
    exact Real.arccos_cos (by linarith) (by linarith)
  have right {r ω : ℝ} (h : ω ∈ Icc 0 (r / ν)) : 0 ≤ ν * ω ∧ ν * ω ≤ r :=
    ⟨mul_nonneg hν.le h.1, by rw [mul_comm]; exact (le_div_iff₀ hν).mp h.2⟩
  have left {r ω : ℝ} (h : ω ∈ Icc (-(r / ν)) 0) : -r ≤ ν * ω ∧ ν * ω ≤ 0 := by
    refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hν.le h.2⟩
    have h1 : -ω ≤ r / ν := by linarith [h.1]
    rw [le_div_iff₀ hν] at h1
    linarith
  rcases hy0.eq_or_lt with h | h
  · refine ⟨Real.pi / ν, div_pos hπ hν, 1, -1, Or.inl rfl, Or.inr rfl, fun ω hω => ?_,
      fun ω hω => ?_, Or.inr (Or.inl ?_)⟩
    · obtain ⟨h1, h2⟩ := right hω
      rw [f0, f1, ← h, zero_add, a1 h1 h2, a1 le_rfl hπ.le]
      field_simp
      ring
    · obtain ⟨h1, h2⟩ := left hω
      rw [f0, f1, ← h, zero_add, a3 h1 h2, a1 le_rfl hπ.le]
      field_simp
      ring
    · rw [f1, ← h, a1 le_rfl hπ.le, zero_div]
  rcases lt_trichotomy y Real.pi with h' | h' | h'
  · refine ⟨min y (Real.pi - y) / ν, div_pos (lt_min h (by linarith)) hν, 1, 1, Or.inl rfl,
      Or.inl rfl, fun ω hω => ?_, fun ω hω => ?_, Or.inl rfl⟩
    · obtain ⟨h1, h2⟩ := right hω
      have h3 := min_le_right y (Real.pi - y)
      rw [f0, f1, a1 (by linarith) (by linarith), a1 h.le h'.le]
      field_simp
    · obtain ⟨h1, h2⟩ := left hω
      have h3 := min_le_left y (Real.pi - y)
      rw [f0, f1, a1 (by linarith) (by linarith), a1 h.le h'.le]
      field_simp
  · refine ⟨Real.pi / ν, div_pos hπ hν, -1, 1, Or.inr rfl, Or.inl rfl, fun ω hω => ?_,
      fun ω hω => ?_, Or.inr (Or.inr ?_)⟩
    · obtain ⟨h1, h2⟩ := right hω
      rw [f0, f1, h', a2 (by linarith) (by linarith), a1 hπ.le le_rfl]
      field_simp
      ring
    · obtain ⟨h1, h2⟩ := left hω
      rw [f0, f1, h', a1 (by linarith) (by linarith), a1 hπ.le le_rfl]
      field_simp
    · rw [f1, h', a1 hπ.le le_rfl]
  · refine ⟨min (y - Real.pi) (2 * Real.pi - y) / ν,
      div_pos (lt_min (by linarith) (by linarith)) hν, -1, -1, Or.inr rfl, Or.inr rfl,
      fun ω hω => ?_, fun ω hω => ?_, Or.inl rfl⟩
    · obtain ⟨h1, h2⟩ := right hω
      have h3 := min_le_right (y - Real.pi) (2 * Real.pi - y)
      rw [f0, f1, a2 (by linarith) (by linarith), a2 h'.le hy1.le]
      field_simp
      ring
    · obtain ⟨h1, h2⟩ := left hω
      have h3 := min_le_left (y - Real.pi) (2 * Real.pi - y)
      rw [f0, f1, a2 (by linarith) (by linarith), a2 h'.le hy1.le]
      field_simp
      ring

/-- The unit vector with a given azimuth. -/
def direction (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

/-- The direction has norm one. -/
theorem norm_direction (θ : ℝ) : ‖direction θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

/-- Azimuths add when directions are multiplied. -/
theorem direction_add (a b : ℝ) : direction (a + b) = direction a * direction b := by
  rw [direction, direction, direction, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Conjugation changes the sign of the azimuth. -/
theorem conj_direction (a : ℝ) : conj (direction a) = direction (-a) := by
  rw [direction, direction, ← Complex.exp_conj]
  congr 1
  simp

/-- Directions depend continuously on the azimuth. -/
theorem continuous_direction : Continuous direction := by
  unfold direction
  fun_prop

/-- Polar coordinates. -/
theorem norm_mul_direction (w : ℂ) : (‖w‖ : ℂ) * direction w.arg = w :=
  Complex.norm_mul_exp_arg_mul_I w

/-- The point `w`, turned by the angle `χ` and folded into the wedge. -/
def foldPoint (ν χ : ℝ) (w : ℂ) : ℂ := ‖w‖ * direction (foldAngle ν (w.arg + χ))

/-- Folding keeps the distance to the edge. -/
theorem norm_foldPoint (ν χ : ℝ) (w : ℂ) : ‖foldPoint ν χ w‖ = ‖w‖ := by
  rw [foldPoint, norm_mul, norm_direction, mul_one, Complex.norm_real, norm_norm]

/-- The fold is continuous off the negative axis and at the edge. -/
theorem continuousAt_foldPoint (ν χ : ℝ) {w : ℂ} (h : w ∈ Complex.slitPlane ∨ w = 0) :
    ContinuousAt (foldPoint ν χ) w := by
  rcases h with h | rfl
  · have h1 : ContinuousAt (fun w : ℂ => foldAngle ν (w.arg + χ)) w :=
      (continuous_foldAngle ν).continuousAt.comp
        ((Complex.continuousAt_arg h).add continuousAt_const)
    exact (Complex.continuous_ofReal.comp continuous_norm).continuousAt.mul
      (continuous_direction.continuousAt.comp h1)
  · have h1 : foldPoint ν χ 0 = 0 := by rw [foldPoint, norm_zero, Complex.ofReal_zero, zero_mul]
    rw [ContinuousAt, h1, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_foldPoint]
    exact continuous_norm.tendsto' 0 0 norm_zero

/-- Where the turned azimuth lies in the wedge the fold is a rotation. -/
theorem foldPoint_of_mem {ν χ : ℝ} (hν : 0 < ν) {w : ℂ}
    (h : w.arg + χ ∈ Icc 0 (Real.pi / ν)) : foldPoint ν χ w = w * direction χ := by
  rw [foldPoint, ← eq_foldAngle hν h rfl, direction_add, ← mul_assoc, norm_mul_direction]

/-- Where the turned azimuth lies in a reversed copy of the wedge the fold is a reflection. -/
theorem foldPoint_of_reversed {ν χ : ℝ} (hν : 0 < ν) {w : ℂ} {m : ℤ}
    (h : 2 * m * (Real.pi / ν) - (w.arg + χ) ∈ Icc 0 (Real.pi / ν)) :
    foldPoint ν χ w = direction (2 * m * (Real.pi / ν)) * conj (w * direction χ) := by
  have h1 : 2 * m * (Real.pi / ν) - (w.arg + χ) = foldAngle ν (w.arg + χ) := by
    refine eq_foldAngle hν h ?_
    rw [← Real.cos_neg (ν * (w.arg + χ)), ← Real.cos_add_int_mul_two_pi (-(ν * (w.arg + χ))) m]
    congr 1
    field_simp
    ring
  have h2 : conj (w * direction χ) = ‖w‖ * direction (-(w.arg + χ)) := by
    rw [map_mul]
    nth_rw 1 [← norm_mul_direction w]
    rw [map_mul, Complex.conj_ofReal, conj_direction, conj_direction, mul_assoc,
      ← direction_add, neg_add]
  rw [foldPoint, ← h1, h2, sub_eq_add_neg, direction_add]
  ring

/-- On a set of azimuths where the folded azimuth has slope one or minus one, the folded point
`1 + u r` is the turned point or the turned conjugate point. -/
private theorem fold_on_side {ν : ℝ} {θ : ℝ} {s : ℝ} {J : Set ℝ} {r : ℂ} {u : ℝ}
    (hs : s = 1 ∨ s = -1) (hJ : ∀ ω ∈ J, foldAngle ν (θ + ω) = foldAngle ν θ + s * ω)
    (hu : (1 + u * r : ℂ).arg ∈ J) :
    (‖(1 + u * r : ℂ)‖ : ℂ) * direction (foldAngle ν (θ + (1 + u * r : ℂ).arg)) =
      direction (foldAngle ν θ) * (1 + u * (if s = 1 then r else conj r)) := by
  rw [hJ _ hu, direction_add]
  rcases hs with rfl | rfl
  · rw [if_pos rfl, one_mul, mul_left_comm, norm_mul_direction]
  · have h1 : (‖(1 + u * r : ℂ)‖ : ℂ) * direction (-1 * (1 + u * r : ℂ).arg) =
        1 + u * conj r := by
      rw [neg_one_mul, ← conj_direction]
      nth_rw 1 [← Complex.conj_ofReal]
      rw [← map_mul, norm_mul_direction]
      simp
    rw [if_neg (by norm_num), mul_left_comm, h1]

/-- **A line folded into the wedge.** Near every point that is not on the closed left half plane
the folded line is straight on both sides, with the speed of the line, and the two velocities
differ only at a wall, where their components along the wall agree. -/
theorem foldPoint_line {ν : ℝ} (hν : 0 < ν) (χ : ℝ) {w : ℂ} (hw : 0 < w.re) (V : ℂ) :
    ∃ a b : ℂ, ∃ δ : ℝ, 0 < δ ∧ ‖a‖ = ‖V‖ ∧ ‖b‖ = ‖V‖ ∧
      (∀ u ∈ Icc (-δ) 0, foldPoint ν χ (w + u * V) = foldPoint ν χ w + u * a) ∧
      (∀ u ∈ Icc 0 δ, foldPoint ν χ (w + u * V) = foldPoint ν χ w + u * b) ∧
      (a = b ∨ (foldAngle ν (w.arg + χ) = 0 ∨ foldAngle ν (w.arg + χ) = Real.pi / ν) ∧
        (conj (direction (foldAngle ν (w.arg + χ))) * a).re =
          (conj (direction (foldAngle ν (w.arg + χ))) * b).re) := by
  have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw; exact hw.false
  obtain ⟨η, hη, s₁, s₂, h₁, h₂, r₁, r₂, hs⟩ := foldAngle_sides hν (w.arg + χ)
  set d := direction (foldAngle ν (w.arg + χ)) with hd
  set r : ℂ := V / w with hr
  have hV : V = w * r := by rw [hr, mul_div_cancel₀ _ hw0]
  have hline (u : ℝ) : w + u * V = w * (1 + u * r) := by rw [hV]; ring
  have hc : ContinuousAt (fun u : ℝ => (1 + u * r : ℂ)) 0 := by fun_prop
  have h0 : (1 + ((0 : ℝ) : ℂ) * r : ℂ) = 1 := by simp
  have e1 : ∀ᶠ u : ℝ in 𝓝 0, 0 < (1 + u * r : ℂ).re := by
    refine (Complex.continuous_re.continuousAt.comp hc).eventually (lt_mem_nhds ?_)
    change 0 < (1 + ((0 : ℝ) : ℂ) * r : ℂ).re
    rw [h0, Complex.one_re]
    exact one_pos
  have e2 : ∀ᶠ u : ℝ in 𝓝 0, |(1 + u * r : ℂ).arg| < η := by
    have h1 : ContinuousAt (fun u : ℝ => |(1 + u * r : ℂ).arg|) 0 := by
      refine continuous_abs.continuousAt.comp (ContinuousAt.comp (g := Complex.arg) ?_ hc)
      rw [h0]
      exact Complex.continuousAt_arg Complex.one_mem_slitPlane
    refine h1.eventually (gt_mem_nhds ?_)
    change |(1 + ((0 : ℝ) : ℂ) * r : ℂ).arg| < η
    rw [h0, Complex.arg_one, abs_zero]
    exact hη
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (e1.and e2)
  have near (u : ℝ) (hu : |u| ≤ δ / 2) :
      0 < (1 + u * r : ℂ).re ∧ |(1 + u * r : ℂ).arg| < η := by
    apply hball
    rw [Real.dist_eq, sub_zero]
    linarith
  have hfold (u : ℝ) (hu : |u| ≤ δ / 2) : foldPoint ν χ (w + u * V) =
      ‖w‖ * ((‖(1 + u * r : ℂ)‖ : ℂ) *
        direction (foldAngle ν (w.arg + χ + (1 + u * r : ℂ).arg))) := by
    have h1 := (near u hu).1
    have h2 : (1 + u * r : ℂ) ≠ 0 := fun h => by rw [h, Complex.zero_re] at h1; exact h1.false
    have a1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
    have a2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1))
    rw [hline, foldPoint, norm_mul, Complex.arg_mul hw0 h2 ⟨by linarith, by linarith⟩]
    push_cast
    rw [mul_assoc, add_right_comm]
  have himag (u : ℝ) : (1 + u * r : ℂ).im = u * r.im := by simp
  have main {s : ℝ} (hs' : s = 1 ∨ s = -1) {J : Set ℝ}
      (hJ : ∀ ω ∈ J, foldAngle ν (w.arg + χ + ω) = foldAngle ν (w.arg + χ) + s * ω)
      {u : ℝ} (hu : |u| ≤ δ / 2) (hm : (1 + u * r : ℂ).arg ∈ J) :
      foldPoint ν χ (w + u * V) =
        foldPoint ν χ w + u * (‖w‖ * d * if s = 1 then r else conj r) := by
    rw [hfold u hu, fold_on_side hs' hJ hm, foldPoint]
    ring
  have hnorm (s : ℝ) : ‖(‖w‖ * d * if s = 1 then r else conj r : ℂ)‖ = ‖V‖ := by
    have h1 : ‖(if s = 1 then r else conj r : ℂ)‖ = ‖r‖ := by
      split_ifs
      · rfl
      · exact Complex.norm_conj r
    rw [norm_mul, norm_mul, h1, hd, norm_direction, mul_one, Complex.norm_real, norm_norm, hV,
      norm_mul]
  have hre (s : ℝ) : (conj d * (‖w‖ * d * if s = 1 then r else conj r)).re = ‖w‖ * r.re := by
    have h1 : conj d * d = 1 := by
      rw [hd, conj_direction, ← direction_add, neg_add_cancel, direction]
      simp
    have h2 : conj d * (‖w‖ * d * if s = 1 then r else conj r) =
        ‖w‖ * if s = 1 then r else conj r := by linear_combination (‖w‖ * if s = 1 then r
          else conj r : ℂ) * h1
    rw [h2, Complex.re_ofReal_mul]
    split_ifs
    · rfl
    · rw [Complex.conj_re]
  have pos_mem {u : ℝ} (hu : |u| ≤ δ / 2) (h : 0 ≤ u * r.im) :
      (1 + u * r : ℂ).arg ∈ Icc 0 η :=
    ⟨Complex.arg_nonneg_iff.mpr (by rw [himag]; exact h), (le_abs_self _).trans (near u hu).2.le⟩
  have neg_mem {u : ℝ} (hu : |u| ≤ δ / 2) (h : u * r.im ≤ 0) :
      (1 + u * r : ℂ).arg ∈ Icc (-η) 0 := by
    refine ⟨(abs_le.mp (near u hu).2.le).1, ?_⟩
    rcases h.eq_or_lt with h | h
    · have h1 : (1 + u * r : ℂ) = ((1 + u * r : ℂ).re : ℂ) := by
        apply Complex.ext
        · rw [Complex.ofReal_re]
        · rw [Complex.ofReal_im, himag, h]
      rw [h1, Complex.arg_ofReal_of_nonneg (near u hu).1.le]
    · exact (Complex.arg_neg_iff.mpr (by rw [himag]; exact h)).le
  have absl {u : ℝ} (hu : u ∈ Icc (-(δ / 2)) 0) : |u| ≤ δ / 2 :=
    abs_le.mpr ⟨hu.1, by linarith [hu.2]⟩
  have absr {u : ℝ} (hu : u ∈ Icc 0 (δ / 2)) : |u| ≤ δ / 2 :=
    abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  have alt (x y : ℝ) (hxy : x = y ∨ foldAngle ν (w.arg + χ) = 0 ∨
      foldAngle ν (w.arg + χ) = Real.pi / ν) :
      ((‖w‖ * d * if x = 1 then r else conj r : ℂ) = ‖w‖ * d * if y = 1 then r else conj r) ∨
        (foldAngle ν (w.arg + χ) = 0 ∨ foldAngle ν (w.arg + χ) = Real.pi / ν) ∧
          (conj d * (‖w‖ * d * if x = 1 then r else conj r)).re =
            (conj d * (‖w‖ * d * if y = 1 then r else conj r)).re := by
    rcases hxy with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨h, by rw [hre, hre]⟩
  rcases le_total 0 r.im with hi | hi
  · refine ⟨_, _, δ / 2, half_pos hδ, hnorm s₂, hnorm s₁, fun u hu => ?_, fun u hu => ?_,
      alt s₂ s₁ (hs.imp_left Eq.symm)⟩
    · exact main h₂ r₂ (absl hu)
        (neg_mem (absl hu) (mul_nonpos_of_nonpos_of_nonneg hu.2 hi))
    · exact main h₁ r₁ (absr hu) (pos_mem (absr hu) (mul_nonneg hu.1 hi))
  · refine ⟨_, _, δ / 2, half_pos hδ, hnorm s₁, hnorm s₂, fun u hu => ?_, fun u hu => ?_,
      alt s₁ s₂ hs⟩
    · exact main h₁ r₁ (absl hu)
        (pos_mem (absl hu) (mul_nonneg_of_nonpos_of_nonpos hu.2 hi))
    · exact main h₂ r₂ (absr hu)
        (neg_mem (absr hu) (mul_nonpos_of_nonneg_of_nonpos hu.1 hi))

end HearingTetrahedra.Wave.OrbitCover
