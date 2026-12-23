import HearingTetrahedra.Wave.ImageEvaluation.SectionWeights
import HearingTetrahedra.Wave.PeriodicTrace.Carriers
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth weights for the evaluation of a family of rays

Plateau functions, smooth averages over the marks with times near a given time, and the expansion
of the trace of a weight that is cut off by finitely many functions.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

/-- A smooth function of the squared distance: one up to half the radius, zero beyond it. -/
def plateau (r q : ℝ) : ℝ := Real.smoothTransition ((r ^ 2 - q) / (r ^ 2 * (3 / 4)))

/-- The plateau is smooth. -/
theorem contDiff_plateau (r : ℝ) : ContDiff ℝ ∞ (plateau r) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The plateau is one up to half the radius. -/
theorem plateau_eq_one {r q : ℝ} (hr : 0 < r) (hq : q ≤ (r / 2) ^ 2) : plateau r q = 1 := by
  refine Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr ?_)
  linarith [show (r / 2) ^ 2 = r ^ 2 / 4 by ring]

/-- Where the plateau does not vanish, the distance is less than the radius. -/
theorem lt_of_plateau_ne_zero {r q : ℝ} (h : plateau r q ≠ 0) : q < r ^ 2 := by
  by_contra h1
  refine h (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_))
  · linarith [not_lt.mp h1]
  · positivity

/-- A smooth function that is the reciprocal from one on. -/
def smoothInv (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1) / t

/-- From one on the smooth reciprocal is the reciprocal. -/
theorem smoothInv_eq {t : ℝ} (ht : 1 ≤ t) : smoothInv t = t⁻¹ := by
  rw [smoothInv, Real.smoothTransition.one_of_one_le (by linarith), one_div]

/-- The smooth reciprocal is smooth. -/
theorem contDiff_smoothInv : ContDiff ℝ ∞ smoothInv := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  by_cases ht : t < 1 / 2
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with u hu
    rw [smoothInv, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]
  · have h0 : t ≠ 0 := by
      intro h
      exact ht (by rw [h]; norm_num)
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffAt.div contDiffAt_id h0

variable {m : ℕ}

/-- The weight of the mark `j` for the time `a`: the mark times near `a` up to multiples of the
total delay. -/
def nearWeight (ρ a : ℝ) (s : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : ℝ :=
  ∑ k ∈ Finset.range 8, plateau ρ ((markTime s j + k * ∑ i, s i - a) ^ 2)

/-- The average squared distance to `c` of the marks with times near `a`. -/
def nearMeanSq (ρ a : ℝ) (c : Point) (z : MarkedPoint m) : ℝ :=
  smoothInv (∑ j, nearWeight ρ a z.2 j) * ∑ j, nearWeight ρ a z.2 j * ‖z.1 j - c‖ ^ 2

/-- The weights of the marks are not negative. -/
theorem nearWeight_nonneg (ρ a : ℝ) (s : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    0 ≤ nearWeight ρ a s j :=
  Finset.sum_nonneg fun _ _ => Real.smoothTransition.nonneg _

/-- A mark with a nonzero weight has a time near `a`. -/
theorem exists_near_of_nearWeight_ne_zero {ρ a : ℝ} (hρ : 0 < ρ) {s : Fin (m + 1) → ℝ}
    {j : Fin (m + 1)} (h : nearWeight ρ a s j ≠ 0) :
    ∃ k < 8, |markTime s j + (k : ℕ) * ∑ i, s i - a| < ρ := by
  obtain ⟨k, hk, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨k, Finset.mem_range.mp hk,
    abs_lt_of_sq_lt_sq (lt_of_plateau_ne_zero h1) hρ.le⟩

/-- The weight of a mark vanishes if its time is far from `a`. -/
theorem nearWeight_eq_zero {ρ a : ℝ} (hρ : 0 < ρ) {s : Fin (m + 1) → ℝ} {j : Fin (m + 1)}
    (h : ∀ k < 8, ρ ≤ |markTime s j + (k : ℕ) * ∑ i, s i - a|) : nearWeight ρ a s j = 0 := by
  by_contra h1
  obtain ⟨k, hk, h2⟩ := exists_near_of_nearWeight_ne_zero hρ h1
  exact absurd h2 (not_lt.mpr (h k hk))

/-- The mark times depend smoothly on the delays. -/
theorem contDiff_markTime (j : Fin (m + 1)) :
    ContDiff ℝ ∞ fun s : Fin (m + 1) → ℝ => markTime s j :=
  ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i

/-- The average squared distance is smooth. -/
theorem contDiff_nearMeanSq (ρ a : ℝ) (c : Point) :
    ContDiff ℝ ∞ (nearMeanSq (m := m) ρ a c) := by
  have hw (j : Fin (m + 1)) : ContDiff ℝ ∞ fun z : MarkedPoint m => nearWeight ρ a z.2 j := by
    refine ContDiff.sum fun k _ => (contDiff_plateau ρ).comp ?_
    have h1 : ContDiff ℝ ∞ fun z : MarkedPoint m => markTime z.2 j :=
      (contDiff_markTime j).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun z : MarkedPoint m => ∑ i, z.2 i :=
      ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).comp contDiff_snd
    exact ((h1.add (contDiff_const.mul h2)).sub contDiff_const).pow 2
  have hx (j : Fin (m + 1)) : ContDiff ℝ ∞ fun z : MarkedPoint m => ‖z.1 j - c‖ ^ 2 :=
    (((contDiff_apply ℝ Point j).comp contDiff_fst).sub contDiff_const).norm_sq ℝ
  exact (contDiff_smoothInv.comp (ContDiff.sum fun j _ => hw j)).mul
    (ContDiff.sum fun j _ => (hw j).mul (hx j))

/-- With positive delays smaller than the mesh there is a mark near every time. -/
theorem exists_mark_near {s : Fin (m + 1) → ℝ} {η a : ℝ} (_hpos : ∀ i, 0 ≤ s i)
    (hη : ∀ i, s i ≤ η) (hT : 0 < ∑ i, s i) (ha : 0 ≤ a) (ha' : a < 8 * ∑ i, s i) :
    ∃ j, ∃ k < 8, |markTime s j + (k : ℕ) * ∑ i, s i - a| ≤ η := by
  obtain ⟨T, hTdef⟩ : ∃ T, T = ∑ i, s i := ⟨_, rfl⟩
  rw [← hTdef] at hT ha' ⊢
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊a / T⌋₊ := ⟨_, rfl⟩
  have h1 : (k : ℝ) ≤ a / T := hk ▸ Nat.floor_le (div_nonneg ha hT.le)
  have h2 : a / T < k + 1 := hk ▸ Nat.lt_floor_add_one _
  rw [le_div_iff₀ hT] at h1
  rw [div_lt_iff₀ hT] at h2
  have hk8 : k < 8 := by
    have h3 : (k : ℝ) < 8 := lt_of_mul_lt_mul_right (h1.trans_lt ha') hT.le
    exact_mod_cast h3
  have h0 : markTime s 0 = 0 :=
    Finset.sum_eq_zero fun i hi => absurd (Finset.mem_Iio.mp hi) (Fin.not_lt_zero i)
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun j => markTime s j ≤ a - k * T
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h0]; linarith⟩⟩
  have hj := (Finset.mem_filter.mp (S.max'_mem hS)).2
  refine ⟨S.max' hS, k, hk8, ?_⟩
  have hsucc : markTime s (S.max' hS) + s (S.max' hS) =
      ∑ i ∈ Finset.Iic (S.max' hS), s i := by
    rw [markTime, ← Finset.Iio_insert, Finset.sum_insert (by simp), add_comm]
  have hge : a - k * T ≤ markTime s (S.max' hS) + s (S.max' hS) := by
    by_cases hlast : S.max' hS = Fin.last m
    · rw [hsucc, hlast, show Finset.Iic (Fin.last m) = Finset.univ from
        Finset.eq_univ_of_forall fun i => Finset.mem_Iic.mpr (Fin.le_last i), ← hTdef]
      linarith
    · have hlt : S.max' hS < Fin.last m := lt_of_le_of_ne (Fin.le_last _) hlast
      obtain ⟨j', hj'⟩ : ∃ j' : Fin (m + 1), (j' : ℕ) = (S.max' hS : ℕ) + 1 :=
        ⟨⟨(S.max' hS : ℕ) + 1, by
          have := Fin.lt_def.mp hlt
          rw [Fin.val_last] at this
          omega⟩, rfl⟩
      have h3 : Finset.Iio j' = Finset.Iic (S.max' hS) := by
        ext i
        rw [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, hj']
        omega
      have h4 : j' ∉ S := fun h => by
        have h5 := Fin.le_def.mp (S.le_max' j' h)
        omega
      have h5 : ¬ markTime s j' ≤ a - k * T := fun h =>
        h4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [markTime, h3, ← hsucc] at h5
      exact (not_le.mp h5).le
  rw [abs_le]
  constructor <;> linarith [hη (S.max' hS)]

/-- With positive delays smaller than half the width the weights add up to at least one. -/
theorem one_le_sum_nearWeight {s : Fin (m + 1) → ℝ} {ρ a : ℝ} (hρ : 0 < ρ)
    (hpos : ∀ i, 0 ≤ s i) (hη : ∀ i, s i ≤ ρ / 2) (hT : 0 < ∑ i, s i) (ha : 0 ≤ a)
    (ha' : a < 8 * ∑ i, s i) : 1 ≤ ∑ j, nearWeight ρ a s j := by
  obtain ⟨j, k, hk, h⟩ := exists_mark_near hpos hη hT ha ha'
  have h1 : plateau ρ ((markTime s j + (k : ℕ) * ∑ i, s i - a) ^ 2) = 1 := by
    refine plateau_eq_one hρ ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  refine le_trans (le_of_eq h1.symm) (le_trans ?_
    (Finset.single_le_sum (fun i _ => nearWeight_nonneg ρ a s i) (Finset.mem_univ j)))
  exact Finset.single_le_sum
    (f := fun k : ℕ => plateau ρ ((markTime s j + k * ∑ i, s i - a) ^ 2))
    (fun _ _ => Real.smoothTransition.nonneg _) (Finset.mem_range.mpr hk)

/-- The average squared distance is small if all marks with nonzero weight are close. -/
theorem nearMeanSq_le {ρ a r : ℝ} {c : Point} {z : MarkedPoint m}
    (h1 : 1 ≤ ∑ j, nearWeight ρ a z.2 j)
    (h : ∀ j, nearWeight ρ a z.2 j ≠ 0 → ‖z.1 j - c‖ ≤ r) : nearMeanSq ρ a c z ≤ r ^ 2 := by
  have h0 : (0 : ℝ) < ∑ j, nearWeight ρ a z.2 j := by linarith
  have h2 : ∑ j, nearWeight ρ a z.2 j * ‖z.1 j - c‖ ^ 2 ≤
      (∑ j, nearWeight ρ a z.2 j) * r ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : nearWeight ρ a z.2 j = 0
    · simp [hj]
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h j hj) 2)
        (nearWeight_nonneg _ _ _ _)
  rw [nearMeanSq, smoothInv_eq h1]
  refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr h0.le)).trans (le_of_eq ?_)
  exact inv_mul_cancel_left₀ h0.ne' _

/-- The average squared distance is large if all marks with nonzero weight are far. -/
theorem le_nearMeanSq {ρ a r : ℝ} {c : Point} {z : MarkedPoint m} (hr : 0 ≤ r)
    (h1 : 1 ≤ ∑ j, nearWeight ρ a z.2 j)
    (h : ∀ j, nearWeight ρ a z.2 j ≠ 0 → r ≤ ‖z.1 j - c‖) : r ^ 2 ≤ nearMeanSq ρ a c z := by
  have h0 : (0 : ℝ) < ∑ j, nearWeight ρ a z.2 j := by linarith
  have h2 : (∑ j, nearWeight ρ a z.2 j) * r ^ 2 ≤
      ∑ j, nearWeight ρ a z.2 j * ‖z.1 j - c‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : nearWeight ρ a z.2 j = 0
    · simp [hj]
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (h j hj) 2)
        (nearWeight_nonneg _ _ _ _)
  rw [nearMeanSq, smoothInv_eq h1]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr h0.le))
  exact (inv_mul_cancel_left₀ h0.ne' _).symm

/-- **Expansion of a cutoff by finitely many functions.** The trace of a weight cut off by
`1 - ∏ (1 - h i)` decays rapidly if the traces of its products with all nonempty products of the
functions do. -/
theorem rapidDecay_one_sub_prod {v : Fin 4 → Point}
    (B : DirichletEigenbasis (tetrahedronInterior v)) {ι : Type*} (h : ι → MarkedPoint m → ℝ)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (F : Finset ι) (w : MarkedPoint m → ℝ) (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w)
    (hS : ∀ S ⊆ F, S.Nonempty → RapidDecay (dirichletTrace B fun z => w z * ∏ i ∈ S, h i z)) :
    RapidDecay (dirichletTrace B fun z => w z * (1 - ∏ i ∈ F, (1 - h i z))) := by
  classical
  induction F using Finset.induction_on generalizing w with
  | empty =>
    simp only [Finset.prod_empty, sub_self, mul_zero]
    have h0 : (dirichletTrace B fun _ : MarkedPoint m => (0 : ℝ)) = fun _ => 0 := by
      funext k
      have h1 := dirichletTrace_sum B (∅ : Finset (Fin 0))
        (w := fun _ (_ : MarkedPoint m) => (0 : ℝ)) (by simp) (by simp) k
      simpa using h1
    rw [h0]
    exact fun N => ⟨0, .of_forall fun k => by simp⟩
  | insert a F ha ih =>
    have hP : ContDiff ℝ ∞ fun z => 1 - ∏ i ∈ F, (1 - h i z) :=
      contDiff_const.sub (contDiff_prod fun i _ => contDiff_const.sub (hh i))
    have hwa : ContDiff ℝ ∞ fun z => w z * h a z := hw.mul (hh a)
    have h1 := ih w hw hwc fun S hSF => hS S (hSF.trans (Finset.subset_insert _ _))
    have h2 := ih (fun z => w z * h a z) hwa hwc.mul_right fun S hSF _ => by
      have haS : a ∉ S := fun h' => ha (hSF h')
      have h3 := hS (insert a S) (Finset.insert_subset_insert _ hSF) (Finset.insert_nonempty _ _)
      simp only [Finset.prod_insert haS, ← mul_assoc] at h3
      exact h3
    have h3 := hS {a} (by simp) (Finset.singleton_nonempty a)
    simp only [Finset.prod_singleton] at h3
    have hs : ContDiff ℝ ∞ fun z => w z * (1 - ∏ i ∈ F, (1 - h i z)) := hw.mul hP
    have ht : ContDiff ℝ ∞ fun z => w z * h a z * (1 - ∏ i ∈ F, (1 - h i z)) := hwa.mul hP
    have hsc : HasCompactSupport fun z => w z * (1 - ∏ i ∈ F, (1 - h i z)) := hwc.mul_right
    have htc : HasCompactSupport fun z => w z * h a z * (1 - ∏ i ∈ F, (1 - h i z)) :=
      (hwc.mul_right (f' := h a)).mul_right
    have hac : HasCompactSupport fun z => w z * h a z := hwc.mul_right
    have hsum : ContDiff ℝ ∞ fun z => w z * (1 - ∏ i ∈ F, (1 - h i z)) + w z * h a z :=
      hs.add hwa
    refine rapidDecay_of_eq ((h1.add h3).add (rapidDecay_neg h2)) fun k => ?_
    have h4 := dirichletTrace_sub B hsum (hsc.add hac) ht htc k
    have h5 := dirichletTrace_sub B hsum (hsc.add hac) hwa hac k
    simp only [add_sub_cancel_right] at h5
    have h6 : (fun z => w z * (1 - ∏ i ∈ insert a F, (1 - h i z))) = fun z =>
        (w z * (1 - ∏ i ∈ F, (1 - h i z)) + w z * h a z) -
          w z * h a z * (1 - ∏ i ∈ F, (1 - h i z)) := by
      funext z
      rw [Finset.prod_insert ha]
      ring
    rw [h6, h4]
    linear_combination h5

end HearingTetrahedra.Wave.ImageEvaluation
