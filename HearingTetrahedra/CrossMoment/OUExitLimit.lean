import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Dyadic survival and exit localization for continuous wedge paths

Time is normalized to `[0,1]`; a physical interval `[0,T]` is pulled back by
`s ↦ T*s`. All grids include both endpoints. No stopping-time convergence or
Markov property is used. The exceptional-line statement integrates over the
starting point, not over paths from an arbitrarily specified point.
-/
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
namespace HearingTetrahedra.CrossMoment.OUExitLimit

/-- Normalized physical grid sample, valid for `i ≤ 2^n`. -/
def node (n i : ℕ) : ℝ := (i : ℝ) / ((2^n : ℕ) : ℝ)

/-- Mesh width. -/
def width (n : ℕ) : ℝ := 1 / ((2^n : ℕ) : ℝ)

private theorem level_le_pow (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have h : 0 < (2:ℕ)^n := by positivity
    omega

theorem width_lt_eventually {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, ∀ n ≥ N, width n < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn => ?_⟩
  have hD : 0 < ((2^n : ℕ) : ℝ) := by positivity
  have hND : (N:ℝ) ≤ ((2^n : ℕ) : ℝ) := by exact_mod_cast hn.trans (level_le_pow n)
  have h := (div_lt_iff₀ hδ).mp (hN.trans_le hND)
  exact (div_lt_iff₀ hD).mpr (by simpa [mul_comm] using h)

theorem node_mem (n i : ℕ) (hi : i ≤ 2^n) : node n i ∈ Icc (0:ℝ) 1 := by
  have hD : 0 < ((2^n : ℕ) : ℝ) := by positivity
  refine ⟨div_nonneg (Nat.cast_nonneg _) hD.le, (div_le_iff₀ hD).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast hi

/-- The left dyadic sample is within one mesh, even at either endpoint. -/
theorem node_approx (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ i ≤ 2^n, node n i ≤ t ∧ t - node n i < width n := by
  let D : ℕ := 2^n
  let i : ℕ := ⌊t * (D:ℝ)⌋₊
  have hd : 0 < (D:ℝ) := by dsimp [D]; positivity
  have hf : (i:ℝ) ≤ t*(D:ℝ) := Nat.floor_le (mul_nonneg ht.1 hd.le)
  have hg : t*(D:ℝ) < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hc : (i:ℝ) ≤ (D:ℝ) := hf.trans (by simpa using mul_le_mul_of_nonneg_right ht.2 hd.le)
  have hi : i ≤ D := by exact_mod_cast hc
  refine ⟨i, hi, (div_le_iff₀ hd).mpr hf, ?_⟩
  change t - (i:ℝ)/(D:ℝ) < 1/(D:ℝ)
  have hx := (lt_div_iff₀ hd).mpr hg
  rw [add_div] at hx
  linarith

/-- A crossing is detected on *every* sufficiently fine grid. -/
theorem detects_negative {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h : f t < 0) :
    ∃ N, ∀ n ≥ N, ∃ i ≤ 2^n, f (node n i) < 0 := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp (hf t ht) (-(f t)) (neg_pos.mpr h)
  obtain ⟨N, hN⟩ := width_lt_eventually hδ
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨i, hi, hleft, hdist⟩ := node_approx n ht
  have hnear : dist (node n i) t < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleft)]
    linarith [hN n hn]
  have he := hcont (node_mem n i hi) hnear
  rw [Real.dist_eq] at he
  refine ⟨i, hi, ?_⟩
  linarith [le_abs_self (f (node n i) - f t)]

/-- Positive face gate at every sampled time. -/
def GridSurvives {ι : Type*} (F : ι → ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ i j, j ≤ 2^n → 0 < F i (node n j)

/-- Strict survival on the entire time interval. -/
def Survives {ι : Type*} (F : ι → ℝ → ℝ) : Prop :=
  ∀ i t, t ∈ Icc (0:ℝ) 1 → 0 < F i t

/-- For finitely many continuous gates, strict survival means positive clearance. -/
theorem survives_iff_clearance {ι : Type*} [Fintype ι] (F : ι → ℝ → ℝ)
    (hF : ∀ i, ContinuousOn (F i) (Icc 0 1)) :
    Survives F ↔ ∃ ε > (0:ℝ), ∀ i t, t ∈ Icc (0:ℝ) 1 → ε ≤ F i t := by
  constructor
  · intro h
    classical
    have aux (s : Finset ι) : ∃ ε > (0:ℝ), ∀ i ∈ s, ∀ t ∈ Icc (0:ℝ) 1, ε ≤ F i t := by
      induction s using Finset.induction_on with
      | empty => exact ⟨1, by norm_num, by simp⟩
      | @insert i s _ ih =>
        obtain ⟨ε,hε,he⟩ := ih
        obtain ⟨u,hu,hu'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) (hF i)
        refine ⟨min ε (F i u), lt_min_iff.mpr ⟨hε,h i u hu⟩, ?_⟩
        intro j hj t ht
        rcases Finset.mem_insert.mp hj with e | hj
        · subst j; exact (min_le_right _ _).trans ((isMinOn_iff.mp hu') t ht)
        · exact (min_le_left _ _).trans (he j hj t ht)
    obtain ⟨ε,hε,he⟩ := aux Finset.univ
    exact ⟨ε,hε,fun i => he i (Finset.mem_univ _)⟩
  · rintro ⟨ε,hε,he⟩ i t ht
    exact hε.trans_le (he i t ht)

/-- Each supporting-line tangency excludes only one affine line of starting points. -/
theorem ae_avoid_line (a b c : ℝ) (hn : a ≠ 0 ∨ b ≠ 0) :
    ∀ᵐ y : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), a*y.1 + b*y.2 ≠ c := by
  have hm : MeasurableSet {y : ℝ × ℝ | a*y.1+b*y.2 ≠ c} :=
    (isClosed_eq (by fun_prop : Continuous (fun y : ℝ × ℝ => a*y.1+b*y.2))
      (continuous_const : Continuous (fun _ : ℝ × ℝ => c))).measurableSet.compl
  apply (ae_prod_iff_ae_ae hm).2
  by_cases hb : b = 0
  · have ha : a ≠ 0 := hn.resolve_right (not_not.mpr hb)
    filter_upwards [(volume : Measure ℝ).ae_ne (c/a)] with x hx
    exact Filter.Eventually.of_forall fun z eq => hx ((eq_div_iff ha).2 (by simpa [hb,mul_comm] using eq))
  · refine Filter.Eventually.of_forall fun x => ?_
    filter_upwards [(volume : Measure ℝ).ae_ne ((c-a*x)/b)] with z hz
    intro eq
    apply hz
    apply (eq_div_iff hb).2
    rw [mul_comm]
    linarith

/-- Relative to a fixed continuous innovation path, almost every start has
strict dyadic survival eventually identical to strict continuous survival.
For OU first multiply each face by the positive time dilation, so its start
coefficient is independent of time. Countably many faces are allowed. -/
theorem ae_grid_survival {ι : Type*} [Countable ι] (a b : ι → ℝ)
    (w : ι → ℝ → ℝ) (hn : ∀ i, a i ≠ 0 ∨ b i ≠ 0)
    (hw : ∀ i, ContinuousOn (w i) (Icc 0 1)) :
    ∀ᵐ y : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), ∀ᶠ n : ℕ in atTop,
      GridSurvives (fun i t => a i*y.1+b i*y.2+w i t) n ↔
        Survives (fun i t => a i*y.1+b i*y.2+w i t) := by
  classical
  have hm (i : ι) := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) (hw i)
  choose u hu hmin using hm
  have hall : ∀ᵐ y : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
      ∀ i, a i*y.1+b i*y.2 ≠ -(w i (u i)) :=
    ae_all_iff.mpr (fun i => ae_avoid_line _ _ _ (hn i))
  filter_upwards [hall] with y hy
  let F : ι → ℝ → ℝ := fun i t => a i*y.1+b i*y.2+w i t
  change ∀ᶠ n : ℕ in atTop, GridSurvives F n ↔ Survives F
  by_cases hs : Survives F
  · exact Filter.Eventually.of_forall fun n => ⟨fun _ => hs, fun _ i j hj => hs i _ (node_mem n j hj)⟩
  · have hn' : ¬ (∀ i t, t ∈ Icc (0:ℝ) 1 → 0 < F i t) := hs
    push Not at hn'
    obtain ⟨i,t,ht,hlt⟩ := hn'
    have hm' := (isMinOn_iff.mp (hmin i)) t ht
    have hstrict : F i (u i) < 0 := by
      change a i*y.1+b i*y.2+w i t ≤ 0 at hlt
      change a i*y.1+b i*y.2+w i (u i) < 0
      have hne := hy i
      rcases lt_or_gt_of_ne hne with e | e <;> linarith
    have hci : ContinuousOn (F i) (Icc 0 1) := continuousOn_const.add (hw i)
    obtain ⟨N,hN⟩ := detects_negative hci (hu i) hstrict
    apply eventually_atTop.2
    refine ⟨N,fun n hge => ?_⟩
    obtain ⟨j,hj,he⟩ := hN n hge
    exact iff_of_false (fun g => (not_lt_of_ge (g i j hj).le) he) hs

end HearingTetrahedra.CrossMoment.OUExitLimit
