import HearingTetrahedra.Dirichlet.FriedrichsEnergy
import HearingTetrahedra.Dirichlet.CellPoincare
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Real.Sqrt

/-!
# Cell-average approximation of the Friedrichs inclusion

Piecewise constant cell averages give finite-rank approximants of the bounded inclusion.
The cube mean Poincaré estimate on smooth tests gives operator-norm convergence, hence compactness
of the Friedrichs inclusion on every bounded open set and of its variational resolvent.
-/

noncomputable section
namespace HearingTetrahedra.Dirichlet.CellRellich
open TetraGram MeasureTheory Set TopologicalSpace Filter
open scoped Distributions ContDiff Topology InnerProductSpace BigOperators

/-- A triple of cell indices in a cubical partition. -/
abbrev Key (m : ℕ) := Fin 3 → Fin m

/-- The common side length of the partition cells. -/
def width (R : ℝ) (m : ℕ) : ℝ := 2 * R / (m : ℝ)

/-- The left endpoint of a one-dimensional partition interval. -/
def leftEnd (R : ℝ) (m j : ℕ) : ℝ := -R + (j : ℝ) * width R m

/-- Partition endpoints before the right endpoint stay above `-R`. -/
theorem neg_le_leftEnd {R : ℝ} (hR : 0 < R) {m j : ℕ} (hm : 0 < m) :
    -R ≤ leftEnd R m j := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hw : 0 ≤ 2 * R / (m : ℝ) := div_nonneg (by linarith) hm'.le
  have h := mul_nonneg hj hw
  simp only [leftEnd, width]
  linarith

/-- Partition endpoints through index `m` stay below `R`. -/
theorem leftEnd_le {R : ℝ} (hR : 0 < R) {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    leftEnd R m j ≤ R := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
  have hmul : (j : ℝ) * (2 * R) / (m : ℝ) ≤ 2 * R := by
    rw [div_le_iff₀ hm']
    nlinarith [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ 2 * R by linarith)]
  have he : (j : ℝ) * (2 * R / (m : ℝ)) = (j : ℝ) * (2 * R) / (m : ℝ) := by ring
  simp only [leftEnd, width, he]
  linarith

/-- Partition endpoints are strictly increasing in their index. -/
theorem leftEnd_strictMono {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m) :
    StrictMono (leftEnd R m) := by
  intro a b hab
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hw : 0 < 2 * R / (m : ℝ) := div_pos (by linarith) hm'
  have h := mul_lt_mul_of_pos_right hab' hw
  simp only [leftEnd, width]
  linarith

/-- The zeroth partition endpoint is `-R`. -/
@[simp] theorem leftEnd_zero (R : ℝ) (m : ℕ) : leftEnd R m 0 = -R := by
  simp [leftEnd]

/-- The `m`-th partition endpoint is `R`. -/
theorem leftEnd_self {R : ℝ} {m : ℕ} (hm : 0 < m) : leftEnd R m m = R := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [leftEnd, width]
  field_simp
  ring

/-- Consecutive partition endpoints differ by exactly one cell width. -/
theorem leftEnd_add_one (R : ℝ) (m j : ℕ) :
    leftEnd R m (j + 1) = leftEnd R m j + width R m := by
  simp only [leftEnd, Nat.cast_add, Nat.cast_one]
  ring

/-- A closed-ball-intersected half-open cell of the cubical partition. -/
def cell (R : ℝ) (m : ℕ) (a : Key m) : Set Point :=
  Metric.closedBall 0 (3 * R) ∩ ⋂ k : Fin 3,
    (fun x : Point => x k) ⁻¹' Set.Ico (leftEnd R m (a k).val)
      (leftEnd R m ((a k).val + 1))

/-- The coordinate cube already lies inside the enclosing ball of radius `3 * R`. -/
theorem cell_eq_setOf {R : ℝ} (hR : 0 < R) (m : ℕ) (a : Key m) :
    cell R m a = {x : Point | ∀ k : Fin 3, x k ∈ Set.Ico (leftEnd R m (a k).val)
      (leftEnd R m ((a k).val + 1))} := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) (a 0).isLt
  ext x
  simp only [cell, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
    Set.mem_ofPred_eq, Set.mem_Ico]
  constructor
  · exact fun hx => hx.2
  · intro hx
    have hb (k : Fin 3) : |x k| ≤ R := abs_le.mpr
      ⟨(neg_le_leftEnd hR hm).trans (hx k).1,
        (hx k).2.le.trans (leftEnd_le hR hm (Nat.succ_le_of_lt (a k).isLt))⟩
    have hn : ‖x‖ ^ 2 ≤ 3 * R ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc
        ∑ k : Fin 3, (x k) ^ 2 ≤ ∑ _k : Fin 3, R ^ 2 := by
          apply Finset.sum_le_sum
          intro k _
          simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (x k)) hR.le).mpr (hb k)
        _ = 3 * R ^ 2 := by simp
    refine ⟨?_, hx⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg x, hR.le]

/-- Two partition cells with a common point have the same cell index. -/
theorem key_eq_of_mem {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m)
    {x : Point} {a b : Key m} (ha : x ∈ cell R m a) (hb : x ∈ cell R m b) : a = b := by
  rw [cell_eq_setOf hR] at ha hb
  funext k
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hup : leftEnd R m ((a k).val + 1) ≤ leftEnd R m (b k).val :=
      (leftEnd_strictMono hR hm).monotone (Nat.succ_le_of_lt h)
    exact (lt_irrefl (x k)) ((ha k).2.trans_le (hup.trans (hb k).1))
  · have hup : leftEnd R m ((b k).val + 1) ≤ leftEnd R m (a k).val :=
      (leftEnd_strictMono hR hm).monotone (Nat.succ_le_of_lt h)
    exact (lt_irrefl (x k)) ((hb k).2.trans_le (hup.trans (ha k).1))

/-- A point with every coordinate in `[-R,R)` belongs to a partition cell. -/
theorem exists_cell_of_mem {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m)
    {x : Point} (hx : ∀ k : Fin 3, x k ∈ Set.Ico (-R) R) : ∃ a : Key m, x ∈ cell R m a := by
  have one (k : Fin 3) : ∃ j : Fin m, x k ∈ Set.Ico (leftEnd R m j.val)
      (leftEnd R m (j.val + 1)) := by
    have hex : ∃ j : ℕ, j < m ∧ x k < leftEnd R m (j + 1) := by
      refine ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one, ?_⟩
      rw [Nat.sub_add_cancel hm, leftEnd_self hm]
      exact (hx k).2
    let j := Nat.find hex
    have hj : j < m ∧ x k < leftEnd R m (j + 1) := Nat.find_spec hex
    refine ⟨⟨j, hj.1⟩, ?_, hj.2⟩
    by_cases hj0 : j = 0
    · simpa [hj0] using (hx k).1
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hnm : n < Nat.find hex := by
        change n < j
        omega
      have hnot := Nat.find_min hex hnm
      have hle : leftEnd R m (n + 1) ≤ x k := by
        apply le_of_not_gt
        intro h
        exact hnot ⟨by omega, h⟩
      simpa [hn] using hle
  choose a ha using one
  refine ⟨a, ?_⟩
  rw [cell_eq_setOf hR]
  exact ha

/-- Every partition cell is measurable. -/
theorem cell_measurable (R : ℝ) (m : ℕ) (a : Key m) :
    MeasurableSet (cell R m a) := by
  apply measurableSet_closedBall.inter
  apply MeasurableSet.iInter
  intro k
  have h : Continuous (fun x : Point => x k) := by fun_prop
  exact h.measurable measurableSet_Ico

/-- The enclosing ball makes every cell's measure finite. -/
theorem cell_finite (R : ℝ) (m : ℕ) (a : Key m) :
    (MeasureTheory.volume : Measure Point) (cell R m a) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_closedBall_lt_top).ne

/-- A half-open partition cell agrees almost everywhere with its closed coordinate cube. -/
theorem cell_ae_eq_cube {R : ℝ} (hR : 0 < R) (m : ℕ) (a : Key m) :
    cell R m a =ᵐ[(MeasureTheory.volume : Measure Point)]
      CellPoincare.cube (fun k => leftEnd R m (a k).val) (width R m) := by
  have hpreCell : (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
      (Set.pi Set.univ (fun k : Fin 3 => Set.Ico (leftEnd R m (a k).val)
        (leftEnd R m ((a k).val + 1)))) = cell R m a := by
    ext x
    simp [cell_eq_setOf hR, Set.mem_pi]
  have hpreCube : (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
      (Set.Icc (fun k => leftEnd R m (a k).val)
        (fun k => leftEnd R m ((a k).val + 1))) =
      CellPoincare.cube (fun k => leftEnd R m (a k).val) (width R m) := by
    ext x
    simp only [CellPoincare.cube, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc,
      ← leftEnd_add_one]
    constructor
    · intro hx i
      exact ⟨hx.1 i, hx.2 i⟩
    · intro hx
      exact ⟨fun i => (hx i).1, fun i => (hx i).2⟩
  have hbase : (Set.pi Set.univ (fun k : Fin 3 => Set.Ico (leftEnd R m (a k).val)
        (leftEnd R m ((a k).val + 1)))) =ᵐ[(MeasureTheory.volume : Measure (Fin 3 → ℝ))]
      Set.Icc (fun k => leftEnd R m (a k).val)
        (fun k => leftEnd R m ((a k).val + 1)) := by
    rw [MeasureTheory.volume_pi]
    exact Measure.univ_pi_Ico_ae_eq_Icc
  have hae := (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.preimage_ae_eq hbase
  rw [hpreCell, hpreCube] at hae
  exact hae

/-- The L² indicator function of one partition cell. -/
def cellVector (R : ℝ) (m : ℕ) (a : Key m) : Ambient ℂ :=
  indicatorConstLp 2 (cell_measurable R m a) (cell_finite R m a) (1 : ℂ)

/-- The finite-dimensional span of all cell indicator functions. -/
def cellSpan (R : ℝ) (m : ℕ) : Submodule ℂ (Ambient ℂ) :=
  Submodule.span ℂ (Set.range (cellVector R m))

/-- Cell-indicator spans are finite-dimensional. -/
instance finiteCellSpan (R : ℝ) (m : ℕ) : FiniteDimensional ℂ (cellSpan R m) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- The cell-span dimension is bounded by the number of cells. -/
theorem dimension_cellSpan (R : ℝ) (m : ℕ) :
    Module.finrank ℂ (cellSpan R m) ≤ m^3 := by
  classical
  calc
    _ ≤ Fintype.card (Key m) := finrank_range_le_card (R := ℂ) (cellVector R m)
    _ = _ := by simp [Key]

/-- The explicit piecewise constant function formed from cell integrals of a smooth test. -/
def cellMeans {U : Opens Point} (R : ℝ) (m : ℕ) (f : 𝓓(U,ℂ)) : Ambient ℂ :=
  ∑ a : Key m,
    (((width R m : ℂ)^3)⁻¹ * ∫ x in cell R m a, f x ∂MeasureTheory.volume) • cellVector R m a

/-- The canonical piecewise constant representative of the cell-mean approximation. -/
def cellMeansFn {U : Opens Point} (R : ℝ) (m : ℕ) (f : 𝓓(U,ℂ)) : Point → ℂ :=
  fun x => ∑ a : Key m, ((((width R m : ℂ)^3)⁻¹ *
    ∫ y in cell R m a, f y ∂MeasureTheory.volume) *
    (cell R m a).indicator (fun _ => (1 : ℂ)) x)

/-- The explicit piecewise constant function represents the cell-mean vector almost everywhere. -/
theorem cellMeans_ae_eq {U : Opens Point} (R : ℝ) (m : ℕ) (f : 𝓓(U,ℂ)) :
    (cellMeans R m f : Point → ℂ) =ᵐ[MeasureTheory.volume] cellMeansFn R m f := by
  classical
  have h0 : (cellMeans R m f : Point → ℂ) =ᵐ[MeasureTheory.volume]
      fun x => ∑ a : Key m, (((((width R m : ℂ)^3)⁻¹ *
        ∫ y in cell R m a, f y ∂MeasureTheory.volume) • cellVector R m a) x) := by
    simpa only [cellMeans] using Lp.coeFn_fun_finsetSum (E := ℂ) (p := 2)
      (μ := (MeasureTheory.volume : Measure Point)) Finset.univ
      (fun a : Key m => (((width R m : ℂ)^3)⁻¹ *
        ∫ y in cell R m a, f y ∂MeasureTheory.volume) • cellVector R m a)
  have ha (a : Key m) : ∀ᵐ x : Point ∂MeasureTheory.volume,
      (((((width R m : ℂ)^3)⁻¹ * ∫ y in cell R m a, f y ∂MeasureTheory.volume) •
        cellVector R m a) x) =
      (((width R m : ℂ)^3)⁻¹ * ∫ y in cell R m a, f y ∂MeasureTheory.volume) *
        (cell R m a).indicator (fun _ => (1 : ℂ)) x := by
    filter_upwards [Lp.coeFn_smul (((width R m : ℂ)^3)⁻¹ *
      ∫ y in cell R m a, f y ∂MeasureTheory.volume) (cellVector R m a),
      indicatorConstLp_coeFn (p := 2) (hs := cell_measurable R m a)
        (hμs := cell_finite R m a) (c := (1 : ℂ))]
      with x hx hi
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [cellVector] at hx hi ⊢
    rw [hx, hi]
  filter_upwards [h0, Set.finite_univ.eventually_all.mpr
    (fun a _ => ha a)] with x hx hall
  rw [hx]
  apply Finset.sum_congr rfl
  intro a _
  exact hall a (Set.mem_univ a)

/-- On a cell, the canonical representative is the average over that cell. -/
theorem cellMeansFn_of_mem {U : Opens Point} {R : ℝ} (hR : 0 < R) {m : ℕ}
    (hm : 0 < m) (f : 𝓓(U,ℂ)) {x : Point} {b : Key m} (hx : x ∈ cell R m b) :
    cellMeansFn R m f x = (((width R m : ℂ)^3)⁻¹ *
      ∫ y in cell R m b, f y ∂MeasureTheory.volume) := by
  classical
  simp only [cellMeansFn]
  refine (Finset.sum_eq_single b ?_ ?_).trans ?_
  · intro a _ hab
    have hna : x ∉ cell R m a := fun hxa => hab (key_eq_of_mem hR hm hxa hx)
    simp [Set.indicator_of_notMem hna]
  · simp
  · simp [Set.indicator_of_mem hx]

/-- On a cell, its mean is the ordinary set average over the corresponding closed cube. -/
theorem cellMeansFn_of_mem_eq_average {U : Opens Point} {R : ℝ} (hR : 0 < R) {m : ℕ}
    (hm : 0 < m) (f : 𝓓(U,ℂ)) {x : Point} {b : Key m} (hx : x ∈ cell R m b) :
    cellMeansFn R m f x = ⨍ y in CellPoincare.cube
      (fun k => leftEnd R m (b k).val) (width R m), f y ∂MeasureTheory.volume := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hw : 0 < width R m := by unfold width; positivity
  rw [cellMeansFn_of_mem hR hm f hx, setAverage_eq,
    CellPoincare.realVolume_cube (fun k => leftEnd R m (b k).val) hw.le,
    ← setIntegral_congr_set (cell_ae_eq_cube hR m b)]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]

/-- The cell error integral equals the closed-cube mean-square oscillation. -/
theorem integral_cell_error_eq_cube {U : Opens Point} {R : ℝ} (hR : 0 < R) {m : ℕ}
    (hm : 0 < m) (f : 𝓓(U,ℂ)) (b : Key m) :
    (∫ x in cell R m b, ‖f x - cellMeansFn R m f x‖ ^ 2 ∂MeasureTheory.volume) =
      ∫ x in CellPoincare.cube (fun k => leftEnd R m (b k).val) (width R m),
        ‖f x - ⨍ y in CellPoincare.cube
          (fun k => leftEnd R m (b k).val) (width R m), f y ∂MeasureTheory.volume‖ ^ 2
        ∂MeasureTheory.volume := by
  calc
    (∫ x in cell R m b, ‖f x - cellMeansFn R m f x‖ ^ 2 ∂MeasureTheory.volume) =
        ∫ x in cell R m b, ‖f x - ⨍ y in CellPoincare.cube
          (fun k => leftEnd R m (b k).val) (width R m), f y ∂MeasureTheory.volume‖ ^ 2
          ∂MeasureTheory.volume := by
      apply integral_congr_ae
      filter_upwards [self_mem_ae_restrict (cell_measurable R m b)] with x hx
      rw [cellMeansFn_of_mem_eq_average hR hm f hx]
    _ = _ := setIntegral_congr_set (cell_ae_eq_cube hR m b)

/-- The cell and closed-cube energy integrals coincide. -/
theorem integral_cell_energy_eq_cube {U : Opens Point} {R : ℝ} (hR : 0 < R) (m : ℕ)
    (f : 𝓓(U,ℂ)) (b : Key m) :
    (∫ x in cell R m b, ‖smoothGradient U f x‖ ^ 2 ∂MeasureTheory.volume) =
      ∫ x in CellPoincare.cube (fun k => leftEnd R m (b k).val) (width R m),
        ‖smoothGradient U f x‖ ^ 2 ∂MeasureTheory.volume :=
  setIntegral_congr_set (cell_ae_eq_cube hR m b)

/-- The canonical cell-mean representative vanishes outside every partition cell. -/
theorem cellMeansFn_eq_zero {U : Opens Point} (R : ℝ) (m : ℕ) (f : 𝓓(U,ℂ))
    {x : Point} (hx : ∀ a : Key m, x ∉ cell R m a) : cellMeansFn R m f x = 0 := by
  classical
  simp [cellMeansFn, Set.indicator_of_notMem (hx _)]

/-- The canonical representative of the difference between a test and its cell means. -/
theorem testLp_sub_cellMeans_ae {U : Opens Point} (R : ℝ) (m : ℕ) (f : 𝓓(U,ℂ)) :
    ((testLp U f - cellMeans R m f : Ambient ℂ) : Point → ℂ) =ᵐ[MeasureTheory.volume]
      fun x => f x - cellMeansFn R m f x := by
  have ht : (testLp U f : Point → ℂ) =ᵐ[MeasureTheory.volume] (f : Point → ℂ) :=
    MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)
  filter_upwards [Lp.coeFn_sub (testLp U f) (cellMeans R m f), ht,
    cellMeans_ae_eq R m f] with x hx ht' hc
  rw [hx]
  change (testLp U f : Point → ℂ) x - (cellMeans R m f : Point → ℂ) x = _
  rw [ht', hc]

/-- The gradient representative agrees with the packaged smooth gradient almost everywhere. -/
theorem testEnergy_ae {U : Opens Point} (f : 𝓓(U,ℂ)) :
    (testEnergy U f : Point → Jet) =ᵐ[MeasureTheory.volume] (smoothGradient U f : Point → Jet) :=
  MemLp.coeFn_toLp ((smoothGradient U f).continuous.memLp_of_hasCompactSupport
    (smoothGradient U f).hasCompactSupport)

/-- A real-linear differential has norm at most the Euclidean norm of its coordinate samples. -/
theorem norm_le_samples (d : Point →L[ℝ] ℂ) : ‖d‖ ≤ ‖samples d‖ := by
  refine d.opNorm_le_bound (norm_nonneg _) ?_
  intro x
  have he : d x = ∑ i, (frame.repr x i) • d (frame i) := by
    conv_lhs => rw [← frame.sum_repr x, map_sum]
    simp
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => |frame.repr x i|) (fun i => ‖samples d i‖)
  calc
    ‖d x‖ = ‖∑ i, (frame.repr x i) • d (frame i)‖ := by rw [he]
    _ ≤ ∑ i, ‖(frame.repr x i) • d (frame i)‖ := norm_sum_le _ _
    _ = ∑ i, |frame.repr x i| * ‖samples d i‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      rfl
    _ ≤ ‖samples d‖ * ‖x‖ := by
      simpa [EuclideanSpace.norm_eq, frame, Real.norm_eq_abs, mul_comm] using hcs

/-- The Fréchet derivative is bounded by the packaged smooth gradient pointwise. -/
theorem norm_fderiv_le_smoothGradient {U : Opens Point} (f : 𝓓(U,ℂ)) (x : Point) :
    ‖fderiv ℝ f x‖ ≤ ‖smoothGradient U f x‖ := by
  rw [smoothGradient_apply]
  exact norm_le_samples _

/-- On compact sets, the squared Fréchet-derivative integral is bounded by the packaged one. -/
theorem integralOn_fderiv_sq_le_smoothGradient {U : Opens Point} (f : 𝓓(U,ℂ))
    {s : Set Point} (hs : IsCompact s) :
    (∫ x in s, ‖fderiv ℝ f x‖ ^ 2 ∂MeasureTheory.volume) ≤
      ∫ x in s, ‖smoothGradient U f x‖ ^ 2 ∂MeasureTheory.volume := by
  have hfc : Continuous (fun x => ‖fderiv ℝ f x‖ ^ 2) :=
    (f.contDiff.continuous_fderiv (by simp)).norm.pow 2
  have hgc : Continuous (fun x => ‖smoothGradient U f x‖ ^ 2) :=
    (smoothGradient U f).continuous.norm.pow 2
  apply setIntegral_mono_on (hfc.continuousOn.integrableOn_compact hs)
    (hgc.continuousOn.integrableOn_compact hs) hs.measurableSet
  intro x _
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_smoothGradient f x) 2

/-- Every explicit cell-mean approximation lies in the cell span. -/
theorem cellMeans_mem {U : Opens Point} (R : ℝ) (m : ℕ) (f : 𝓓(U,ℂ)) :
    cellMeans R m f ∈ cellSpan R m := by
  classical
  apply Submodule.sum_mem
  intro a _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨a,rfl⟩

/-- A point of the open enclosing ball belongs to one of the partition cells. -/
theorem exists_cell_of_mem_ball {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m)
    {x : Point} (hx : x ∈ Metric.ball 0 R) : ∃ a : Key m, x ∈ cell R m a := by
  apply exists_cell_of_mem hR hm
  intro k
  have hx' : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hk : |x k| < R := by
    calc
      |x k| = ‖x k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := PiLp.norm_apply_le x k
      _ < R := hx'
  exact ⟨(abs_lt.mp hk).1.le, (abs_lt.mp hk).2⟩

/-- Integration over the whole space splits over the finite cell partition when the integrand
vanishes outside their union. -/
theorem integral_eq_sum_cells {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m)
    (g : Point → ℝ) (hg : Integrable g MeasureTheory.volume)
    (hz : ∀ᵐ x : Point ∂MeasureTheory.volume,
      x ∉ (⋃ a : Key m, cell R m a) → g x = 0) :
    (∫ x, g x ∂MeasureTheory.volume) =
      ∑ a : Key m, ∫ x in cell R m a, g x ∂MeasureTheory.volume := by
  have hd : Pairwise (fun a b : Key m => Disjoint (cell R m a) (cell R m b)) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro x ha hb
    exact hab (key_eq_of_mem hR hm ha hb)
  calc
    (∫ x, g x ∂MeasureTheory.volume) =
        ∫ x in (⋃ a : Key m, cell R m a), g x ∂MeasureTheory.volume :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero hz).symm
    _ = ∫ x, g x ∂(∑ a : Key m, MeasureTheory.volume.restrict (cell R m a)) := by
      rw [Measure.restrict_iUnion hd (cell_measurable R m), Measure.sum_fintype]
    _ = ∑ a : Key m, ∫ x in cell R m a, g x ∂MeasureTheory.volume :=
      integral_finsetSum_measure (fun _ _ => hg.integrableOn)

/-- The integral over the union of the cells is the sum of the cell integrals. -/
theorem integral_union_eq_sum_cells {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m)
    (g : Point → ℝ) (hg : Integrable g MeasureTheory.volume) :
    (∫ x in (⋃ a : Key m, cell R m a), g x ∂MeasureTheory.volume) =
      ∑ a : Key m, ∫ x in cell R m a, g x ∂MeasureTheory.volume := by
  have hd : Pairwise (fun a b : Key m => Disjoint (cell R m a) (cell R m b)) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro x ha hb
    exact hab (key_eq_of_mem hR hm ha hb)
  calc
    (∫ x in (⋃ a : Key m, cell R m a), g x ∂MeasureTheory.volume) =
        ∫ x, g x ∂(∑ a : Key m, MeasureTheory.volume.restrict (cell R m a)) := by
      rw [Measure.restrict_iUnion hd (cell_measurable R m), Measure.sum_fintype]
    _ = ∑ a : Key m, ∫ x in cell R m a, g x ∂MeasureTheory.volume :=
      integral_finsetSum_measure (fun _ _ => hg.integrableOn)

/-- The test-minus-cell-means representative vanishes almost everywhere outside the cells. -/
theorem test_error_eq_zero_ae {U : Opens Point} {R : ℝ} (hR : 0 < R) {m : ℕ}
    (hm : 0 < m) (hU : (U : Set Point) ⊆ Metric.closedBall 0 R) (f : 𝓓(U,ℂ)) :
    ∀ᵐ x : Point ∂MeasureTheory.volume, x ∉ (⋃ a : Key m, cell R m a) →
      f x - cellMeansFn R m f x = 0 := by
  have hsub : {x : Point | x ∉ (⋃ a : Key m, cell R m a) ∧ f x ≠ 0} ⊆
      Metric.sphere 0 R := by
    intro x hx
    have hxU : x ∈ U := f.tsupport_subset (subset_tsupport _ hx.2)
    have hxball : x ∉ Metric.ball 0 R := by
      intro h
      obtain ⟨a, ha⟩ := exists_cell_of_mem_ball hR hm h
      exact hx.1 (Set.mem_iUnion.mpr ⟨a, ha⟩)
    rw [← Metric.closedBall_sdiff_ball]
    exact ⟨hU hxU, hxball⟩
  have hnull : (MeasureTheory.volume : Measure Point)
      {x : Point | x ∉ (⋃ a : Key m, cell R m a) ∧ f x ≠ 0} = 0 :=
    measure_mono_null hsub (Measure.addHaar_sphere
      (μ := (MeasureTheory.volume : Measure Point)) (0 : Point) R)
  have hf : ∀ᵐ x : Point ∂MeasureTheory.volume,
      x ∉ (⋃ a : Key m, cell R m a) → f x = 0 := by
    rw [ae_iff]
    simpa only [Set.mem_ofPred_eq, Classical.not_imp, not_not] using hnull
  filter_upwards [hf] with x hx hxout
  have ha : ∀ a : Key m, x ∉ cell R m a := by
    intro a ha
    exact hxout (Set.mem_iUnion.mpr ⟨a, ha⟩)
  rw [hx hxout, cellMeansFn_eq_zero R m f ha, sub_zero]

/-- The squared norm of an ambient L² vector is the integral of its pointwise squared norm. -/
theorem norm_sq_eq_integral {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (v : Ambient V) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂MeasureTheory.volume := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, MeasureTheory.L2.inner_def,
    ← integral_re (L2.integrable_inner v v)]
  apply integral_congr_ae
  filter_upwards [] with x
  exact inner_self_eq_norm_sq _

/-- Pointwise squared norms of ambient L² vectors are integrable. -/
theorem integrable_norm_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (v : Ambient V) : Integrable (fun x => ‖v x‖ ^ 2) MeasureTheory.volume :=
  (Lp.memLp v).integrable_norm_pow (by norm_num : 2 ≠ 0)

/-- The squared L² error is the sum of its cell contributions. -/
theorem integral_test_error_sq_eq_sum {U : Opens Point} {R : ℝ} (hR : 0 < R) {m : ℕ}
    (hm : 0 < m) (hU : (U : Set Point) ⊆ Metric.closedBall 0 R) (f : 𝓓(U,ℂ)) :
    (∫ x, ‖((testLp U f - cellMeans R m f : Ambient ℂ) : Point → ℂ) x‖ ^ 2
        ∂MeasureTheory.volume) =
      ∑ b : Key m, ∫ x in cell R m b, ‖f x - cellMeansFn R m f x‖ ^ 2
        ∂MeasureTheory.volume := by
  have hz : ∀ᵐ x : Point ∂MeasureTheory.volume, x ∉ (⋃ a : Key m, cell R m a) →
      ‖((testLp U f - cellMeans R m f : Ambient ℂ) : Point → ℂ) x‖ ^ 2 = 0 := by
    filter_upwards [testLp_sub_cellMeans_ae R m f, test_error_eq_zero_ae hR hm hU f]
      with x hx he hxout
    rw [hx, he hxout]
    simp
  rw [integral_eq_sum_cells hR hm _ (integrable_norm_sq _) hz]
  apply Finset.sum_congr rfl
  intro b _
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (testLp_sub_cellMeans_ae R m f)] with x hx
  rw [hx]

/-- The sum of the cell energy integrals is bounded by the total energy integral. -/
theorem sum_cell_energy_sq_le {U : Opens Point} {R : ℝ} (hR : 0 < R) {m : ℕ}
    (hm : 0 < m) (f : 𝓓(U,ℂ)) :
    (∑ b : Key m, ∫ x in cell R m b, ‖(testEnergy U f : Point → Jet) x‖ ^ 2
        ∂MeasureTheory.volume) ≤
      ∫ x, ‖(testEnergy U f : Point → Jet) x‖ ^ 2 ∂MeasureTheory.volume := by
  rw [← integral_union_eq_sum_cells hR hm _ (integrable_norm_sq _)]
  exact setIntegral_le_integral (integrable_norm_sq _)
    (Filter.Eventually.of_forall fun x => sq_nonneg _)

/-- The side-length factor in the cell-average approximation error. -/
def cellConstant (R : ℝ) (m : ℕ) : ℝ := 3 * (2 * R) / (m : ℝ)

/-- The approximation constant is three cell widths. -/
theorem cellConstant_eq_three_width (R : ℝ) (m : ℕ) :
    cellConstant R m = 3 * width R m := by
  unfold cellConstant width
  ring

/-- The exact cellwise square-integral estimate needed for Rellich compactness. -/
def CellAverageEstimate (U : Opens Point) (R : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ f : 𝓓(U,ℂ), ∀ b : Key m,
    (∫ x in cell R m b, ‖f x - cellMeansFn R m f x‖ ^ 2 ∂MeasureTheory.volume) ≤
      (cellConstant R m)^2 *
        ∫ x in cell R m b, ‖(testEnergy U f : Point → Jet) x‖ ^ 2 ∂MeasureTheory.volume

/-- Only integrals and norms of an explicitly given smooth test and its gradient. -/
def TestCellEstimate (U : Opens Point) (R : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ f : 𝓓(U,ℂ),
    ‖testLp U f - cellMeans R m f‖ ≤ cellConstant R m * ‖testEnergy U f‖

/-- The cellwise estimate written directly in terms of the packaged smooth gradient. -/
def SmoothCellAverageEstimate (U : Opens Point) (R : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ f : 𝓓(U,ℂ), ∀ b : Key m,
    (∫ x in cell R m b, ‖f x - cellMeansFn R m f x‖ ^ 2 ∂MeasureTheory.volume) ≤
      (cellConstant R m)^2 *
        ∫ x in cell R m b, ‖smoothGradient U f x‖ ^ 2 ∂MeasureTheory.volume

/-- The cube Poincaré inequality gives the smooth cell-average estimate at every positive scale. -/
theorem smoothCellAverageEstimate {U : Opens Point} {R : ℝ} (hR : 0 < R) :
    SmoothCellAverageEstimate U R := by
  intro m hm f b
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hw : 0 < width R m := by unfold width; positivity
  rw [integral_cell_error_eq_cube hR hm f b, cellConstant_eq_three_width]
  calc
    (∫ x in CellPoincare.cube (fun k => leftEnd R m (b k).val) (width R m),
        ‖f x - ⨍ y in CellPoincare.cube
          (fun k => leftEnd R m (b k).val) (width R m), f y ∂MeasureTheory.volume‖ ^ 2
        ∂MeasureTheory.volume) ≤
        9 * (width R m) ^ 2 *
          ∫ x in CellPoincare.cube (fun k => leftEnd R m (b k).val) (width R m),
            ‖fderiv ℝ f x‖ ^ 2 ∂MeasureTheory.volume :=
      CellPoincare.integral_cube_sub_setAverage_sq_le _ hw (f.contDiff.of_le (by simp))
    _ ≤ 9 * (width R m) ^ 2 *
        ∫ x in CellPoincare.cube (fun k => leftEnd R m (b k).val) (width R m),
          ‖smoothGradient U f x‖ ^ 2 ∂MeasureTheory.volume := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact integralOn_fderiv_sq_le_smoothGradient f (CellPoincare.isCompact_cube _ _)
    _ = (3 * width R m) ^ 2 *
        ∫ x in cell R m b, ‖smoothGradient U f x‖ ^ 2 ∂MeasureTheory.volume := by
      rw [← integral_cell_energy_eq_cube hR m f b]
      ring

/-- The smooth-gradient and closed-range formulations of the cell estimate coincide. -/
theorem cellAverageEstimate_of_smooth {U : Opens Point} (R : ℝ)
    (he : SmoothCellAverageEstimate U R) : CellAverageEstimate U R := by
  intro m hm f b
  have hg : (∫ x in cell R m b, ‖(testEnergy U f : Point → Jet) x‖ ^ 2
        ∂MeasureTheory.volume) =
      ∫ x in cell R m b, ‖smoothGradient U f x‖ ^ 2 ∂MeasureTheory.volume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (testEnergy_ae f)] with x hx
    rw [hx]
  rw [hg]
  exact he m hm f b

/-- Cellwise square-integral estimates assemble into the global test-cell estimate. -/
theorem testCellEstimate_of_cellAverageEstimate {U : Opens Point} {R : ℝ} (hR : 0 < R)
    (hU : (U : Set Point) ⊆ Metric.closedBall 0 R) (he : CellAverageEstimate U R) :
    TestCellEstimate U R := by
  intro m hm f
  have hC : 0 ≤ cellConstant R m := by unfold cellConstant; positivity
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)),
    norm_sq_eq_integral, integral_test_error_sq_eq_sum hR hm hU f]
  calc
    (∑ b : Key m, ∫ x in cell R m b, ‖f x - cellMeansFn R m f x‖ ^ 2
        ∂MeasureTheory.volume) ≤
        ∑ b : Key m, (cellConstant R m)^2 *
          ∫ x in cell R m b, ‖(testEnergy U f : Point → Jet) x‖ ^ 2
            ∂MeasureTheory.volume := by
      apply Finset.sum_le_sum
      intro b _
      exact he m hm f b
    _ = (cellConstant R m)^2 *
        ∑ b : Key m, ∫ x in cell R m b, ‖(testEnergy U f : Point → Jet) x‖ ^ 2
          ∂MeasureTheory.volume := by rw [Finset.mul_sum]
    _ ≤ (cellConstant R m)^2 *
        ∫ x, ‖(testEnergy U f : Point → Jet) x‖ ^ 2 ∂MeasureTheory.volume :=
      mul_le_mul_of_nonneg_left (sum_cell_energy_sq_le hR hm f) (sq_nonneg _)
    _ = (cellConstant R m * ‖testEnergy U f‖)^2 := by
      change _ = (cellConstant R m * ‖(testEnergy U f : Ambient Jet)‖)^2
      rw [mul_pow, norm_sq_eq_integral (testEnergy U f : Ambient Jet)]

/-- Smooth compactly supported tests satisfy the cell-average approximation on every bounded
open set enclosed by the chosen ball. -/
theorem testCellEstimate {U : Opens Point} {R : ℝ} (hR : 0 < R)
    (hU : (U : Set Point) ⊆ Metric.closedBall 0 R) : TestCellEstimate U R :=
  testCellEstimate_of_cellAverageEstimate hR hU
    (cellAverageEstimate_of_smooth R (smoothCellAverageEstimate hR))

/-- The physical Hilbert space, named as a submodule for projection formulas. -/
abbrev physSpace (U : Opens Point) := (testLp (V := ℂ) U).range.topologicalClosure

/-- Project the physical representative of an energy vector onto the cell span. -/
def readCells (U : Opens Point) (R : ℝ) (m : ℕ) :
    Energy U →L[ℂ] cellSpan R m :=
  (cellSpan R m).orthogonalProjectionOnto.comp ((physSpace U).subtypeL.comp (inclusion U))

/-- Project a cell-span vector back into the physical Hilbert space. -/
def returnCells (U : Opens Point) (R : ℝ) (m : ℕ) :
    cellSpan R m →L[ℂ] Physical U :=
  (physSpace U).orthogonalProjectionOnto.comp (cellSpan R m).subtypeL

/-- The finite-rank approximation obtained by the two orthogonal projections. -/
def approximant (U : Opens Point) (R : ℝ) (m : ℕ) : Energy U →L[ℂ] Physical U :=
  (returnCells U R m).comp (readCells U R m)

/-- Each cell approximant is compact because its intermediate cell space is finite-dimensional. -/
theorem approximant_compact (U : Opens Point) (R : ℝ) (m : ℕ) :
    IsCompactOperator (approximant U R m) :=
  (isCompactOperator_of_locallyCompactSpace_dom (readCells U R m)).clm_comp
    (returnCells U R m)

/-- Orthogonal projection into the physical space does not increase approximation error. -/
private theorem boundary_project (U : Opens Point) (v : Physical U) (w : Ambient ℂ) :
    ‖v - (physSpace U).orthogonalProjectionOnto w‖ ≤ ‖(v : Ambient ℂ) - w‖ := by
  calc
    _ = ‖(physSpace U).orthogonalProjectionOnto ((v : Ambient ℂ) - w)‖ := by
      rw [map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    _ ≤ _ := (physSpace U).norm_orthogonalProjectionOnto_apply_le _

/-- Orthogonal projection onto the cell span is at least as accurate as explicit cell means. -/
private theorem best_cell_bound {U : Opens Point} (R : ℝ) (m : ℕ) (f : 𝓓(U,ℂ)) :
    ‖testLp U f - (cellSpan R m).starProjection (testLp U f)‖ ≤
       ‖testLp U f - cellMeans R m f‖ := by
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩
    (⟨cellMeans R m f,cellMeans_mem R m f⟩ : cellSpan R m)

/-- A cell estimate on smooth tests gives the same operator-norm error bound on energy space. -/
theorem norm_error {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    {R : ℝ} (hR : 0 < R) (he : TestCellEstimate U R) {m : ℕ} (hm : 0 < m) :
    ‖inclusion U - approximant U R m‖ ≤ cellConstant R m := by
  have hC : 0 ≤ cellConstant R m := by unfold cellConstant; positivity
  apply (inclusion U - approximant U R m).opNorm_le_bound hC
  intro x
  have hclosed : IsClosed {x : Energy U |
      ‖inclusion U x - approximant U R m x‖ ≤ cellConstant R m * ‖x‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine DenseRange.induction_on (dense_toClosedRange (gradientLp U))
    (p := fun x : Energy U => ‖inclusion U x - approximant U R m x‖ ≤
      cellConstant R m * ‖x‖)
    x hclosed ?_
  intro f
  change ‖inclusion U (testEnergy U f) - (physSpace U).orthogonalProjectionOnto
    ((cellSpan R m).starProjection ((inclusion U (testEnergy U f)) : Ambient ℂ))‖ ≤ _
  rw [inclusion_on_test hU]
  exact (boundary_project U (testValue U f) _).trans
    ((best_cell_bound R m f).trans (he m hm f))

/-- Cell estimates at every sufficiently fine partition imply compactness of the inclusion. -/
theorem compact_of_test_cells {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    {R : ℝ} (hR : 0 < R) (he : TestCellEstimate U R) :
    IsCompactOperator (inclusion U) := by
  apply isCompactOperator_of_tendsto (F := approximant U R) (l := atTop)
    (hF := Filter.Eventually.of_forall (approximant_compact U R))
  with_reducible_and_instances change (Tendsto (approximant U R) atTop
    (@nhds (Energy U →L[ℂ] Physical U)
      (ContinuousLinearMap.uniformSpace (E := Energy U) (F := Physical U)
        (σ := RingHom.id ℂ)).toTopologicalSpace (inclusion U)))
  refine (Metric.tendsto_atTop (β := ℕ) (u := approximant U R) (a := inclusion U)).mpr ?_
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (3 * (2*R) / ε)
  refine ⟨max N 1, ?_⟩
  intro m hm
  have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hm)
  have hn : (N : ℝ) ≤ m := by exact_mod_cast (le_max_left N 1).trans hm
  have hd := (div_lt_iff₀ hε).mp (hN.trans_le hn)
  with_unfolding_all rw [dist_comm, dist_eq_norm (inclusion U) (approximant U R m)]
  exact (norm_error hU hR he hm0).trans_lt
    ((div_lt_iff₀ (by exact_mod_cast hm0 : (0:ℝ) < m)).mpr (by simpa [mul_comm] using hd))

/-- A bounded-open inclusion is compact when the cell estimate holds on every enclosing ball. -/
theorem inclusion_compact_of_cell_estimates {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point))
    (estimate : ∀ R : ℝ, 0 < R → (U : Set Point) ⊆ Metric.closedBall 0 R →
      TestCellEstimate U R) : IsCompactOperator (inclusion U) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Point)).mp hU
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact compact_of_test_cells hU hR (estimate R hR
    (hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))))

/-- The Friedrichs energy inclusion is compact on every bounded open set. -/
theorem inclusion_compact {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point)) :
    IsCompactOperator (inclusion U) :=
  inclusion_compact_of_cell_estimates hU (fun _ hR hsub => testCellEstimate hR hsub)

/-- The variational resolvent is compact on every bounded open set. -/
theorem resolvent_compact {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point)) :
    IsCompactOperator (resolvent U) :=
  resolvent_compact_of_inclusion (inclusion_compact hU)

end HearingTetrahedra.Dirichlet.CellRellich
