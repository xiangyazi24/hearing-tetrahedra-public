import HearingTetrahedra.CrossMoment.OUExitLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Measurable mesh survival and exchange of the start/path null sets

Only dyadic evaluations need be measurable. Continuity need only hold for
almost every innovation path. Thus a null set of noncontinuous paths does
not affect the measurability of the survival event on the product.
-/
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology
namespace HearingTetrahedra.CrossMoment.OUExitLimit

/-- A positive rational clearance, tested on every dyadic grid. -/
def MeshClear {ι : Type*} (F : ι → ℝ → ℝ) : Prop :=
  ∃ k : ℕ, ∀ n i j, j ≤ 2^n → width k ≤ F i (node n j)

theorem meshClear_iff {ι : Type*} [Fintype ι] (F : ι → ℝ → ℝ)
    (hF : ∀ i, ContinuousOn (F i) (Icc 0 1)) : MeshClear F ↔ Survives F := by
  constructor
  · rintro ⟨k,hk⟩ i t ht
    by_contra! hnot
    have hw : 0 < width k := by unfold width; positivity
    have hc : ContinuousOn (fun s => F i s - width k) (Icc 0 1) :=
      (hF i).sub continuousOn_const
    obtain ⟨N,hN⟩ := detects_negative hc ht (show F i t-width k < 0 by linarith)
    obtain ⟨j,hj,hj'⟩ := hN N le_rfl
    have := hk N i j hj
    linarith
  · intro hs
    obtain ⟨ε,hε,h⟩ := (survives_iff_clearance F hF).1 hs
    obtain ⟨N,hN⟩ := width_lt_eventually hε
    exact ⟨N,fun n i j hj => (hN N le_rfl).le.trans (h i _ (node_mem n j hj))⟩

private theorem meas_all {S J : Type*} [MeasurableSpace S] [Countable J]
    (P : J → S → Prop) (h : ∀ j, MeasurableSet {x | P j x}) :
    MeasurableSet {x | ∀ j, P j x} := by
  have he : {x | ∀ j, P j x} = ⋂ j, {x | P j x} := by ext x; simp
  rw [he]
  exact MeasurableSet.iInter h

private theorem meas_exists {S J : Type*} [MeasurableSpace S] [Countable J]
    (P : J → S → Prop) (h : ∀ j, MeasurableSet {x | P j x}) :
    MeasurableSet {x | ∃ j, P j x} := by
  have he : {x | ∃ j, P j x} = ⋃ j, {x | P j x} := by ext x; simp
  rw [he]
  exact MeasurableSet.iUnion h

private theorem meas_constProp {S : Type*} [MeasurableSpace S] (P : Prop) :
    MeasurableSet {_x:S | P} := by
  by_cases h:P <;> simp [h]

/-- The finite-grid event needs only measurable coordinate evaluations. -/
theorem measurable_grid {S ι : Type*} [MeasurableSpace S] [Countable ι]
    (F : S → ι → ℝ → ℝ) (hm : ∀ n i j, Measurable (fun x => F x i (node n j)))
    (n : ℕ) : MeasurableSet {x | GridSurvives (F x) n} := by
  apply meas_all; intro i
  apply meas_all; intro j
  exact (meas_constProp (j ≤ 2^n)).imp (measurableSet_lt measurable_const (hm n i j))

private theorem measurable_clear {S ι : Type*} [MeasurableSpace S] [Countable ι]
    (F : S → ι → ℝ → ℝ) (hm : ∀ n i j, Measurable (fun x => F x i (node n j))) :
    MeasurableSet {x | MeshClear (F x)} := by
  apply meas_exists; intro k
  apply meas_all; intro n
  apply meas_all; intro i
  apply meas_all; intro j
  exact (meas_constProp (j ≤ 2^n)).imp (measurableSet_le measurable_const (hm n i j))

private theorem measurable_stable {S ι : Type*} [MeasurableSpace S] [Countable ι]
    (F : S → ι → ℝ → ℝ) (hm : ∀ n i j, Measurable (fun x => F x i (node n j))) :
    MeasurableSet {x | ∀ᶠ n : ℕ in atTop, GridSurvives (F x) n ↔ MeshClear (F x)} := by
  simp only [eventually_atTop]
  apply meas_exists; intro N
  apply meas_all; intro n
  exact (meas_constProp (N ≤ n)).imp ((measurable_grid F hm n).iff (measurable_clear F hm))

/-- Time-dilated signed OU coordinate. A nonzero positive scalar depending on
physical time may multiply this expression without changing any sign. -/
def shifted {Ω ι : Type*} (a b : ι → ℝ) (w : Ω → ι → ℝ → ℝ)
    (ω : Ω) (y : ℝ × ℝ) (i : ι) (t : ℝ) : ℝ := a i*y.1+b i*y.2+w ω i t

/-- Product-measurable Fubini upgrade: for almost every initial point, the
grid survival indicator is eventually exact for almost every innovation.
There is no assertion here about a separately specified initial point. -/
theorem almost_every_start_path {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [SFinite μ] (a b : ι → ℝ) (w : Ω → ι → ℝ → ℝ)
    (hn : ∀ i, a i ≠ 0 ∨ b i ≠ 0)
    (hm : ∀ n i j, Measurable (fun ω => w ω i (node n j)))
    (hc : ∀ᵐ ω ∂μ, ∀ i, ContinuousOn (w ω i) (Icc 0 1)) :
    ∀ᵐ y : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), ∀ᵐ ω ∂μ,
      ∀ᶠ n : ℕ in atTop, GridSurvives (shifted a b w ω y) n ↔ Survives (shifted a b w ω y) := by
  classical
  let F := fun z : Ω × (ℝ × ℝ) => shifted a b w z.1 z.2
  have hF (n : ℕ) (i : ι) (j : ℕ) : Measurable (fun z => F z i (node n j)) := by
    dsimp [F,shifted]
    exact (((measurable_const.mul (measurable_fst.comp measurable_snd)).add
      (measurable_const.mul (measurable_snd.comp measurable_snd))).add
      ((hm n i j).comp measurable_fst))
  let P := fun (ω : Ω) (y : ℝ × ℝ) => ∀ᶠ n : ℕ in atTop,
    GridSurvives (F (ω,y)) n ↔ MeshClear (F (ω,y))
  have hP : MeasurableSet {z : Ω × (ℝ × ℝ) | P z.1 z.2} := measurable_stable F hF
  have ha : ∀ᵐ ω ∂μ, ∀ᵐ y : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), P ω y := by
    filter_upwards [hc] with ω hω
    filter_upwards [ae_grid_survival a b (w ω) hn hω] with y hy
    have hcont (i : ι) : ContinuousOn (F (ω,y) i) (Icc 0 1) := continuousOn_const.add (hω i)
    filter_upwards [hy] with n h
    exact h.trans (meshClear_iff (F (ω,y)) hcont).symm
  filter_upwards [(ae_ae_comm (p := P) hP).mp ha] with y hy
  filter_upwards [hy,hc] with ω hω hcont
  have hh (i : ι) : ContinuousOn (F (ω,y) i) (Icc 0 1) := continuousOn_const.add (hcont i)
  filter_upwards [hω] with n h
  exact h.trans (meshClear_iff (F (ω,y)) hh)

end HearingTetrahedra.CrossMoment.OUExitLimit
