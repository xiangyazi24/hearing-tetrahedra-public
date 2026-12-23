import HearingTetrahedra.Wave.ImageEvaluation.JointLaw

/-!
# Partition of a selected trace by the passage through sections

The rays of a carrier pass a family of sections, and the base weights of the sections, taken at
two consecutive marks and summed over all marks, add up to one. A selected trace is then, up to
rapid decay, the sum over the sections of traces in which the section is passed during the first
gap. The summands are brought to this form by a cyclic relabelling of the marks.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m : ℕ} {v : Fin 4 → Point} {L : ℝ}

/-- The same path with the time origin moved by `c`. -/
def timeShift (y : Path) (c : ℝ) : Path :=
  ⟨fun u => y (u + c), y.continuous.comp (continuous_id.add_const c)⟩

/-- The value of a shifted path. -/
theorem timeShift_apply (y : Path) (c u : ℝ) : timeShift y c u = y (u + c) := rfl

/-- Successive shifts add. -/
theorem timeShift_timeShift (y : Path) (c d : ℝ) :
    timeShift (timeShift y c) d = timeShift y (d + c) :=
  ContinuousMap.ext fun u => by simp only [timeShift_apply, add_assoc]

/-- The time of the next mark, modulo the total delay. -/
theorem markTime_add_one (s : Fin (m + 1) → ℝ) (l : Fin (m + 1)) :
    ∃ n : ℤ, markTime s (l + 1) = markTime s l + s l + n * ∑ j, s j := by
  by_cases h : l = Fin.last m
  · subst h
    refine ⟨-1, ?_⟩
    have h1 : markTime s (Fin.last m) + s (Fin.last m) = ∑ j, s j := by
      rw [markTime, add_comm, ← Finset.sum_insert (by simp)]
      congr 1
      ext j
      simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_univ, iff_true]
      exact (Fin.le_last j).eq_or_lt
    rw [h1, Fin.last_add_one]
    have h2 : markTime s 0 = 0 :=
      Finset.sum_eq_zero fun i hi => absurd (Finset.mem_Iio.mp hi) (Fin.not_lt_zero i)
    rw [h2]
    push_cast
    ring
  · refine ⟨0, ?_⟩
    have h1 : Finset.Iio (l + 1) = insert l (Finset.Iio l) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_Iio, Fin.lt_def, Fin.ext_iff,
        Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr h)]
      omega
    rw [markTime, h1, Finset.sum_insert (by simp), markTime]
    push_cast
    ring

/-- The times of the relabelled marks, modulo the total delay. -/
theorem markTime_rotate (s : Fin (m + 1) → ℝ) (j l : Fin (m + 1)) :
    ∃ n : ℤ, markTime (fun i => s (i + j)) l + markTime s j =
      markTime s (l + j) + n * ∑ i, s i := by
  induction l using Fin.induction with
  | zero =>
    refine ⟨0, ?_⟩
    have h2 : markTime (fun i => s (i + j)) 0 = 0 :=
      Finset.sum_eq_zero fun i hi => absurd (Finset.mem_Iio.mp hi) (Fin.not_lt_zero i)
    rw [h2, zero_add, zero_add]
    push_cast
    ring
  | succ l ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨a, ha⟩ := markTime_add_one (fun i => s (i + j)) l.castSucc
    obtain ⟨b, hb⟩ := markTime_add_one s (l.castSucc + j)
    have h1 : ∑ i, s (i + j) = ∑ i, s i := Equiv.sum_comp (Equiv.addRight j) s
    rw [Fin.coeSucc_eq_succ, h1] at ha
    rw [add_right_comm, Fin.coeSucc_eq_succ] at hb
    refine ⟨n + a - b, ?_⟩
    rw [ha, hb]
    push_cast
    linear_combination hn

/-- A periodic path that visits a tuple, shifted to the mark `j`, visits the relabelled tuple. -/
theorem Visits.rotate {y : Path} {z : MarkedPoint m} (h : Visits y z)
    (hp : Function.Periodic y L) (hT : ∑ j, z.2 j = L) (j : Fin (m + 1)) :
    Visits (timeShift y (markTime z.2 j)) (rotate j z) := fun l => by
  obtain ⟨n, hn⟩ := markTime_rotate z.2 j l
  change z.1 (l + j) = y (markTime (fun i => z.2 (i + j)) l + markTime z.2 j)
  rw [hn, hT, hp.int_mul n, h]

/-- The law of the delays after relabelling: the old law at the delays shifted back. -/
def rotatedLaw (θ : (Fin (m + 1) → ℝ) → ℝ) (j : Fin (m + 1)) (s : Fin (m + 1) → ℝ) : ℝ :=
  θ fun i => s (i - j)

/-- The sum of the relabelled laws over all marks. -/
def cycleLaw (θ : (Fin (m + 1) → ℝ) → ℝ) (s : Fin (m + 1) → ℝ) : ℝ := ∑ j, rotatedLaw θ j s

private theorem shift_homeo (j : Fin (m + 1)) : Topology.IsClosedEmbedding
    fun s : Fin (m + 1) → ℝ => fun i => s (i - j) :=
  Function.LeftInverse.isClosedEmbedding (f := fun s : Fin (m + 1) → ℝ => fun i => s (i + j))
    (fun s => by funext i; simp) (by fun_prop) (by fun_prop)

/-- A relabelled law is smooth. -/
theorem contDiff_rotatedLaw {θ : (Fin (m + 1) → ℝ) → ℝ} (h : ContDiff ℝ ∞ θ) (j : Fin (m + 1)) :
    ContDiff ℝ ∞ (rotatedLaw θ j) :=
  h.comp (f := fun s : Fin (m + 1) → ℝ => fun i => s (i - j)) (by fun_prop)

/-- A relabelled law has compact support. -/
theorem hasCompactSupport_rotatedLaw {θ : (Fin (m + 1) → ℝ) → ℝ} (h : HasCompactSupport θ)
    (j : Fin (m + 1)) : HasCompactSupport (rotatedLaw θ j) :=
  h.comp_isClosedEmbedding (shift_homeo j)

/-- The support of a relabelled law. -/
theorem tsupport_rotatedLaw {θ : (Fin (m + 1) → ℝ) → ℝ} (j : Fin (m + 1))
    {s : Fin (m + 1) → ℝ} (hs : s ∈ tsupport (rotatedLaw θ j)) :
    (fun i => s (i - j)) ∈ tsupport θ := by
  have h1 : tsupport (rotatedLaw θ j) ⊆
      (fun s : Fin (m + 1) → ℝ => fun i => s (i - j)) ⁻¹' tsupport θ :=
    closure_minimal (fun s hs => subset_tsupport _ hs)
      ((isClosed_tsupport _).preimage (shift_homeo j).continuous)
  exact h1 hs

/-- The delay vectors of a relabelled sampling have small positive gaps and the same totals. -/
theorem Sampling.rotated {θ : (Fin (m + 1) → ℝ) → ℝ} {ρ : ℝ → ℝ} {η : ℝ} (h : Sampling θ ρ η)
    (j : Fin (m + 1)) {s : Fin (m + 1) → ℝ} (hs : s ∈ tsupport (rotatedLaw θ j)) :
    (∀ i, 0 < s i ∧ s i < η) ∧ ∑ i, s i ∈ tsupport ρ := by
  have h1 := tsupport_rotatedLaw j hs
  constructor
  · intro i
    simpa using h.gap _ h1 (i + j)
  · have h2 := h.total _ h1
    have h3 : ∑ i, s (i - j) = ∑ i, s i := Equiv.sum_comp (Equiv.subRight j) s
    rwa [h3] at h2

/-- A family of sections through which the rays of a carrier pass, with base weights that add up
to one along every fine list of marks. -/
structure SectionCover {ι : Type*} [Fintype ι] (K : Set Path) (X : ι → RaySection v L) (η : ℝ) :
    Prop where
  /-- The rays of the period are closed under time shifts. -/
  shift : ∀ y ∈ rays v L, ∀ c, timeShift y c ∈ rays v L
  /-- Shifts of other rays do not pass the sections. -/
  avoid : ∀ y ∈ rays v L, y ∉ K → ∀ c α, timeShift y c ∉ (X α).passing
  /-- The base weights of the passages add up to one near every visited list of positions. -/
  total : ∀ (m : ℕ) (s : Fin (m + 1) → ℝ), (∀ j, 0 < s j ∧ s j < η) → ∑ j, s j = L → ∀ y ∈ K,
    ∀ᶠ x : Fin (m + 1) → Point in 𝓝 (fun j => y (markTime s j)), ∑ α, ∑ j,
      ((X α).passing.indicator (fun _ => (X α).base (x j, x (j + 1)))
        (timeShift y (markTime s j))) = 1

private theorem rotate_continuous (j : Fin (m + 1)) : Continuous (rotate (m := m) j) := by
  unfold rotate
  fun_prop

private theorem rotate_closedEmbedding (j : Fin (m + 1)) :
    Topology.IsClosedEmbedding (rotate (m := m) j) := by
  refine Function.LeftInverse.isClosedEmbedding (f := rotate (-j)) (fun z => ?_)
    (rotate_continuous _) (rotate_continuous j)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [rotate]

/-- Relabelling of the marks does not change the Dirichlet trace. -/
theorem dirichletTrace_rotate (B : DirichletEigenbasis (tetrahedronInterior v)) (j : Fin (m + 1))
    (w : MarkedPoint m → ℝ) (k : ℝ) :
    dirichletTrace B (fun z => w (rotate j z)) k = dirichletTrace B w k :=
  cyclicTrace_rotate j (fun z => ((w z : ℝ) : ℂ)) k

/-- A selected trace is the sum over the sections of a cover of the traces with the summed
relabelled law, up to rapid decay. -/
theorem SectionCover.rapidDecay_sub {ι : Type*} [Fintype ι] {K : Set Path}
    {X : ι → RaySection v L} {η ε : ℝ} (hX : SectionCover K X η) (forbidden : ForbiddenTrace)
    (hv : AffineIndependent ℝ v) (B : DirichletEigenbasis (tetrahedronInterior v))
    (hiso : IsolatedPeriod v L ε) {θ : (Fin (m + 2) → ℝ) → ℝ} {ρ : ℝ → ℝ} (hθ : Sampling θ ρ η)
    (hρ : ∀ T ∈ tsupport ρ, |T - L| < ε) {A : MarkedPoint (m + 1) → ℝ}
    (hA : Selects v L K θ A)
    (hw : ∀ α j, ∃ w, (X α).Realizes ε (rotatedLaw θ j) w)
    {w' : ι → MarkedPoint (m + 1) → ℝ} (hw' : ∀ α, (X α).Realizes ε (cycleLaw θ) (w' α)) :
    RapidDecay fun k => dirichletTrace B (fun z => A z * θ z.2) k -
      ∑ α, dirichletTrace B (w' α) k := by
  classical
  choose w hw using hw
  let F : MarkedPoint (m + 1) → ℝ := fun z => ∑ p : ι × Fin (m + 2), w p.1 p.2 (rotate p.2 z)
  have hrot (j : Fin (m + 2)) : ContDiff ℝ ∞ (rotate (m := m + 1) j) := by
    unfold rotate
    fun_prop
  have hs (p : ι × Fin (m + 2)) : ContDiff ℝ ∞ fun z => w p.1 p.2 (rotate p.2 z) :=
    (hw p.1 p.2).smooth.comp (hrot p.2)
  have hc (p : ι × Fin (m + 2)) : HasCompactSupport fun z => w p.1 p.2 (rotate p.2 z) :=
    (hw p.1 p.2).compact.comp_isClosedEmbedding (rotate_closedEmbedding p.2)
  have hF : ContDiff ℝ ∞ F := ContDiff.sum fun p _ => hs p
  have hFc : HasCompactSupport F := hasCompactSupport_sum _ _ fun p _ => hc p
  have hFs (z : MarkedPoint (m + 1)) (hz : z ∈ tsupport F) :
      (∀ i, 0 < z.2 i) ∧ |∑ i, z.2 i - L| < ε := by
    obtain ⟨p, _, h1⟩ := exists_mem_tsupport_of_sum _ _ hz
    have h2 : rotate p.2 z ∈ tsupport (w p.1 p.2) := by
      have h3 : tsupport (fun z => w p.1 p.2 (rotate p.2 z)) ⊆
          rotate p.2 ⁻¹' tsupport (w p.1 p.2) :=
        closure_minimal (fun u hu => subset_tsupport _ hu)
          ((isClosed_tsupport _).preimage (rotate_continuous p.2))
      exact h3 h1
    constructor
    · intro i
      have := (hw p.1 p.2).gap _ h2 (i - p.2)
      simpa [rotate] using this
    · have := (hw p.1 p.2).window _ h2
      simp only [rotate] at this
      have h3 : ∑ i, z.2 (i + p.2) = ∑ i, z.2 i := Equiv.sum_comp (Equiv.addRight p.2) z.2
      rwa [h3] at this
  have hG : ContDiff ℝ ∞ fun z : MarkedPoint (m + 1) => A z * θ z.2 :=
    hA.smooth.mul (hθ.smooth.comp contDiff_snd)
  have hGc : HasCompactSupport fun z : MarkedPoint (m + 1) => A z * θ z.2 := hA.compact.mul_right
  have hGs (z : MarkedPoint (m + 1)) (hz : z ∈ tsupport fun z : MarkedPoint (m + 1) =>
      A z * θ z.2) : z.2 ∈ tsupport θ := by
    have h3 : tsupport (fun z : MarkedPoint (m + 1) => A z * θ z.2) ⊆ Prod.snd ⁻¹' tsupport θ :=
      closure_minimal (fun u hu => subset_tsupport _ fun h0 => hu (by simp [h0]))
        ((isClosed_tsupport _).preimage continuous_snd)
    exact h3 hz
  have hall (z : MarkedPoint (m + 1)) (hz : z ∈ tsupport (fun z : MarkedPoint (m + 1) =>
      A z * θ z.2) ∪ tsupport F) : (∀ i, 0 < z.2 i) ∧ |∑ i, z.2 i - L| < ε :=
    hz.elim (fun h => ⟨fun i => (hθ.gap _ (hGs z h) i).1, hρ _ (hθ.total _ (hGs z h))⟩) (hFs z)
  have hmain := rapidDecay_sub_of_eventuallyEq forbidden hv B hG hGc hF hFc
    (fun z hz => (hall z hz).1) fun z hz y hy hvis => by
      have hT : ∑ j, z.2 j = L := by
        have h1 := abs_lt.mp (hall z hz).2
        exact hiso _ ⟨by linarith [h1.1], by linarith [h1.2]⟩ ⟨y, hy⟩
      have hy' : y ∈ rays v L := by
        rw [← hT]
        exact hy
      have hvr (j : Fin (m + 2)) := Visits.rotate hvis (PeriodicRay.periodic hy') hT j
      have hTr (j : Fin (m + 2)) : ∑ i, (rotate j z).2 i = L := by
        rw [← hT]
        exact Equiv.sum_comp (Equiv.addRight j) z.2
      have hcont (j : Fin (m + 2)) : Tendsto (rotate (m := m + 1) j) (𝓝 z) (𝓝 (rotate j z)) :=
        (rotate_continuous j).continuousAt
      have hθ0 (h : z.2 ∉ tsupport θ) : ∀ᶠ u : MarkedPoint (m + 1) in 𝓝 z, θ u.2 = 0 :=
        continuous_snd.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp h)
      by_cases hK : y ∈ K
      · have h1 : ∀ᶠ u in 𝓝 z, A u * θ u.2 = θ u.2 := by
          by_cases h : z.2 ∈ tsupport θ
          · filter_upwards [hA.one z ⟨h, hT, y, hK, hvis⟩] with u hu
            rw [hu, Pi.one_apply, one_mul]
          · filter_upwards [hθ0 h] with u hu
            rw [hu, mul_zero]
        have h2 : ∀ᶠ u in 𝓝 z, ∀ p ∈ (Finset.univ : Finset (ι × Fin (m + 2))),
            w p.1 p.2 (rotate p.2 u) = θ u.2 * (X p.1).passing.indicator
              (fun _ => (X p.1).base (u.1 p.2, u.1 (p.2 + 1))) (timeShift y (markTime z.2 p.2)) := by
          refine (Filter.eventually_all_finset _).mpr fun p _ => ?_
          have hsh := hX.shift y hy' (markTime z.2 p.2)
          by_cases hp : timeShift y (markTime z.2 p.2) ∈ (X p.1).passing
          · filter_upwards [(hcont p.2).eventually
              ((hw p.1 p.2).passing _ _ hp (hvr p.2) (hTr p.2))] with u hu
            rw [hu, indicator_of_mem hp]
            simp [rotatedLaw, rotate, firstTwo, add_comm]
          · filter_upwards [(hcont p.2).eventually ((hw p.1 p.2).other _ _
              (((X p.1).cover hsh).resolve_left hp) (hvr p.2) (hTr p.2))] with u hu
            rw [hu, indicator_of_notMem hp, mul_zero, Pi.zero_apply]
        have h3 : ∀ᶠ u in 𝓝 z, θ u.2 * ∑ α, ∑ j, (X α).passing.indicator
            (fun _ => (X α).base (u.1 j, u.1 (j + 1))) (timeShift y (markTime z.2 j)) = θ u.2 := by
          by_cases h : z.2 ∈ tsupport θ
          · have h4 := hX.total _ z.2 (hθ.gap _ h) hT y hK
            have h5 : (fun j => y (markTime z.2 j)) = z.1 := funext fun j => (hvis j).symm
            rw [h5] at h4
            filter_upwards [continuous_fst.continuousAt.eventually h4] with u hu
            rw [hu, mul_one]
          · filter_upwards [hθ0 h] with u hu
            rw [hu, zero_mul]
        filter_upwards [h1, h2, h3] with u h4 h5 h6
        change A u * θ u.2 = ∑ p : ι × Fin (m + 2), w p.1 p.2 (rotate p.2 u)
        rw [h4, Finset.sum_congr rfl h5, ← Finset.mul_sum, Fintype.sum_prod_type, h6]
      · have h1 : ∀ᶠ u in 𝓝 z, A u * θ u.2 = 0 := by
          by_cases h : z.2 ∈ tsupport θ
          · filter_upwards [hA.zero z ⟨h, hT, y, ⟨hy', hK⟩, hvis⟩] with u hu
            rw [hu, Pi.zero_apply, zero_mul]
          · filter_upwards [hθ0 h] with u hu
            rw [hu, mul_zero]
        have h2 : ∀ᶠ u in 𝓝 z, ∀ p ∈ (Finset.univ : Finset (ι × Fin (m + 2))),
            w p.1 p.2 (rotate p.2 u) = 0 := by
          refine (Filter.eventually_all_finset _).mpr fun p _ => ?_
          have hsh := hX.shift y hy' (markTime z.2 p.2)
          have hp := hX.avoid y hy' hK (markTime z.2 p.2) p.1
          exact (hcont p.2).eventually ((hw p.1 p.2).other _ _
            (((X p.1).cover hsh).resolve_left hp) (hvr p.2) (hTr p.2))
        filter_upwards [h1, h2] with u h4 h5
        change A u * θ u.2 = ∑ p : ι × Fin (m + 2), w p.1 p.2 (rotate p.2 u)
        rw [h4, Finset.sum_eq_zero h5]
  have hsum (α : ι) : RapidDecay fun k =>
      ∑ j, dirichletTrace B (w α j) k - dirichletTrace B (w' α) k := by
    have h1 := RaySection.Realizes.sum Finset.univ fun j _ => hw α j
    refine rapidDecay_of_eq (h1.rapidDecay_sub forbidden hv B hiso (hw' α)) fun k => ?_
    rw [dirichletTrace_sum B Finset.univ (fun j _ => (hw α j).smooth) fun j _ => (hw α j).compact]
  refine rapidDecay_of_eq (hmain.add (RapidDecay.sum Finset.univ fun α _ => hsum α)) fun k => ?_
  have h1 : dirichletTrace B F k = ∑ α, ∑ j, dirichletTrace B (w α j) k := by
    simp only [F]
    rw [dirichletTrace_sum B Finset.univ (fun p _ => hs p) fun p _ => hc p,
      Fintype.sum_prod_type]
    simp only [dirichletTrace_rotate]
  rw [h1, Finset.sum_sub_distrib]
  ring

end HearingTetrahedra.Wave.ImageEvaluation
