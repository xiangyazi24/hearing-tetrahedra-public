import HearingTetrahedra.Wave.ImageEvaluation.SelectedNormalForm

/-!
# Sections of directed periodic orbits

A directed orbit is a periodic ray that is straight near its base point and has least period
`L`. Its section is passed by the shifts with small time, and all other rays of the period form
a compact set that does not contain the orbit. The base weight is the increase of a smooth step
function of the coordinate along the ray between two consecutive marks. Along a fine list of
marks these increases add up to one in every period.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m q : ℕ} {v : Fin 4 → Point} {L : ℝ}

/-- A periodic ray with a base point near which it is straight, and with least period `L`. -/
structure DirectedOrbit (v : Fin 4 → Point) (L : ℝ) where
  /-- The ray, with the base point at time zero. -/
  path : Path
  /-- The direction at the base point. -/
  dir : Point
  /-- The time during which the ray is straight. -/
  radius : ℝ
  /-- The path is a ray of period `L`. -/
  mem : path ∈ rays v L
  /-- The direction is a unit vector. -/
  norm_dir : ‖dir‖ = 1
  /-- The straight part has positive length. -/
  radius_pos : 0 < radius
  /-- The ray is straight near the base point. -/
  straight : ∀ u, |u| < radius → path u = path 0 + u • dir
  /-- The least period is `L`. -/
  least : ∀ u ∈ Ioo 0 L, timeShift path u ≠ path

/-- The coordinate of a point along the orbit at the base point. -/
def DirectedOrbit.coord (O : DirectedOrbit v L) (x : Point) : ℝ := ⟪x - O.path 0, O.dir⟫

/-- The coordinate is smooth. -/
theorem DirectedOrbit.contDiff_coord (O : DirectedOrbit v L) : ContDiff ℝ ∞ O.coord := by
  unfold DirectedOrbit.coord
  exact (contDiff_id.sub contDiff_const).inner ℝ contDiff_const

/-- Near the base point the coordinate is the time. -/
theorem DirectedOrbit.coord_path (O : DirectedOrbit v L) {u : ℝ} (hu : |u| < O.radius) :
    O.coord (O.path u) = u := by
  rw [DirectedOrbit.coord, O.straight u hu, add_sub_cancel_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, O.norm_dir]
  ring

/-- Shifts depend continuously on the time. -/
theorem continuous_timeShift (y : Path) : Continuous (timeShift y) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (y.continuous.comp (continuous_snd.add continuous_fst))

/-- Shifts by whole periods do not change a periodic path. -/
theorem timeShift_int_mul {y : Path} (hy : Function.Periodic y L) (c : ℝ) (n : ℤ) :
    timeShift y (c + n * L) = timeShift y c :=
  ContinuousMap.ext fun u => by
    rw [timeShift_apply, timeShift_apply, ← add_assoc]
    exact hy.int_mul n _

/-- The carrier `K` is the disjoint union of the shifts of finitely many directed orbits, the other
rays of the period form a compact set, and rays are closed under time shifts. -/
structure OrbitCover {ι : Type*} (K : Set Path) (O : ι → DirectedOrbit v L) : Prop where
  /-- The rays of the carrier are the shifts of the orbits. -/
  eq : K = ⋃ α, range (timeShift (O α).path)
  /-- Different orbits are not shifts of each other. -/
  disjoint : ∀ α β, α ≠ β → ∀ c, timeShift (O α).path c ≠ (O β).path
  /-- The other rays form a compact set. -/
  rest : IsCompact (rays v L \ K)
  /-- The rays of the period are closed under time shifts. -/
  shift : ∀ y ∈ rays v L, ∀ c, timeShift y c ∈ rays v L

variable {ι : Type*} [Fintype ι] {K : Set Path} {O : ι → DirectedOrbit v L}

/-- The rays that do not pass the section of the orbit `α` within time `w`. -/
def farRays (K : Set Path) (O : ι → DirectedOrbit v L) (α : ι) (w : ℝ) : Set Path :=
  timeShift (O α).path '' Icc w (L - w) ∪
    (⋃ β : {β // β ≠ α}, timeShift (O β).path '' Icc 0 L) ∪ (rays v L \ K)

/-- The far rays form a compact set. -/
theorem isCompact_farRays (h : OrbitCover K O) (α : ι) (w : ℝ) : IsCompact (farRays K O α w) :=
  ((isCompact_Icc.image (continuous_timeShift _)).union
    (isCompact_iUnion fun _ => isCompact_Icc.image (continuous_timeShift _))).union h.rest

omit [Fintype ι] in
/-- The far rays are rays of the period. -/
theorem farRays_subset (h : OrbitCover K O) (α : ι) (w : ℝ) : farRays K O α w ⊆ rays v L := by
  rintro y ((⟨u, _, rfl⟩ | hy) | hy)
  · exact h.shift _ (O α).mem _
  · obtain ⟨β, u, _, rfl⟩ := mem_iUnion.mp hy
    exact h.shift _ (O β).mem _
  · exact hy.1

omit [Fintype ι] in
/-- The orbit itself is not one of the far rays. -/
theorem path_notMem_farRays (h : OrbitCover K O) (α : ι) {w : ℝ} (hw : 0 < w) :
    (O α).path ∉ farRays K O α w := by
  rintro ((⟨u, hu, he⟩ | hy) | hy)
  · exact (O α).least u ⟨hw.trans_le hu.1, by linarith [hu.2]⟩ he
  · obtain ⟨β, u, _, he⟩ := mem_iUnion.mp hy
    exact h.disjoint β α β.2 u he
  · apply hy.2
    rw [h.eq]
    refine mem_iUnion.mpr ⟨α, 0, ContinuousMap.ext fun u => ?_⟩
    rw [timeShift_apply, add_zero]

private theorem exists_int_reduce {L : ℝ} (hL : 0 < L) (w c : ℝ) :
    ∃ n : ℤ, c + n * L ∈ Ico (-w) (L - w) := by
  refine ⟨-⌊(c + w) / L⌋, ?_⟩
  have h1 := Int.floor_le ((c + w) / L)
  have h2 := Int.lt_floor_add_one ((c + w) / L)
  rw [le_div_iff₀ hL] at h1
  rw [div_lt_iff₀ hL] at h2
  push_cast
  constructor <;> nlinarith

/-- The section of a directed orbit, with a step function `h` of the coordinate. -/
def orbitSection (h : OrbitCover K O) (hL : 0 < L) (α : ι) (w : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) : RaySection v L where
  passing := timeShift (O α).path '' Icc (-w) w
  other := farRays K O α w
  base p := f ((O α).coord p.2) - f ((O α).coord p.1)
  compact_passing := isCompact_Icc.image (continuous_timeShift _)
  compact_other := isCompact_farRays h α w
  passing_subset := by
    rintro _ ⟨u, _, rfl⟩
    exact h.shift _ (O α).mem _
  other_subset := farRays_subset h α w
  cover := fun y hy => by
    by_cases hK : y ∈ K
    · rw [h.eq] at hK
      obtain ⟨β, c, rfl⟩ := mem_iUnion.mp hK
      have hper := PeriodicRay.periodic (O β).mem
      by_cases hβ : β = α
      · subst hβ
        obtain ⟨n, hn⟩ := exists_int_reduce hL w c
        rw [← timeShift_int_mul hper c n]
        by_cases hw : c + n * L ≤ w
        · exact Or.inl ⟨_, ⟨hn.1, hw⟩, rfl⟩
        · exact Or.inr (Or.inl (Or.inl ⟨_, ⟨(not_le.mp hw).le, hn.2.le⟩, rfl⟩))
      · obtain ⟨n, hn⟩ := exists_int_reduce hL 0 c
        rw [← timeShift_int_mul hper c n]
        refine Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨β, hβ⟩, _, ⟨?_, ?_⟩, rfl⟩)))
        · linarith [hn.1]
        · linarith [hn.2]
    · exact Or.inr (Or.inr ⟨hy, hK⟩)
  smooth_base := (hf.comp ((O α).contDiff_coord.comp contDiff_snd)).sub
    (hf.comp ((O α).contDiff_coord.comp contDiff_fst))

/-- A smooth step from zero to one between `-r₁` and `r₁`. -/
structure StepFunction (r₁ : ℝ) (f : ℝ → ℝ) : Prop where
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ f
  /-- Zero before the step. -/
  zero : ∀ u ≤ -r₁, f u = 0
  /-- One after the step. -/
  one : ∀ u, r₁ ≤ u → f u = 1

/-- In the support of the base weight the first coordinate is at most `r₁` or the second one, and
the coordinates do not both lie on one side of the step. -/
theorem base_support {r₁ : ℝ} {f : ℝ → ℝ} (hf : StepFunction r₁ f) (O : DirectedOrbit v L)
    {p : Point × Point}
    (hp : p ∈ tsupport fun p : Point × Point => f (O.coord p.2) - f (O.coord p.1)) :
    (O.coord p.1 ≤ r₁ ∨ O.coord p.2 ≤ r₁) ∧ (-r₁ ≤ O.coord p.1 ∨ -r₁ ≤ O.coord p.2) := by
  have hc := O.contDiff_coord.continuous
  have h1 : IsClosed {p : Point × Point | (O.coord p.1 ≤ r₁ ∨ O.coord p.2 ≤ r₁) ∧
      (-r₁ ≤ O.coord p.1 ∨ -r₁ ≤ O.coord p.2)} :=
    ((isClosed_le (hc.comp continuous_fst) continuous_const).union
      (isClosed_le (hc.comp continuous_snd) continuous_const)).inter
      ((isClosed_le continuous_const (hc.comp continuous_fst)).union
      (isClosed_le continuous_const (hc.comp continuous_snd)))
  refine closure_minimal (fun u hu => ?_) h1 hp
  constructor
  · by_contra! hn
    exact hu (by simp [hf.one _ hn.1.le, hf.one _ hn.2.le])
  · by_contra! hn
    exact hu (by simp [hf.zero _ hn.1.le, hf.zero _ hn.2.le])

/-- The number of whole periods before the time `x`, counted from `-w`. -/
private def turn (L w x : ℝ) : ℤ := ⌊(x + w) / L⌋

/-- The step function summed over all periods: `t` is the value of the step near the section. -/
private def climb (L w x t : ℝ) : ℝ := turn L w x + if x - turn L w x * L ≤ w then t else 1

private theorem turn_eq {L w x : ℝ} (hL : 0 < L) {n : ℤ} (h1 : n * L - w ≤ x)
    (h2 : x < (n + 1) * L - w) : turn L w x = n := by
  rw [turn, Int.floor_eq_iff, le_div_iff₀ hL, div_lt_iff₀ hL]
  constructor <;> linarith

private theorem turn_spec {L : ℝ} (w x : ℝ) (hL : 0 < L) :
    turn L w x * L - w ≤ x ∧ x < (turn L w x + 1) * L - w := by
  have h1 := Int.floor_le ((x + w) / L)
  have h2 := Int.lt_floor_add_one ((x + w) / L)
  rw [le_div_iff₀ hL] at h1
  rw [div_lt_iff₀ hL] at h2
  unfold turn
  constructor <;> linarith

private theorem climb_period {L w : ℝ} (hL : 0 < L) (x t : ℝ) (n : ℤ) :
    climb L w (x + n * L) t = climb L w x t + n := by
  have h1 : turn L w (x + n * L) = turn L w x + n := by
    obtain ⟨g1, g2⟩ := turn_spec w x hL
    apply turn_eq hL <;> push_cast <;> linarith
  rw [climb, climb, h1]
  have h2 : x + n * L - ((turn L w x + n : ℤ) : ℝ) * L = x - turn L w x * L := by
    push_cast
    ring
  rw [h2]
  push_cast
  ring

/-- A shift passes the section exactly when its time is within `w` of a multiple of the period. -/
private theorem mem_passing_iff (P : DirectedOrbit v L) (hL : 0 < L) {w x : ℝ} :
    timeShift P.path x ∈ timeShift P.path '' Icc (-w) w ↔ x - turn L w x * L ≤ w := by
  obtain ⟨g1, g2⟩ := turn_spec w x hL
  have hper := PeriodicRay.periodic P.mem
  have hred : timeShift P.path (x - turn L w x * L) = timeShift P.path x := by
    have := timeShift_int_mul hper x (-turn L w x)
    push_cast at this
    rw [← this]
    congr 1
    ring
  constructor
  · rintro ⟨u, hu, he⟩
    by_contra hn
    have h1 : timeShift P.path (x - turn L w x * L - u) = P.path := by
      have h2 := congrArg (fun y => timeShift y (-u)) (he.trans hred.symm)
      simp only [timeShift_timeShift, neg_add_cancel] at h2
      have h3 : timeShift P.path 0 = P.path := ContinuousMap.ext fun t => by
        rw [timeShift_apply, add_zero]
      rw [h3] at h2
      refine Eq.trans ?_ h2.symm
      congr 1
      ring
    exact P.least _ ⟨by linarith [hu.2, not_le.mp hn], by linarith [hu.1]⟩ h1
  · intro h
    exact ⟨_, ⟨by linarith, h⟩, hred⟩

/-- One step along a fine list of marks raises the summed step function by the base weight if the
section is passed and by zero otherwise. -/
private theorem climb_step (P : DirectedOrbit v L) (hL : 0 < L) {r₁ w η : ℝ} {f : ℝ → ℝ}
    (hf : StepFunction r₁ f) (hw : 2 * w + η < L) (hwr : w + η < P.radius) (hr : r₁ + η < w)
    (hr0 : 0 < r₁) {x s : ℝ} (hs : 0 < s ∧ s < η) :
    ∀ᶠ a in 𝓝 (P.path (x + s)), ∀ t : ℝ,
      (timeShift P.path '' Icc (-w) w).indicator (fun _ => f (P.coord a) - t) (timeShift P.path x) =
        climb L w (x + s) (f (P.coord a)) - climb L w x t := by
  obtain ⟨g1, g2⟩ := turn_spec w x hL
  have hper := PeriodicRay.periodic P.mem
  have hcoord (n : ℤ) (h : |x + s - n * L| < P.radius) : P.coord (P.path (x + s)) = x + s - n * L := by
    have h1 : P.path (x + s) = P.path (x + s - n * L) := by
      have := hper.int_mul (-n) (x + s)
      push_cast at this
      rw [← this]
      congr 1
      ring
    rw [h1, P.coord_path h]
  have hcont := P.contDiff_coord.continuous.continuousAt (x := P.path (x + s))
  by_cases hp : x - turn L w x * L ≤ w
  · have hmem := (mem_passing_iff P hL).mpr hp
    have hturn : turn L w (x + s) = turn L w x :=
      turn_eq hL (by linarith) (by linarith [hs.2])
    by_cases hp' : x + s - turn L w x * L ≤ w
    · refine .of_forall fun a t => ?_
      rw [indicator_of_mem hmem, climb, climb, hturn, if_pos hp, if_pos hp']
      ring
    · have h1 : P.coord (P.path (x + s)) = x + s - turn L w x * L :=
        hcoord _ (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, not_le.mp hp'])
      have h2 : ∀ᶠ a in 𝓝 (P.path (x + s)), r₁ < P.coord a :=
        hcont.eventually (lt_mem_nhds (by rw [h1]; linarith [not_le.mp hp', hs.1, hs.2]))
      filter_upwards [h2] with a ha t
      rw [indicator_of_mem hmem, climb, climb, hturn, if_pos hp, if_neg hp', hf.one _ ha.le]
      ring
  · have hmem := fun h => hp ((mem_passing_iff P hL).mp h)
    by_cases hp' : x + s < (turn L w x + 1) * L - w
    · have hturn : turn L w (x + s) = turn L w x := turn_eq hL (by linarith [hs.1]) hp'
      refine .of_forall fun a t => ?_
      rw [indicator_of_notMem hmem, climb, climb, hturn, if_neg hp,
        if_neg (by linarith [hs.1, not_le.mp hp])]
      ring
    · have hturn : turn L w (x + s) = turn L w x + 1 := by
        apply turn_eq hL <;> push_cast <;> linarith [hs.1, hs.2, not_lt.mp hp']
      have h3 : x + s - ((turn L w x + 1 : ℤ) : ℝ) * L ≤ w := by
        push_cast
        linarith [hs.2]
      have h1 : P.coord (P.path (x + s)) = x + s - ((turn L w x + 1 : ℤ) : ℝ) * L :=
        hcoord _ (by
          rw [abs_lt]
          push_cast
          constructor <;> linarith [hs.1, hs.2, not_lt.mp hp'])
      have h2 : ∀ᶠ a in 𝓝 (P.path (x + s)), P.coord a < -r₁ :=
        hcont.eventually (gt_mem_nhds (by rw [h1]; push_cast; linarith [hs.2]))
      filter_upwards [h2] with a ha t
      rw [indicator_of_notMem hmem, climb, climb, hturn, if_neg hp, if_pos h3,
        hf.zero _ ha.le]
      push_cast
      ring

/-- The sections of the orbits of a carrier form a cover. -/
theorem OrbitCover.sectionCover (h : OrbitCover K O) (hL : 0 < L) {r₁ η : ℝ} (hr0 : 0 < r₁)
    {w : ι → ℝ} {f : ℝ → ℝ} (hf : StepFunction r₁ f) (hw : ∀ α, 2 * w α + η < L)
    (hwr : ∀ α, w α + η < (O α).radius) (hr : ∀ α, r₁ + η < w α) :
    SectionCover K (fun α => orbitSection h hL α (w α) hf.smooth) η := by
  classical
  refine ⟨h.shift, fun y hy hK c α hc => ?_, fun m s hs hT y hy => ?_⟩
  · obtain ⟨u, _, he⟩ := hc
    apply hK
    rw [h.eq]
    refine mem_iUnion.mpr ⟨α, u - c, ?_⟩
    have h1 := congrArg (fun y => timeShift y (-c)) he
    simp only [timeShift_timeShift, neg_add_cancel] at h1
    have h3 : timeShift y 0 = y := ContinuousMap.ext fun t => by
      rw [timeShift_apply, add_zero]
    rw [h3] at h1
    rw [← h1]
    congr 1
    ring
  · rw [h.eq] at hy
    obtain ⟨α, c, rfl⟩ := mem_iUnion.mp hy
    have hper := PeriodicRay.periodic (O α).mem
    choose n hn using markTime_add_one s
    have hstep (j : Fin (m + 1)) := climb_step (O α) hL hf (hw α) (hwr α) (hr α) hr0
      (x := markTime s j + c) (hs j)
    have hpos (j : Fin (m + 1)) : (O α).path (markTime s j + c + s j) =
        timeShift (O α).path c (markTime s (j + 1)) := by
      rw [timeShift_apply, hn j, hT, ← hper.int_mul (n j)]
      congr 1
      ring
    have hall : ∀ᶠ x : Fin (m + 1) → Point in
        𝓝 (fun j => timeShift (O α).path c (markTime s j)), ∀ j, ∀ t : ℝ,
        (timeShift (O α).path '' Icc (-(w α)) (w α)).indicator
          (fun _ => f ((O α).coord (x (j + 1))) - t) (timeShift (O α).path (markTime s j + c)) =
          climb L (w α) (markTime s j + c + s j) (f ((O α).coord (x (j + 1)))) -
            climb L (w α) (markTime s j + c) t := by
      rw [Filter.eventually_all]
      intro j
      have h1 := hstep j
      rw [hpos j] at h1
      exact ((continuous_apply (j + 1)).continuousAt (x := fun j =>
        timeShift (O α).path c (markTime s j))).eventually h1
    filter_upwards [hall] with x hx
    rw [Finset.sum_eq_single_of_mem α (Finset.mem_univ α)]
    · have h1 (j : Fin (m + 1)) : ((orbitSection h hL α (w α) hf.smooth).passing.indicator
          (fun _ => (orbitSection h hL α (w α) hf.smooth).base (x j, x (j + 1)))
          (timeShift (timeShift (O α).path c) (markTime s j))) =
          climb L (w α) (markTime s (j + 1) + c) (f ((O α).coord (x (j + 1)))) - n j -
            climb L (w α) (markTime s j + c) (f ((O α).coord (x j))) := by
        rw [timeShift_timeShift]
        refine (hx j (f ((O α).coord (x j)))).trans ?_
        congr 1
        have h2 := climb_period (w := w α) hL (markTime s j + c + s j)
          (f ((O α).coord (x (j + 1)))) (n j)
        have h3 : markTime s j + c + s j + n j * L = markTime s (j + 1) + c := by
          rw [hn j, hT]
          ring
        rw [h3] at h2
        linarith
      have h4 : ∑ j, (n j : ℝ) = -1 := by
        have h5 : ∑ j, markTime s (j + 1) = ∑ j, markTime s j :=
          Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) (markTime s)
        rw [Finset.sum_congr rfl fun j _ => hn j, Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.sum_mul, hT] at h5
        have h6 : (1 + ∑ j, (n j : ℝ)) * L = 0 := by linarith
        have h7 := (mul_eq_zero.mp h6).resolve_right hL.ne'
        linarith
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, Finset.sum_sub_distrib, h4]
      have h8 : ∑ j, climb L (w α) (markTime s (j + 1) + c) (f ((O α).coord (x (j + 1)))) =
          ∑ j, climb L (w α) (markTime s j + c) (f ((O α).coord (x j))) :=
        Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1)))
          (fun j => climb L (w α) (markTime s j + c) (f ((O α).coord (x j))))
      rw [h8]
      ring
    · intro β _ hβ
      refine Finset.sum_eq_zero fun j _ => indicator_of_notMem ?_ _
      rintro ⟨u, _, he⟩
      apply h.disjoint α β hβ.symm (markTime s j + c - u)
      rw [timeShift_timeShift] at he
      have h1 := congrArg (fun y => timeShift y (-u)) he
      simp only [timeShift_timeShift, neg_add_cancel] at h1
      have h3 : timeShift (O β).path 0 = (O β).path := ContinuousMap.ext fun t => by
        rw [timeShift_apply, add_zero]
      rw [h3] at h1
      rw [h1]
      congr 1
      ring

end HearingTetrahedra.Wave.ImageEvaluation
