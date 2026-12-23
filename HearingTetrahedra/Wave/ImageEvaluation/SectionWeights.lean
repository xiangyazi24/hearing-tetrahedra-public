import HearingTetrahedra.FirstActive.Length
import HearingTetrahedra.Wave.PeriodicTrace.PolynomialSymbol
import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements
import HearingTetrahedra.Wave.ImageEvaluation.DelayMerge

/-!
# Weights for the rays through a section

The rays of one period are divided into two compact families: the rays that pass a section
during the first gap, and all others. A weight for a law of the delays is, near every visited
tuple, the law times the base weight for the first family and zero for the second. By rapid
decay of traces without rays, two weights for the same law have the same trace up to rapid
decay. The position of a mark can be removed from such a trace when the other marks still
distinguish the two families.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet
open HearingTetrahedra.FirstActive HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m : ℕ} {v : Fin 4 → Point} {L : ℝ}

/-- A division of the rays of period `L` into those that pass a section during the first gap
and all others, with a smooth weight of the first two marks. -/
structure RaySection (v : Fin 4 → Point) (L : ℝ) where
  /-- The rays that pass the section. -/
  passing : Set Path
  /-- The other rays. -/
  other : Set Path
  /-- The weight of the first two marks. -/
  base : Point × Point → ℝ
  /-- The passing rays form a compact set. -/
  compact_passing : IsCompact passing
  /-- The other rays form a compact set. -/
  compact_other : IsCompact other
  /-- The passing rays have period `L`. -/
  passing_subset : passing ⊆ rays v L
  /-- The other rays have period `L`. -/
  other_subset : other ⊆ rays v L
  /-- Every ray of period `L` belongs to one of the two families. -/
  cover : rays v L ⊆ passing ∪ other
  /-- The base weight is smooth. -/
  smooth_base : ContDiff ℝ ∞ base

/-- The first two positions of a tuple. -/
def firstTwo (z : MarkedPoint (m + 1)) : Point × Point := (z.1 0, z.1 1)

/-- The first two positions depend smoothly on the tuple. -/
theorem contDiff_firstTwo : ContDiff ℝ ∞ (firstTwo (m := m)) := by
  unfold firstTwo
  fun_prop

/-- Two rays of different families that agree at the first two marks and at one time in every
given window have vanishing base weight there. The first gap is at most `η`. -/
def RaySection.Separates (X : RaySection v L) {r : ℕ} (V : Fin r → Set ℝ) (η : ℝ) : Prop :=
  ∀ y ∈ X.passing, ∀ y' ∈ X.other, ∀ s ∈ Icc 0 η, y 0 = y' 0 → y s = y' s →
    (∀ i, ∃ t ∈ V i, y t = y' t) → (y 0, y s) ∉ tsupport X.base

/-- The section separates its families also with smaller windows. -/
theorem RaySection.Separates.mono {X : RaySection v L} {r : ℕ} {V V' : Fin r → Set ℝ} {η : ℝ}
    (h : X.Separates V η) (hV : ∀ i, V' i ⊆ V i) : X.Separates V' η :=
  fun y hy y' hy' s hs h0 h1 hw => h y hy y' hy' s hs h0 h1 fun i => by
    obtain ⟨t, ht, he⟩ := hw i
    exact ⟨t, hV i ht, he⟩

/-- Every delay vector of the set has positive gaps, first gap and total delay in the set `D`,
and a mark in every window. -/
def Clear {r : ℕ} (V : Fin r → Set ℝ) (D : Set (ℝ × ℝ)) (S : Set (Fin (m + 2) → ℝ)) : Prop :=
  ∀ s ∈ S, (∀ j, 0 < s j) ∧ (s 0, ∑ j, s j) ∈ D ∧ ∀ i, ∃ j, markTime s j ∈ V i

/-- The first gap is at most `η` and the total delay is within `ε` of `L`. -/
def Admissible (L η ε : ℝ) (D : Set (ℝ × ℝ)) : Prop := ∀ p ∈ D, p.1 ≤ η ∧ |p.2 - L| < ε

/-- A clear set stays clear when it gets smaller. -/
theorem Clear.mono {r : ℕ} {V : Fin r → Set ℝ} {D : Set (ℝ × ℝ)} {S S' : Set (Fin (m + 2) → ℝ)}
    (h : Clear V D S) (hS : S' ⊆ S) : Clear V D S' := fun s hs => h s (hS hs)

/-- A smooth weight with positive delays that is, near every visited tuple, the law times the
base weight for the passing rays and zero for the other rays. -/
structure RaySection.Realizes (X : RaySection v L) (ε : ℝ) (Φ : (Fin (m + 2) → ℝ) → ℝ)
    (w : MarkedPoint (m + 1) → ℝ) : Prop where
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ w
  /-- Compact support. -/
  compact : HasCompactSupport w
  /-- Positive delays. -/
  gap : ∀ z ∈ tsupport w, ∀ j, 0 < z.2 j
  /-- The total delay is near `L`. -/
  window : ∀ z ∈ tsupport w, |∑ j, z.2 j - L| < ε
  /-- The weight near the tuples of the passing rays. -/
  passing : ∀ (z : MarkedPoint (m + 1)) (y : Path), y ∈ X.passing → PeriodicTrace.Visits y z →
    ∑ j, z.2 j = L → w =ᶠ[𝓝 z] fun u => Φ u.2 * X.base (firstTwo u)
  /-- The weight near the tuples of the other rays. -/
  other : ∀ (z : MarkedPoint (m + 1)) (y : Path), y ∈ X.other → PeriodicTrace.Visits y z →
    ∑ j, z.2 j = L → w =ᶠ[𝓝 z] 0

/-- Rapid decay is preserved by a change of sign. -/
theorem rapidDecay_neg {f : ℝ → ℂ} (h : RapidDecay f) : RapidDecay fun k => -f k := fun N => by
  obtain ⟨C, hC⟩ := h N
  exact ⟨C, by simpa only [norm_neg] using hC⟩

/-- Rapid decay depends only on the values. -/
theorem rapidDecay_of_eq {f g : ℝ → ℂ} (h : RapidDecay f) (he : ∀ k, f k = g k) :
    RapidDecay g := by
  rwa [← funext he]

/-- The support of a difference lies in the union of the supports. -/
theorem tsupport_sub_subset {E : Type*} [TopologicalSpace E] (w w' : E → ℝ) :
    tsupport (fun z => w z - w' z) ⊆ tsupport w ∪ tsupport w' := by
  refine closure_minimal (fun z hz => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
  by_contra h
  rw [mem_union, not_or] at h
  apply hz
  simp [image_eq_zero_of_notMem_tsupport h.1, image_eq_zero_of_notMem_tsupport h.2]

/-- A real weight as a complex joint test. -/
theorem jointTest_ofReal {w : MarkedPoint m → ℝ} (h : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) : JointTest fun z => ((w z : ℝ) : ℂ) :=
  ⟨Complex.ofRealCLM.contDiff.comp h, hc.comp_left (g := Complex.ofReal) rfl⟩

/-- The Dirichlet trace of a difference of weights. -/
theorem dirichletTrace_sub (B : DirichletEigenbasis (tetrahedronInterior v))
    {w w' : MarkedPoint m → ℝ} (h : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (h' : ContDiff ℝ ∞ w') (hc' : HasCompactSupport w') (k : ℝ) :
    dirichletTrace B (fun z => w z - w' z) k = dirichletTrace B w k - dirichletTrace B w' k := by
  have h1 := cyclicTrace_add (orthonormal_eigenModes B) (cubicGrowth_eigenFrequency B)
    ((jointTest_ofReal h hc).sub (jointTest_ofReal h' hc')) (jointTest_ofReal h' hc') k
  simp only [sub_add_cancel] at h1
  unfold dirichletTrace
  rw [h1]
  simp

/-- The Dirichlet trace of a finite sum of weights. -/
theorem dirichletTrace_sum (B : DirichletEigenbasis (tetrahedronInterior v)) {ι : Type*}
    (T : Finset ι) {w : ι → MarkedPoint m → ℝ} (h : ∀ i ∈ T, ContDiff ℝ ∞ (w i))
    (hc : ∀ i ∈ T, HasCompactSupport (w i)) (k : ℝ) :
    dirichletTrace B (fun z => ∑ i ∈ T, w i z) k = ∑ i ∈ T, dirichletTrace B (w i) k := by
  have h1 := (cyclicTrace_sum (orthonormal_eigenModes B) (cubicGrowth_eigenFrequency B) T
    (fun i z => ((w i z : ℝ) : ℂ)) (fun i hi => jointTest_ofReal (h i hi) (hc i hi)) k).2
  unfold dirichletTrace
  rw [← h1]
  congr 1
  funext z
  push_cast
  rfl

/-- The modes of an eigenbasis vanish off the open tetrahedron. -/
theorem carriedBy_eigenModes (B : DirichletEigenbasis (tetrahedronInterior v)) :
    CarriedBy (eigenModes B) (tetrahedronInterior v) := fun _ => physical_ae_zero _

/-- The periods within `ε` of `L` are equal to `L`. -/
def IsolatedPeriod (v : Fin 4 → Point) (L ε : ℝ) : Prop :=
  ∀ T ∈ Ioo (L - ε) (L + ε), (rays v T).Nonempty → T = L

/-- The visited tuples in the support of a smooth weight decide the trace. -/
theorem rapidDecay_sub_of_eventuallyEq (forbidden : ForbiddenTrace) (hv : AffineIndependent ℝ v)
    (B : DirichletEigenbasis (tetrahedronInterior v)) {w w' : MarkedPoint m → ℝ}
    (h : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (h' : ContDiff ℝ ∞ w')
    (hc' : HasCompactSupport w') (hp : ∀ z ∈ tsupport w ∪ tsupport w', ∀ j, 0 < z.2 j)
    (he : ∀ z ∈ tsupport w ∪ tsupport w', ∀ y : Path, PeriodicRay v (∑ j, z.2 j) y → PeriodicTrace.Visits y z →
      w =ᶠ[𝓝 z] w') :
    RapidDecay fun k => dirichletTrace B w k - dirichletTrace B w' k := by
  have hs := tsupport_sub_subset w w'
  have h1 := forbidden v hv B m (fun z => w z - w' z) (h.sub h') (hc.sub hc')
    (fun z hz => hp z (hs hz)) (fun z hz y hy hvis => by
      have h2 : (fun z => w z - w' z) =ᶠ[𝓝 z] 0 := by
        filter_upwards [he z (hs hz) y hy hvis] with u hu
        simp [hu]
      exact notMem_tsupport_iff_eventuallyEq.mpr h2 hz)
  exact (funext fun k => dirichletTrace_sub B h hc h' hc' k) ▸ h1

/-- Two weights for the same law have the same trace up to rapid decay. -/
theorem RaySection.Realizes.rapidDecay_sub {X : RaySection v L} (forbidden : ForbiddenTrace)
    (hv : AffineIndependent ℝ v) (B : DirichletEigenbasis (tetrahedronInterior v)) {ε : ℝ}
    (hiso : IsolatedPeriod v L ε) {Φ : (Fin (m + 2) → ℝ) → ℝ} {w w' : MarkedPoint (m + 1) → ℝ}
    (h : X.Realizes ε Φ w) (h' : X.Realizes ε Φ w') :
    RapidDecay fun k => dirichletTrace B w k - dirichletTrace B w' k := by
  refine rapidDecay_sub_of_eventuallyEq forbidden hv B h.smooth h.compact h'.smooth h'.compact
    (fun z hz => hz.elim (h.gap z) (h'.gap z)) fun z hz y hy hvis => ?_
  have hw : |∑ j, z.2 j - L| < ε := hz.elim (h.window z) (h'.window z)
  have hT : ∑ j, z.2 j = L := by
    refine hiso _ ?_ ⟨y, hy⟩
    rw [abs_lt] at hw
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hy' : y ∈ rays v L := by
    rw [← hT]
    exact hy
  rcases X.cover hy' with hp | ho
  · exact (h.passing z y hp hvis hT).trans (h'.passing z y hp hvis hT).symm
  · exact (h.other z y ho hvis hT).trans (h'.other z y ho hvis hT).symm

/-- A smooth cutoff in positions and delays that is one near the relevant tuples of the passing
rays and zero near those of the other rays. -/
structure RaySection.Cutoff (X : RaySection v L) (S : Set (Fin (m + 2) → ℝ))
    (c : MarkedPoint (m + 1) → ℝ) : Prop where
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ c
  /-- Compact support. -/
  compact : HasCompactSupport c
  /-- One near the tuples of the passing rays. -/
  one : ∀ (z : MarkedPoint (m + 1)) (y : Path), y ∈ X.passing → PeriodicTrace.Visits y z → z.2 ∈ S →
    ∑ j, z.2 j = L → firstTwo z ∈ tsupport X.base → c =ᶠ[𝓝 z] 1
  /-- Zero near the tuples of the other rays. -/
  zero : ∀ (z : MarkedPoint (m + 1)) (y : Path), y ∈ X.other → PeriodicTrace.Visits y z → z.2 ∈ S →
    ∑ j, z.2 j = L → firstTwo z ∈ tsupport X.base → c =ᶠ[𝓝 z] 0

/-- The first two positions of a visited tuple. -/
theorem Visits.firstTwo {y : Path} {z : MarkedPoint (m + 1)} (h : PeriodicTrace.Visits y z) :
    firstTwo z = (y 0, y (z.2 0)) := by
  have h0 : markTime z.2 0 = 0 :=
    Finset.sum_eq_zero fun i hi => absurd (Finset.mem_Iio.mp hi) (Fin.not_lt_zero i)
  have h1 : markTime z.2 1 = z.2 0 := by
    have : Finset.Iio (1 : Fin (m + 2)) = {0} := by
      ext l
      rw [Finset.mem_Iio, Finset.mem_singleton]
      exact Fin.lt_one_iff l
    rw [markTime, this, Finset.sum_singleton]
  rw [ImageEvaluation.firstTwo, h 0, h 1, h0, h1]

/-- On a clear compact set of delays a separated section has a cutoff. -/
theorem RaySection.exists_cutoff (X : RaySection v L) {r : ℕ} {V : Fin r → Set ℝ} {η ε : ℝ}
    (hsep : X.Separates V η) {D : Set (ℝ × ℝ)} (hD : Admissible L η ε D)
    {S : Set (Fin (m + 2) → ℝ)} (hS : IsCompact S) (hc : Clear V D S) : ∃ c, X.Cutoff S c := by
  have hb : IsClosed (firstTwo ⁻¹' tsupport X.base : Set (MarkedPoint (m + 1))) :=
    (isClosed_tsupport _).preimage contDiff_firstTwo.continuous
  have h1 := (isCompact_closedTuples X.compact_passing L hS).inter_right hb
  have h2 := ((isCompact_closedTuples X.compact_other L hS).inter_right hb).isClosed
  have hd : Disjoint (closedTuples X.passing L S ∩ firstTwo ⁻¹' tsupport X.base)
      (closedTuples X.other L S ∩ firstTwo ⁻¹' tsupport X.base) := by
    rw [disjoint_left]
    rintro z ⟨⟨hs, hT, y, hy, hvis⟩, hb1⟩ ⟨⟨_, _, y', hy', hvis'⟩, _⟩
    obtain ⟨hgap, hp, hit⟩ := hc _ hs
    have g1 := Visits.firstTwo hvis
    have g2 := Visits.firstTwo hvis'
    have g3 := Prod.ext_iff.mp (g1.symm.trans g2)
    refine hsep y hy y' hy' (z.2 0) ⟨(hgap 0).le, (hD _ hp).1⟩ g3.1 g3.2 (fun i => ?_) (g1 ▸ hb1)
    obtain ⟨j, hj⟩ := hit i
    exact ⟨_, hj, (hvis j).symm.trans (hvis' j)⟩
  obtain ⟨c, h3, h4, h5, h6⟩ := exists_smooth_selector h1 h2 hd
  exact ⟨c, h3, h4, fun z y hy hvis hs hT hb1 => h5 z ⟨⟨hs, hT, y, hy, hvis⟩, hb1⟩,
    fun z y hy hvis hs hT hb1 => h6 z ⟨⟨hs, hT, y, hy, hvis⟩, hb1⟩⟩

/-- The law times the base weight times a cutoff is a weight for the law. -/
theorem RaySection.Cutoff.realizes {X : RaySection v L} {S : Set (Fin (m + 2) → ℝ)}
    {c : MarkedPoint (m + 1) → ℝ} (hc : X.Cutoff S c) {r : ℕ} {V : Fin r → Set ℝ} {η ε : ℝ}
    {D : Set (ℝ × ℝ)} (hD : Admissible L η ε D) (hS : Clear V D S) {Φ : (Fin (m + 2) → ℝ) → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hs : tsupport Φ ⊆ S) :
    X.Realizes ε Φ fun z => Φ z.2 * X.base (firstTwo z) * c z := by
  have hsup : ∀ z ∈ tsupport (fun z : MarkedPoint (m + 1) =>
      Φ z.2 * X.base (firstTwo z) * c z), z.2 ∈ tsupport Φ := by
    intro z hz
    have h1 : tsupport (fun z : MarkedPoint (m + 1) => Φ z.2 * X.base (firstTwo z) * c z) ⊆
        Prod.snd ⁻¹' tsupport Φ := by
      refine closure_minimal (fun u hu => ?_) ((isClosed_tsupport _).preimage continuous_snd)
      refine subset_tsupport _ fun h0 => hu ?_
      simp [h0]
    exact h1 hz
  have hzero (z : MarkedPoint (m + 1)) (h : ¬ (z.2 ∈ S ∧ firstTwo z ∈ tsupport X.base)) :
      (fun u : MarkedPoint (m + 1) => Φ u.2 * X.base (firstTwo u)) =ᶠ[𝓝 z] 0 := by
    rcases not_and_or.mp h with h | h
    · have h1 : Φ =ᶠ[𝓝 z.2] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h2 => h (hs h2)
      filter_upwards [continuous_snd.continuousAt.eventually h1] with u hu
      simp only [hu, Pi.zero_apply, zero_mul]
    · have h1 : X.base =ᶠ[𝓝 (firstTwo z)] 0 := notMem_tsupport_iff_eventuallyEq.mp h
      filter_upwards [contDiff_firstTwo.continuous.continuousAt.eventually h1] with u hu
      simp only [hu, Pi.zero_apply, mul_zero]
  refine ⟨((hΦ.comp contDiff_snd).mul (X.smooth_base.comp contDiff_firstTwo)).mul hc.smooth,
    hc.compact.mul_left, fun z hz => (hS _ (hs (hsup z hz))).1,
    fun z hz => (hD _ (hS _ (hs (hsup z hz))).2.1).2, fun z y hy hvis hT => ?_,
    fun z y hy hvis hT => ?_⟩
  · by_cases h : z.2 ∈ S ∧ firstTwo z ∈ tsupport X.base
    · filter_upwards [hc.one z y hy hvis h.1 hT h.2] with u hu
      simp only [hu, Pi.one_apply, mul_one]
    · filter_upwards [hzero z h] with u hu
      simp only [hu, Pi.zero_apply, zero_mul]
  · by_cases h : z.2 ∈ S ∧ firstTwo z ∈ tsupport X.base
    · filter_upwards [hc.zero z y hy hvis h.1 hT h.2] with u hu
      simp only [hu, Pi.zero_apply, mul_zero]
    · filter_upwards [hzero z h] with u hu
      simp only [hu, Pi.zero_apply, zero_mul]

/-- The closed tetrahedron is bounded, and so is its interior. -/
theorem exists_inside_ball (hv : AffineIndependent ℝ v) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ x, Inside v x → ‖x‖ ≤ R) ∧
      ∀ x ∈ (tetrahedronInterior v : Set Point), ‖x‖ ≤ R := by
  have h1 : IsCompact {x : Point | Inside v x} := by
    rw [show {x : Point | Inside v x} = (tetrahedron hv).closedInterior from
      Set.ext fun _ => inside_iff_mem_simplex hv]
    exact Affine.Simplex.isCompact_closedInterior _
  obtain ⟨R, hR⟩ := h1.isBounded.exists_norm_le
  obtain ⟨R', hR'⟩ := (isBounded_tetrahedronInterior v).exists_norm_le
  exact ⟨max (max R R') 0, le_max_right _ _,
    fun x hx => (hR x hx).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun x hx => (hR' x hx).trans ((le_max_right _ _).trans (le_max_left _ _))⟩

/-- The second mark stays in place when a mark after it is removed. -/
theorem succAbove_one {i : Fin (m + 2)} (hi : i ≠ 0) : i.succ.succAbove 1 = 1 := by
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · rw [Fin.lt_def]
    simp only [Fin.val_castSucc, Fin.val_one, Fin.val_succ]
    have := Fin.val_ne_zero_iff.mpr hi
    omega

/-- The first two positions stay in place when a mark after them is removed. -/
theorem firstTwo_dropMark {i : Fin (m + 2)} (hi : i ≠ 0) (z : MarkedPoint (m + 2)) :
    firstTwo (dropMark i z) = firstTwo z := by
  simp only [firstTwo, dropMark, Fin.removeNth, succAbove_one hi, succAbove_zero]

/-- Removal of a mark after the first two, when the other marks still distinguish the passing
rays from the other rays: the trace does not change up to rapid decay, and the law of the
delays is merged. -/
theorem RaySection.rapidDecay_removeMark (X : RaySection v L) (forbidden : ForbiddenTrace)
    (hv : AffineIndependent ℝ v) (B : DirichletEigenbasis (tetrahedronInterior v)) {ε : ℝ}
    (hiso : IsolatedPeriod v L ε) {r : ℕ} {V : Fin r → Set ℝ} {η : ℝ} (hsep : X.Separates V η)
    {D : Set (ℝ × ℝ)} (hD : Admissible L η ε D)
    {i : Fin (m + 2)} (hi : i ≠ 0) {Φ : (Fin (m + 3) → ℝ) → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hc : HasCompactSupport Φ) (hpos : ∀ s ∈ tsupport Φ, ∀ j, 0 < s j)
    (hclear : Clear V D (joinDelay i '' tsupport Φ)) {w : MarkedPoint (m + 2) → ℝ}
    {w' : MarkedPoint (m + 1) → ℝ} (h : X.Realizes ε Φ w)
    (h' : X.Realizes ε (mergeLaw i Φ) w') :
    RapidDecay fun k => dirichletTrace B w k - dirichletTrace B w' k := by
  obtain ⟨c, hcut⟩ := X.exists_cutoff hsep hD (hc.isCompact.image (continuous_joinDelay i)) hclear
  have h0 := hcut.realizes hD hclear (contDiff_mergeLaw i hΦ hc) (tsupport_mergeLaw i hc)
  obtain ⟨R, hR0, hR1, hR2⟩ := exists_inside_ball hv
  obtain ⟨χ, hχ, hχc, hχ1, _⟩ := exists_smooth_selector (isCompact_closedBall (0 : Point) R)
    (isClosed_empty (X := Point)) (disjoint_empty _)
  let W : MarkedPoint (m + 2) → ℝ := fun z =>
    Φ z.2 * X.base (firstTwo z) * c (dropMark i z) * χ (z.1 i.succ)
  have hW : ContDiff ℝ ∞ W :=
    (((hΦ.comp contDiff_snd).mul (X.smooth_base.comp contDiff_firstTwo)).mul
      (hcut.smooth.comp (contDiff_dropMark i))).mul (hχ.comp (by fun_prop))
  have hWs (z) (hz : W z ≠ 0) :
      z.2 ∈ tsupport Φ ∧ dropMark i z ∈ tsupport c ∧ z.1 i.succ ∈ tsupport χ := by
    refine ⟨?_, ?_, ?_⟩ <;> refine subset_tsupport _ fun h0 => hz ?_ <;> simp [W, h0]
  have hWc : HasCompactSupport W := by
    let T : Set (MarkedPoint (m + 2)) :=
      (fun q : (Point × MarkedPoint (m + 1)) × (Fin (m + 3) → ℝ) =>
        (((i.succ.insertNth q.1.1 q.1.2.1 : Fin (m + 3) → Point), q.2) : MarkedPoint (m + 2))) ''
        ((tsupport χ ×ˢ tsupport c) ×ˢ tsupport Φ)
    have hT : IsCompact T := by
      refine ((hχc.isCompact.prod hcut.compact.isCompact).prod hc.isCompact).image ?_
      exact Continuous.prodMk (Continuous.finInsertNth i.succ (by fun_prop) (by fun_prop))
        continuous_snd
    refine HasCompactSupport.intro hT fun z hz => ?_
    by_contra hne
    obtain ⟨g1, g2, g3⟩ := hWs z hne
    exact hz ⟨((z.1 i.succ, dropMark i z), z.2), ⟨⟨g3, g2⟩, g1⟩, by simp [dropMark]⟩
  have hWsup : ∀ z ∈ tsupport W, z.2 ∈ tsupport Φ := by
    have h1 : tsupport W ⊆ Prod.snd ⁻¹' tsupport Φ :=
      closure_minimal (fun u hu => (hWs u hu).1) ((isClosed_tsupport _).preimage continuous_snd)
    exact h1
  have hχv {z : MarkedPoint (m + 2)} {y : Path} (hy : y ∈ rays v L) (hvis : PeriodicTrace.Visits y z) :
      ∀ᶠ u : MarkedPoint (m + 2) in 𝓝 z, χ (u.1 i.succ) = 1 := by
    have hin : z.1 i.succ ∈ Metric.closedBall (0 : Point) R := by
      rw [mem_closedBall_zero_iff, hvis i.succ]
      exact hR1 _ (PeriodicRay.inside hy _)
    have hcont : Tendsto (fun u : MarkedPoint (m + 2) => u.1 i.succ) (𝓝 z) (𝓝 (z.1 i.succ)) :=
      ((continuous_apply i.succ).comp continuous_fst).continuousAt
    exact hcont.eventually (hχ1 _ hin)
  have hWr : X.Realizes ε Φ W := by
    have hzero (z : MarkedPoint (m + 2)) (hn : ¬ (z.2 ∈ tsupport Φ ∧
        firstTwo z ∈ tsupport X.base)) :
        (fun u : MarkedPoint (m + 2) => Φ u.2 * X.base (firstTwo u)) =ᶠ[𝓝 z] 0 := by
      rcases not_and_or.mp hn with hn | hn
      · have h1 : Φ =ᶠ[𝓝 z.2] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
        filter_upwards [continuous_snd.continuousAt.eventually h1] with u hu
        simp only [hu, Pi.zero_apply, zero_mul]
      · have h1 : X.base =ᶠ[𝓝 (firstTwo z)] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
        filter_upwards [contDiff_firstTwo.continuous.continuousAt.eventually h1] with u hu
        simp only [hu, Pi.zero_apply, mul_zero]
    have hdrop (z : MarkedPoint (m + 2)) :
        Tendsto (dropMark (m := m + 1) i) (𝓝 z) (𝓝 (dropMark i z)) :=
      (contDiff_dropMark i).continuous.continuousAt
    refine ⟨hW, hWc, fun z hz => hpos _ (hWsup z hz), fun z hz => ?_, fun z y hy hvis hT => ?_,
      fun z y hy hvis hT => ?_⟩
    · have := (hD _ (hclear _ (mem_image_of_mem _ (hWsup z hz))).2.1).2
      rwa [sum_joinDelay] at this
    · by_cases hn : z.2 ∈ tsupport Φ ∧ firstTwo z ∈ tsupport X.base
      · have h1 := hcut.one (dropMark i z) y hy (Visits.dropMark hvis i)
          (mem_image_of_mem _ hn.1) (by rw [← hT]; exact sum_joinDelay i z.2)
          (by rw [firstTwo_dropMark hi]; exact hn.2)
        filter_upwards [(hdrop z).eventually h1, hχv (X.passing_subset hy) hvis] with u hu hu'
        simp only [W, hu, hu', Pi.one_apply, mul_one]
      · filter_upwards [hzero z hn] with u hu
        simp only [W, hu, Pi.zero_apply, zero_mul]
    · by_cases hn : z.2 ∈ tsupport Φ ∧ firstTwo z ∈ tsupport X.base
      · have h1 := hcut.zero (dropMark i z) y hy (Visits.dropMark hvis i)
          (mem_image_of_mem _ hn.1) (by rw [← hT]; exact sum_joinDelay i z.2)
          (by rw [firstTwo_dropMark hi]; exact hn.2)
        filter_upwards [(hdrop z).eventually h1] with u hu
        simp only [W, hu, Pi.zero_apply, mul_zero, zero_mul]
      · filter_upwards [hzero z hn] with u hu
        simp only [W, hu, Pi.zero_apply, zero_mul]
  have hχ0 (x : Point) (hx : ‖x‖ ≤ R) : χ x = 1 :=
    (hχ1 x (mem_closedBall_zero_iff.mpr hx)).self_of_nhds
  have hexact (k : ℝ) : dirichletTrace B W k = dirichletTrace B
      (fun z => mergeLaw i Φ z.2 * X.base (firstTwo z) * c z) k := by
    have hind : ∀ z : MarkedPoint (m + 2), (∀ j, z.1 j ∈ (tetrahedronInterior v : Set Point)) →
        ((W z : ℝ) : ℂ) = ((W (i.succ.insertNth 0 (i.succ.removeNth z.1), z.2) : ℝ) : ℂ) := by
      intro z hz
      have h1 : firstTwo ((i.succ.insertNth 0 (i.succ.removeNth z.1), z.2) :
          MarkedPoint (m + 2)) = firstTwo z := by
        rw [← firstTwo_dropMark hi, ← firstTwo_dropMark hi z]
        simp [dropMark]
      have h2 : dropMark i ((i.succ.insertNth 0 (i.succ.removeNth z.1), z.2) :
          MarkedPoint (m + 2)) = dropMark i z := by
        simp [dropMark]
      have h3 : χ (0 : Point) = 1 := hχ0 0 (by simpa using hR0)
      simp only [W, h1, h2, Fin.insertNth_apply_same, h3, hχ0 _ (hR2 _ (hz i.succ))]
    rw [dirichletTrace, cyclicTrace_removeMark (orthonormal_eigenModes B) (carriedBy_eigenModes B)
      (jointTest_ofReal hW hWc) i hind k, dirichletTrace]
    congr 1
    funext z
    have h1 (t : ℝ) : firstTwo (insertMark i 0 (z, t)) = firstTwo z := by
      rw [← firstTwo_dropMark hi]
      simp [dropMark, insertMark, joinDelay_splitDelay]
    have h2 (t : ℝ) : dropMark i (insertMark i 0 (z, t)) = z := by
      simp [dropMark, insertMark, joinDelay_splitDelay]
    have h3 (t : ℝ) : χ ((insertMark i 0 (z, t)).1 i.succ) = 1 := by
      simp only [insertMark, Fin.insertNth_apply_same]
      exact hχ0 0 (by simpa using hR0)
    simp only [removeMark, W, h1, h2, h3, mul_one]
    push_cast
    rw [integral_mul_const, integral_mul_const, ofReal_mergeLaw]
    rfl
  have h1 := rapidDecay_neg (hWr.rapidDecay_sub forbidden hv B hiso h)
  have h2 := h0.rapidDecay_sub forbidden hv B hiso h'
  refine rapidDecay_of_eq (h1.add h2) fun k => ?_
  simp only [hexact]
  ring

end HearingTetrahedra.Wave.ImageEvaluation
