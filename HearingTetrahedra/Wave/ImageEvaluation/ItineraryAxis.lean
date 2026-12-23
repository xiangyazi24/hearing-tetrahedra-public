import HearingTetrahedra.Wave.ImageEvaluation.OrbitNormalForm
import HearingTetrahedra.Wave.ImageEvaluation.UnfoldedChain

/-!
# Closed orbits that are unfolded by images

An itinerary of a directed orbit consists of places in the interior of the tetrahedron and of a
finite reflection group for every gap between consecutive places, such that one group element
unfolds the orbit in the gap to a straight segment. The orbit is the axis of a motion. If the
only directions fixed by the linear part of this motion are the multiples of the direction of
the orbit, tuples of marks that are unfolded to a closed line lie on the axis.
-/

noncomputable section

open Filter MeasureTheory Set Module TopologicalSpace
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m q : ℕ} {v : Fin 4 → Point} {L : ℝ}

/-- The durations of the gaps between the places of an orbit. -/
def gapDuration (L : ℝ) (a : Fin q → ℝ) : Fin (q + 2) → ℝ := delayPoint a (0, L)

/-- Reflection groups for the gaps between consecutive places of an orbit. -/
structure GapGroups (O : DirectedOrbit v L) (a : Fin q → ℝ) where
  /-- The reflection group of each gap. -/
  group : Fin (q + 2) → ImageGroup
  /-- The chambers of the groups. -/
  chamber : Fin (q + 2) → Opens Point
  /-- The chambers are fundamental domains whose walls are mirrors. -/
  isChamber : ∀ j, IsChamber (group j) (chamber j)
  /-- The placements of the groups. -/
  place : Fin (q + 2) → Point ≃ᵃⁱ[ℝ] Point
  /-- The regions of agreement. -/
  region : Fin (q + 2) → Set Point
  /-- The regions are open. -/
  isOpen : ∀ j, IsOpen (region j)
  /-- The placed chamber agrees with the tetrahedron in the region. -/
  agree : ∀ j, (tetrahedronInterior v : Set Point) ∩ region j =
    place j ⁻¹' (group j).chamber ∩ region j
  /-- The region contains all points that are reached during the gap. -/
  reach : ∀ j, Metric.closedBall (O.path (placeTime L a j)) (gapDuration L a j) ⊆ region j
  /-- The places are interior points. -/
  inside : ∀ j, O.path (placeTime L a j) ∈ (tetrahedronInterior v : Set Point)
  /-- The next place lies in the region. -/
  next : ∀ j, O.path (placeTime L a (j + 1)) ∈ region j

/-- No choice of group elements unfolds the orbit: every choice changes the length of a gap. -/
def GapGroups.NotUnfolded {O : DirectedOrbit v L} {a : Fin q → ℝ} (I : GapGroups O a) : Prop :=
  ∀ γ : ∀ j, (I.group j).Element, ∃ j, dist (O.path (placeTime L a j))
    (imageMotion (I.group j) (I.place j) (γ j) (O.path (placeTime L a (j + 1)))) ≠
      gapDuration L a j

/-- Reflection groups for the gaps between consecutive places of an orbit, with one choice of
group elements that unfolds the orbit to a straight line. -/
structure ImageItinerary (O : DirectedOrbit v L) (a : Fin q → ℝ) extends GapGroups O a where
  /-- The group element that unfolds the gap. -/
  element : ∀ j, (group j).Element
  /-- The direction of the orbit at each place. -/
  dir : Fin (q + 2) → Point
  /-- The directions are unit vectors. -/
  norm_dir : ∀ j, ‖dir j‖ = 1
  /-- The direction at the first place. -/
  dir_zero : dir 0 = O.dir
  /-- The direction at the second place. -/
  dir_one : dir 1 = O.dir
  /-- The unfolded gap is a straight segment. -/
  unfold : ∀ j, imageMotion (group j) (place j) (element j)
    (O.path (placeTime L a (j + 1))) = O.path (placeTime L a j) + gapDuration L a j • dir j
  /-- The directions of consecutive gaps correspond. -/
  turn : ∀ j, (imageMotion (group j) (place j) (element j)).linearIsometryEquiv
    (dir (j + 1)) = dir j
  /-- No other group element gives a segment of the same length. -/
  unique : ∀ j γ, dist (O.path (placeTime L a j)) (imageMotion (group j) (place j) γ
    (O.path (placeTime L a (j + 1)))) = gapDuration L a j → γ = element j
  /-- The time during which the orbit is straight at each place. -/
  radius : ℝ
  /-- This time is positive. -/
  radius_pos : 0 < radius
  /-- The orbit is straight at each place. -/
  straight : ∀ j u, |u| < radius →
    O.path (placeTime L a j + u) = O.path (placeTime L a j) + u • dir j

namespace ImageItinerary

variable {O : DirectedOrbit v L} {a : Fin q → ℝ}

/-- The motions of the marks that unfold the orbit. -/
def motion (I : ImageItinerary O a) : Fin (q + 2) → Point ≃ᵃⁱ[ℝ] Point :=
  chainMotion I.group I.place I.element

/-- The orbit is an isolated axis: only the multiples of its direction are fixed by the linear
part of the motion along the orbit. -/
def Isolated (I : ImageItinerary O a) : Prop :=
  ∀ x : Fin (q + 2) → Point, (∀ j, (I.motion j).linearIsometryEquiv (x (j + 1)) = x j) →
    ∃ c : ℝ, x = c • I.dir

/-- The places with the durations are unfolded to the axis. -/
theorem unfoldsAlong (I : ImageItinerary O a) :
    UnfoldsAlong I.motion I.dir (fun j => O.path (placeTime L a j), gapDuration L a) := fun j =>
  ⟨I.norm_dir j, by
    change imageMotion (I.group j) (I.place j) (I.element j) _ - _ = _
    rw [I.unfold j, add_sub_cancel_left], I.turn j⟩

/-- The length of the axis is the period. -/
theorem lineLength_eq (I : ImageItinerary O a) : lineLength I.motion I.dir = L := by
  rw [← sum_delay_eq_length I.unfoldsAlong]
  exact sum_delayPoint a (0, L)

end ImageItinerary

/-- Tuples that are unfolded to a closed line with the same directions as an isolated axis lie on
this axis, and the shifts along the axis change by the differences of the durations. -/
theorem mem_line_of_unfoldsAlong {M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point} {ν : Fin (m + 1) → Point}
    (hiso : ∀ x : Fin (m + 1) → Point, (∀ j, (M j).linearIsometryEquiv (x (j + 1)) = x j) →
      ∃ c : ℝ, x = c • ν) {z y : MarkedPoint m} (hz : UnfoldsAlong M ν z)
    (hy : UnfoldsAlong M ν y) : ∃ τ : Fin (m + 1) → ℝ, (∀ j, z.1 j = y.1 j + τ j • ν j) ∧
      ∀ j, τ (j + 1) = τ j + (z.2 j - y.2 j) := by
  let τ (j : Fin (m + 1)) : ℝ := ⟪z.1 j - y.1 j, ν j⟫
  have hν (j) : ‖ν j‖ = 1 := (hz j).1
  have h1 (j) : (M j).linearIsometryEquiv (z.1 (j + 1) - y.1 (j + 1)) =
      z.1 j - y.1 j + (z.2 j - y.2 j) • ν j := by
    have h2 := (hz j).2.1
    have h3 := (hy j).2.1
    rw [gapVector, motion_apply (M j)] at h2 h3
    rw [map_sub, sub_smul, ← h2, ← h3]
    abel
  have hτ (j) : τ (j + 1) = τ j + (z.2 j - y.2 j) := by
    change ⟪z.1 (j + 1) - y.1 (j + 1), ν (j + 1)⟫ = ⟪z.1 j - y.1 j, ν j⟫ + _
    rw [← LinearIsometryEquiv.inner_map_map (M j).linearIsometryEquiv, h1, (hz j).2.2,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
    ring
  refine ⟨τ, ?_, hτ⟩
  obtain ⟨c, hc⟩ := hiso (fun j => z.1 j - y.1 j - τ j • ν j) fun j => by
    rw [map_sub, map_smul, h1, (hz j).2.2, hτ, add_smul]
    abel
  have h4 (j) : z.1 j - y.1 j - τ j • ν j = c • ν j := congrFun hc j
  have h5 : c = 0 := by
    have h6 := congrArg (fun x => ⟪x, ν 0⟫) (h4 0)
    simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, τ] at h6
    linarith
  intro j
  have h7 := h4 j
  rw [h5, zero_smul] at h7
  rw [← sub_eq_zero, ← h7]
  abel

/-- The shifts along the axis differ little if all durations differ little. -/
theorem shift_sub_le {τ s d : Fin (m + 1) → ℝ} {A : ℝ}
    (hτ : ∀ j, τ (j + 1) = τ j + (s j - d j)) (h : ∀ j, |s j - d j| ≤ A) (j : Fin (m + 1)) :
    |τ j - τ 0| ≤ (m + 1) * A := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (h 0)
  have h1 : ∀ (n : ℕ) (hn : n < m + 1), |τ ⟨n, hn⟩ - τ 0| ≤ n * A := by
    intro n
    induction n with
    | zero =>
      intro hn
      change |τ 0 - τ 0| ≤ _
      simp
    | succ n ih =>
      intro hn
      have hn' : n < m + 1 := by omega
      have h2 : (⟨n, hn'⟩ : Fin (m + 1)) + 1 = ⟨n + 1, hn⟩ := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; change n < m; omega)]
      rw [← h2, hτ]
      have h3 := abs_add_le (τ ⟨n, hn'⟩ - τ 0) (s ⟨n, hn'⟩ - d ⟨n, hn'⟩)
      have h4 : τ ⟨n, hn'⟩ + (s ⟨n, hn'⟩ - d ⟨n, hn'⟩) - τ 0 =
          τ ⟨n, hn'⟩ - τ 0 + (s ⟨n, hn'⟩ - d ⟨n, hn'⟩) := by ring
      rw [h4]
      push_cast
      linarith [ih hn', h ⟨n, hn'⟩]
  refine (h1 j j.isLt).trans ?_
  have h5 : (j : ℝ) ≤ m + 1 := by exact_mod_cast j.isLt.le
  exact mul_le_mul_of_nonneg_right h5 hA

/-- The delays in the support of a product law are close to the durations of the gaps. -/
theorem productLaw_delays {g : ℝ × ℝ → ℝ} {κ : Fin q → ℝ → ℝ} {a : Fin q → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hg : tsupport g ⊆ Ioo 0 Δ ×ˢ Ioo (L - Δ) (L + Δ))
    (hκ : ∀ l, tsupport (κ l) ⊆ Metric.closedBall (a l) Δ) {s : Fin (q + 2) → ℝ}
    (hs : s ∈ tsupport (productLaw g κ)) :
    0 < s 0 ∧ L - Δ < ∑ j, s j ∧ ∀ j, |s j - gapDuration L a j| ≤ (q + 3) * Δ := by
  have h1 : IsClosed {s : Fin (q + 2) → ℝ | (s 0, ∑ j, s j) ∈ tsupport g ∧
      ∀ l : Fin q, s l.succ.succ ∈ tsupport (κ l)} := by
    have h2 : {s : Fin (q + 2) → ℝ | ∀ l : Fin q, s l.succ.succ ∈ tsupport (κ l)} =
        ⋂ l : Fin q, {s | s l.succ.succ ∈ tsupport (κ l)} := by
      ext s
      simp
    have h2' : IsClosed {s : Fin (q + 2) → ℝ | ∀ l : Fin q, s l.succ.succ ∈ tsupport (κ l)} := by
      rw [h2]
      exact isClosed_iInter fun l => (isClosed_tsupport _).preimage (continuous_apply _)
    exact IsClosed.inter ((isClosed_tsupport g).preimage (by fun_prop)) h2'
  have h3 := closure_minimal (fun s hs => ?_) h1 hs
  · obtain ⟨h4, h5⟩ := h3
    obtain ⟨h6, h7⟩ := hg h4
    have h8 (l : Fin q) : |s l.succ.succ - a l| ≤ Δ := by
      have := hκ l (h5 l)
      rwa [Metric.mem_closedBall, Real.dist_eq] at this
    have hq : 0 ≤ (q : ℝ) * Δ := by positivity
    refine ⟨h6.1, h7.1, fun j => ?_⟩
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) j
    · change |s 0 - 0| ≤ _
      rw [sub_zero, abs_of_pos h6.1]
      have := h6.2
      change s 0 < Δ at this
      nlinarith
    · have h9 : |∑ l : Fin q, (s l.succ.succ - a l)| ≤ q * Δ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => h8 l).trans ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h10 : ∑ j, s j = s 0 + (s (Fin.succ 0) + ∑ l : Fin q, s l.succ.succ) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h11 : gapDuration L a (Fin.succ 0) = L - 0 - ∑ l, a l := rfl
      rw [Finset.sum_sub_distrib] at h9
      have h12 := abs_le.mp h9
      have h13 := h6.1
      have h14 := h6.2
      have h15 := h7.1
      have h16 := h7.2
      change 0 < s 0 at h13
      change s 0 < Δ at h14
      change L - Δ < ∑ j, s j at h15
      change ∑ j, s j < L + Δ at h16
      rw [h11, abs_le]
      constructor <;> linarith [h12.1, h12.2]
    · have h9 : gapDuration L a l.succ.succ = a l := delayPoint_later a (0, L) l
      rw [h9]
      refine (h8 l).trans ?_
      nlinarith
  · have h4 := mul_ne_zero_iff.mp hs
    exact ⟨subset_tsupport _ h4.1, fun l =>
      subset_tsupport _ (Finset.prod_ne_zero_iff.mp h4.2 l (Finset.mem_univ l))⟩

end HearingTetrahedra.Wave.ImageEvaluation
