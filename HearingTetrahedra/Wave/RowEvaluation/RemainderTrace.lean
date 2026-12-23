import HearingTetrahedra.Wave.PeriodicTrace.ModelTrace
import HearingTetrahedra.Wave.ForbiddenTrace.ForbiddenTraceTheorem
import HearingTetrahedra.Wave.RowEvaluation.RemainderPieces

/-!
# The Dirichlet trace of the remainder as a sum of chains of images

A weight that agrees with the sum of the weights of the pieces near every closed tuple has, up
to rapid decay, the Dirichlet trace given by the chains of image models of the pieces.
-/

noncomputable section

open Filter Set
open scoped ContDiff Topology BigOperators
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {m : ℕ} {K₀ : Set Path} {Φ : MarkedPoint m → ℝ} {η δ d : ℝ}

/-- The weight of a piece is a test function. -/
theorem RemainderPiece.jointTest (P : RemainderPiece v m K₀ Φ η δ d) :
    JointTest fun z => ((P.u z : ℝ) : ℂ) :=
  ⟨Complex.ofRealCLM.contDiff.comp P.smooth,
    P.compact.comp_left (g := Complex.ofReal) Complex.ofReal_zero⟩

/-- One piece: the Dirichlet trace and the chain of the images of its gaps differ by a rapidly
decaying function. -/
theorem RemainderPiece.rapidDecay (P : RemainderPiece v m K₀ Φ η δ d) (hm : 1 ≤ m)
    (hη : 0 < η) (B : DirichletEigenbasis (tetrahedronInterior v)) :
    RapidDecay fun k => dirichletTrace B P.u k -
      chainTrace (fun j => placedGap (P.H j) (P.e j)) (fun z => ((P.u z : ℝ) : ℂ)) k := by
  have h := P.jointTest
  have h1 := rapidDecay_chain_sub_chain (m := m) hm (F := fun _ => eigenGap B)
    (G := fun j => placedGap (P.H j) (P.e j)) (fun _ => regular_eigenGap B)
    (fun j => (P.gapBall j).regular) h
    (C := fun j => Metric.closedBall (P.p j) (3 * P.r j / 4))
    (fun j => isCompact_closedBall _ _) (r := fun _ => η)
    (fun z hz i => by
      have hz' : P.u z ≠ 0 := fun h0 => hz (by rw [h0, Complex.ofReal_zero])
      have h2 := P.delay_mem z (subset_tsupport _ hz') i
      exact ⟨P.support z hz' i, h2.1.le, h2.2.le⟩)
    (fun j => (P.gapBall j).compare B _ (isCompact_closedBall _ _) η hη.le (by
      have hr := P.radius_pos j
      rw [cthickening_closedBall hη.le (by linarith)]
      exact (Metric.closedBall_subset_ball (by linarith)).trans (P.inner j)))
  simp only [chainTrace_eigenGap B h] at h1
  exact h1

/-- **The Dirichlet trace of the remainder.** Let `R` be a weight such that near every closed
tuple either `R = Φ` and the tuple is one of the family with delays in the set on which the pieces
add up to `Φ`, or `R` vanishes and so does the sum of the pieces. Then the Dirichlet trace of `R`
is, up to rapid decay, the sum of the chains of the pieces. -/
theorem rapidDecay_remainder_pieces (hv : AffineIndependent ℝ v) (hm : 1 ≤ m) (hη : 0 < η)
    (B : DirichletEigenbasis (tetrahedronInterior v)) {N : ℕ}
    (P : Fin N → RemainderPiece v m K₀ Φ η δ d) {χ : MarkedPoint m → ℝ}
    (hsum : ∀ z, ∑ i, (P i).u z = χ z * Φ z) {T : Set (Fin (m + 1) → ℝ)}
    (hχ : ∀ y ∈ K₀, ∀ s ∈ T, χ =ᶠ[𝓝 (fun j => y (markTime s j), s)] 1)
    {R : MarkedPoint m → ℝ} (hR : ContDiff ℝ ∞ R) (hRc : HasCompactSupport R)
    (hRpos : ∀ z ∈ tsupport R, ∀ j, 0 < z.2 j)
    (hclosed : ∀ z : MarkedPoint m, (∀ j, 0 < z.2 j) → ∀ y : Path,
      PeriodicRay v (∑ j, z.2 j) y → PeriodicTrace.Visits y z →
        (R =ᶠ[𝓝 z] Φ ∧ z.2 ∈ T ∧ ∃ y' ∈ K₀, PeriodicTrace.Visits y' z) ∨
          (R =ᶠ[𝓝 z] 0 ∧ (fun z' => ∑ i, (P i).u z') =ᶠ[𝓝 z] 0)) :
    RapidDecay fun k => dirichletTrace B R k -
      ∑ i, chainTrace (fun j => placedGap ((P i).H j) ((P i).e j))
        (fun z => (((P i).u z : ℝ) : ℂ)) k := by
  have hjt {w : MarkedPoint m → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
      JointTest fun z => ((w z : ℝ) : ℂ) :=
    ⟨Complex.ofRealCLM.contDiff.comp hw, hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero⟩
  let u : MarkedPoint m → ℝ := fun z => ∑ i, (P i).u z
  have hus : ContDiff ℝ ∞ u := ContDiff.sum fun i _ => (P i).smooth
  have hutsub : tsupport u ⊆ ⋃ i, tsupport (P i).u := by
    apply closure_minimal _ (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
    intro z hz
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact mem_iUnion.mpr ⟨i, subset_tsupport _ hi⟩
  have huc : HasCompactSupport u :=
    (isCompact_iUnion fun i => (P i).compact.isCompact).of_isClosed_subset
      (isClosed_tsupport _) hutsub
  have hds : ContDiff ℝ ∞ fun z => R z - u z := hR.sub hus
  have hdsub : tsupport (fun z => R z - u z) ⊆ tsupport R ∪ tsupport u := by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro z hz
    by_contra h
    rw [mem_union, not_or] at h
    exact hz (by simp only [image_eq_zero_of_notMem_tsupport h.1,
      image_eq_zero_of_notMem_tsupport h.2, sub_zero])
  have hdc : HasCompactSupport fun z => R z - u z :=
    (hRc.isCompact.union huc.isCompact).of_isClosed_subset (isClosed_tsupport _) hdsub
  have hdpos : ∀ z ∈ tsupport (fun z => R z - u z), ∀ j, 0 < z.2 j := by
    intro z hz j
    rcases hdsub hz with h | h
    · exact hRpos z h j
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hutsub h)
      exact ((P i).delay_mem z hi j).1
  have hfar := ForbiddenTrace.forbiddenTrace v hv B m (fun z => R z - u z) hds hdc hdpos (by
    intro z hz y hy hvis
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
    rcases hclosed z (hdpos z hz) y hy hvis with ⟨h1, h2, y', hy', hvis'⟩ | ⟨h1, h2⟩
    · have hz' : z = (fun j => y' (markTime z.2 j), z.2) :=
        Prod.ext (funext fun j => hvis' j) rfl
      have h3 := hχ y' hy' z.2 h2
      rw [← hz'] at h3
      filter_upwards [h1, h3] with w hw hw'
      change R w - u w = 0
      rw [hw, show u w = χ w * Φ w from hsum w, hw', Pi.one_apply, one_mul, sub_self]
    · filter_upwards [h1, h2] with w hw hw'
      change R w - u w = 0
      rw [hw, show u w = 0 from hw', Pi.zero_apply, sub_zero])
  have hpieces := RapidDecay.sum Finset.univ fun i _ => (P i).rapidDecay hm hη B
  refine (congrArg RapidDecay ?_).mp (hfar.add hpieces)
  funext k
  have hf := orthonormal_eigenModes B
  have hg := cubicGrowth_eigenFrequency B
  have h1 : dirichletTrace B R k =
      dirichletTrace B (fun z => R z - u z) k + dirichletTrace B u k := by
    unfold dirichletTrace
    rw [← cyclicTrace_add hf hg (hjt hds hdc) (hjt hus huc)]
    congr 1
    funext z
    push_cast
    ring
  have h2 : dirichletTrace B u k = ∑ i, dirichletTrace B (P i).u k := by
    unfold dirichletTrace
    rw [← (cyclicTrace_sum hf hg Finset.univ (fun i z => (((P i).u z : ℝ) : ℂ))
      (fun i _ => (P i).jointTest) k).2]
    congr 1
    funext z
    simp only [u, Complex.ofReal_sum]
  rw [h1, h2, Finset.sum_sub_distrib]
  ring

end HearingTetrahedra.Wave.RowEvaluation
