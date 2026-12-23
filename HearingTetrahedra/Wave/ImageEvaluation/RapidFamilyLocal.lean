import HearingTetrahedra.Wave.ImageEvaluation.RapidFamilyMirror
import HearingTetrahedra.Wave.ImageEvaluation.GroupGap

/-!
# Rapid decay of a marked trace without stationary point

The marks of the weight lie in small balls, inside the tetrahedron or at an open face, every gap
has a reflection group that describes the tetrahedron on the ball reached during the gap, the
weight is even under the mirror of the face in every mark at a face, and no choice of group
elements unfolds a tuple in the support of the weight to a straight closed line. Then the trace
decays rapidly.
-/

noncomputable section

open Set MeasureTheory Function
open scoped ContDiff
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.ForbiddenTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

/-- Almost no point lies on the plane of a face. -/
theorem ae_bary_ne_zero {v : Fin 4 → Point} (hv : AffineIndependent ℝ v) (k : Face) :
    ∀ᵐ x : Point, bary v k x ≠ 0 := by
  have htop : facePlane v k ≠ ⊤ := by
    intro h
    have h1 : faceReflect v k (v k) = v k :=
      (EuclideanGeometry.reflection_eq_self_iff (v k)).mpr (h ▸ AffineSubspace.mem_top ℝ _ _)
    have h2 := bary_faceReflect hv k (v k)
    rw [h1, FourFacePaths.bary_vertex v hv, if_pos rfl] at h2
    norm_num at h2
  refine measure_mono_null (fun x hx => ?_) (Measure.addHaar_affineSubspace volume _ htop)
  exact (EuclideanGeometry.reflection_eq_self_iff x).mp
    (faceReflect_of_bary_eq_zero hv k (not_not.mp hx))

/-- **Rapid decay from reflection groups for the gaps.** -/
theorem rapidDecay_of_gap_groups {v : Fin 4 → Point} (hv : AffineIndependent ℝ v)
    (B : DirichletEigenbasis (tetrahedronInterior v)) {n : ℕ} (hn : 1 ≤ n)
    (I : Fin (n + 1) → ImageGroup) (U : Fin (n + 1) → TopologicalSpace.Opens Point)
    (hI : ∀ l, IsChamber (I l) (U l)) (e : Fin (n + 1) → Point ≃ᵃⁱ[ℝ] Point)
    (O : Fin (n + 1) → Set Point) (hO : ∀ l, IsOpen (O l))
    (agree : ∀ l, (tetrahedronInterior v : Set Point) ∩ O l = e l ⁻¹' (I l).chamber ∩ O l)
    {w : MarkedPoint n → ℂ} (hw : JointTest w) (c : Fin (n + 1) → Point) (d : Fin (n + 1) → ℝ)
    {R : ℝ} (hR : 0 < R) (hd : ∀ l, 0 ≤ d l)
    (hroom : ∀ l, Metric.closedBall (c l) (d l + 2 * R) ⊆ O l)
    (hsupp : ∀ z ∈ tsupport w, ∀ l, z.1 l ∈ Metric.closedBall (c l) R ∧ 0 ≤ z.2 l ∧
      z.2 l ≤ d l + R ∧ z.1 (l + 1) ∈ O l)
    (A : Finset (Fin (n + 1))) (k : Fin (n + 1) → Face)
    (hinside : ∀ z ∈ tsupport w, ∀ l ∉ A, z.1 l ∈ (tetrahedronInterior v : Set Point))
    (hprev : ∀ l ∈ A, ∀ p, p + 1 = l → Metric.closedBall (c l) R ⊆ O p)
    (hoff : ∀ z ∈ tsupport w, ∀ l ∈ A, z.1 l ∈ offFaces v {k l})
    (hface : ∀ l ∈ A, ∃ q ∈ Metric.closedBall (c l) R, bary v (k l) q = 0 ∧ q ∈ offFaces v {k l})
    (heven : ∀ l ∈ A, ∀ z : MarkedPoint n,
      w (update z.1 l (faceReflect v (k l) (z.1 l)), z.2) = w z)
    (hno : ∀ γ : ∀ l, (I l).Element, ∀ z ∈ tsupport w, ∀ ν,
      ¬ UnfoldsAlong (chainMotion I e γ) ν z) :
    RapidDecay (cyclicTrace (eigenModes B) (eigenFrequency B) w) := by
  have hmodel : RapidDecay fun k => cyclicTrace (eigenModes B) (eigenFrequency B) w k -
      chainTrace (fun l => placedGap (I l) (e l)) w k := by
    have h0 := rapidDecay_chain_sub_chain (m := n) hn (F := fun _ => eigenGap B)
      (G := fun l => placedGap (I l) (e l)) (fun _ => regular_eigenGap B)
      (fun l => regular_placedGap (hI l) (e l)) hw (C := fun l => Metric.closedBall (c l) R)
      (fun l => isCompact_closedBall _ _) (r := fun l => d l + R)
      (fun z hz l => by
        have h1 := hsupp z (subset_tsupport _ hz) l
        exact ⟨h1.1, h1.2.1, h1.2.2.1⟩)
      (fun l => by
        have h1 : 0 ≤ d l + R := by linarith [hd l]
        refine sameWaves_placedGap B (hI l) (e l) (hO l) (agree l) (isCompact_closedBall _ _) h1 ?_
        rw [cthickening_closedBall h1 hR.le, show d l + R + R = d l + 2 * R by ring]
        exact hroom l)
    simp only [chainTrace_eigenGap B hw] at h0
    exact h0
  have hR' (l) : Metric.closedBall (c l) R ⊆ O l :=
    (Metric.closedBall_subset_closedBall (by linarith [hd l])).trans (hroom l)
  have hcut : ∀ z, w z ≠ 0 → chamberCut I e z.1 =
      ∏ l ∈ A, ({x | 0 < bary v (k l) x} : Set Point).indicator 1 (z.1 l) := by
    intro z hz
    have hz' := subset_tsupport _ hz
    have h1 := hsupp z hz'
    have h2 (l x) (hx : x ∈ O l) :
        (I l).chamber.indicator (1 : Point → ℂ) (e l x) =
          (tetrahedronInterior v : Set Point).indicator 1 x := by
      have h3 : e l x ∈ (I l).chamber ↔ x ∈ (tetrahedronInterior v : Set Point) := by
        constructor
        · intro h
          have h4 : x ∈ e l ⁻¹' (I l).chamber ∩ O l := ⟨h, hx⟩
          rw [← agree l] at h4
          exact h4.1
        · intro h
          have h4 : x ∈ (tetrahedronInterior v : Set Point) ∩ O l := ⟨h, hx⟩
          rw [agree l] at h4
          exact h4.1
      by_cases h : x ∈ (tetrahedronInterior v : Set Point)
      · rw [indicator_of_mem h, indicator_of_mem (h3.mpr h), Pi.one_apply, Pi.one_apply]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt h3.mp h)]
    have hshift : ∏ j, (I j).chamber.indicator (1 : Point → ℂ) (e j (z.1 (j + 1))) =
        ∏ l, (I (l - 1)).chamber.indicator (1 : Point → ℂ) (e (l - 1) (z.1 l)) := by
      refine Fintype.prod_equiv (Equiv.addRight 1) _ _ fun j => ?_
      have h3 : j + 1 - 1 = j := add_sub_cancel_right j 1
      change _ = (I (j + 1 - 1)).chamber.indicator 1 (e (j + 1 - 1) (z.1 (j + 1)))
      rw [h3]
    rw [chamberCut, Finset.prod_mul_distrib, hshift, ← Finset.prod_mul_distrib,
      ← Fintype.prod_ite_mem A]
    refine Finset.prod_congr rfl fun l _ => ?_
    have hl : z.1 l ∈ O l := hR' l (h1 l).1
    have hp : l - 1 + 1 = l := sub_add_cancel l 1
    have hl' : z.1 l ∈ O (l - 1) := by
      have h3 := (h1 (l - 1)).2.2.2
      rwa [hp] at h3
    rw [h2 _ _ hl', h2 _ _ hl]
    split_ifs with hA
    · have h3 : z.1 l ∈ (tetrahedronInterior v : Set Point) ↔ 0 < bary v (k l) (z.1 l) := by
        change z.1 l ∈ tetrahedronInterior v ↔ _
        rw [mem_tetrahedronInterior_iff_bary hv]
        refine ⟨fun h => h _, fun h i => ?_⟩
        by_cases hi : i = k l
        · exact hi ▸ h
        · exact hoff z hz' l hA i hi
      by_cases h4 : z.1 l ∈ (tetrahedronInterior v : Set Point)
      · have h5 : z.1 l ∈ {x | 0 < bary v (k l) x} := h3.mp h4
        simp [h4, h5]
      · have h5 : z.1 l ∉ {x | 0 < bary v (k l) x} := mt h3.mpr h4
        simp [h4, h5]
    · simp [hinside z hz' l hA]
  have hmirror := rapidDecay_mirrorChain hn I e hw A (fun l => faceReflect v (k l))
    (fun l => {x | 0 < bary v (k l) x})
    (fun l _ => measurableSet_lt measurable_const (OrbitCover.continuous_bary (k l)).measurable)
    (fun l _ x => faceReflect_faceReflect (k l) x)
    (fun l _ => (ae_bary_ne_zero hv (k l)).mono fun x hx => by
      change 0 < bary v (k l) (faceReflect v (k l) x) ↔ ¬ 0 < bary v (k l) x
      rw [bary_faceReflect hv, not_lt, neg_pos]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hx⟩)
    (fun l hl => by
      obtain ⟨q, hq, hq0, hqk⟩ := hface l hl
      exact exists_mirror_element hv (hI l) (e l) (hO l) (agree l) (hR' l hq) hq0 hqk)
    (fun l hl p hp => by
      obtain ⟨q, hq, hq0, hqk⟩ := hface l hl
      exact exists_mirror_element hv (hI p) (e p) (hO p) (agree p) (hprev l hl p hp hq) hq0 hqk)
    heven hcut hno
  refine (congrArg RapidDecay (funext fun k => ?_)).mp (hmodel.add hmirror)
  ring

end HearingTetrahedra.Wave.ImageEvaluation
