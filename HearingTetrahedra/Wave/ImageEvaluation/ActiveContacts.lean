import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements
import HearingTetrahedra.FirstActive.ProductEndpoint.Bounds

/-!
# Carriers without least contact sets avoid the active edges

A closed path of speed at most one that meets an active edge and all four faces contains the
corners of a feasible triangle whose perimeter is at most the period. Up to the first active
time such a path traces a least contact set. A carrier that traces no least contact set
therefore meets the edges of the tetrahedron only at image edges.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.FourFacePaths
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- Four faces: two distinct faces leave two others. -/
private theorem exists_other_faces {i j : Fin 4} (h : i ≠ j) :
    ∃ k l : Fin 4, ∀ n : Fin 4, n = i ∨ n = j ∨ n = k ∨ n = l := by
  revert i j
  decide

/-- A closed path that meets an active edge and all faces traces a least contact set, if its period
is at most the first active time. -/
theorem exists_carried_of_activeContact (hv : AffineIndependent ℝ v) (hL : 0 < L)
    (hle : (L : WithTop ℝ) ≤ firstActive v) {K : Set Path} {y : Path} (hy : y ∈ K)
    (hray : PeriodicRay v L y) (hlip : LipschitzWith 1 y)
    (hface : ∀ i : Fin 4, ∃ s : ℝ, i ∈ faces v (y s)) {t : ℝ} (hact : ActiveContact v (y t)) :
    ∃ S, MinimizingContactSet v L S ∧ Carries v L K S := by
  have hper := PeriodicRay.periodic hray
  have hin := PeriodicRay.inside hray
  have hdist {a b : ℝ} (hab : a ≤ b) : dist (y a) (y b) ≤ b - a := by
    have h1 := hlip.dist_le_mul a b
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      at h1
  have hface' (i : Fin 4) : ∃ s ∈ Ico t (t + L), i ∈ faces v (y s) := by
    obtain ⟨s, hs⟩ := hface i
    obtain ⟨s', hs', he⟩ := hper.exists_mem_Ico hL s t
    exact ⟨s', hs', he ▸ hs⟩
  obtain ⟨i, j, hij, hi, hj⟩ := hact
  obtain ⟨k, l, hkl⟩ := exists_other_faces hij.1
  obtain ⟨a, b, ha, hb, hab, hcov⟩ : ∃ a b : ℝ, t ≤ a ∧ b ≤ t + L ∧ a ≤ b ∧
      ∀ n : Fin 4, n ∈ faces v (y t) ∨ n ∈ faces v (y a) ∨ n ∈ faces v (y b) := by
    obtain ⟨a, ha, hka⟩ := hface' k
    obtain ⟨b, hb, hlb⟩ := hface' l
    rcases le_total a b with h | h
    · refine ⟨a, b, ha.1, hb.2.le, h, fun n => ?_⟩
      rcases hkl n with rfl | rfl | rfl | rfl
      · exact Or.inl hi
      · exact Or.inl hj
      · exact Or.inr (Or.inl hka)
      · exact Or.inr (Or.inr hlb)
    · refine ⟨b, a, hb.1, ha.2.le, h, fun n => ?_⟩
      rcases hkl n with rfl | rfl | rfl | rfl
      · exact Or.inl hi
      · exact Or.inl hj
      · exact Or.inr (Or.inr hka)
      · exact Or.inr (Or.inl hlb)
  let q : Triple := (y t, y a, y b)
  have hq : FeasibleTriangle v q := ⟨hin t, hin a, hin b, ⟨i, j, hij, hi, hj⟩, hcov⟩
  have hqL : trianglePerimeter q ≤ L := by
    have h1 := hdist ha
    have h2 := hdist hab
    have h3 := hdist hb
    rw [hper t] at h3
    change dist (y t) (y a) + dist (y a) (y b) + dist (y b) (y t) ≤ L
    linarith
  have hmin (u : Triple) (hu : FeasibleTriangle v u) : L ≤ trianglePerimeter u :=
    WithTop.coe_le_coe.mp (hle.trans (firstActive_le_of_feasibleTriangle hv hu _ le_rfl))
  have hqe : trianglePerimeter q = L := le_antisymm hqL (hmin q hq)
  exact ⟨contactSet q, ⟨q, rfl, hq, hqe, fun u hu => hqe ▸ hmin u hu⟩,
    q, rfl, hq, hqe, y, hy, t, a, b, ha, hab, hb, rfl, rfl, rfl⟩

/-- The rays of a carrier that traces no least contact set do not meet active edges. -/
theorem not_activeContact_of_not_carries (hv : AffineIndependent ℝ v) (hL : 0 < L)
    (hle : (L : WithTop ℝ) ≤ firstActive v) {K : Set Path} (hK : K ∈ carriers v L)
    (hno : ∀ S, MinimizingContactSet v L S → ¬ Carries v L K S) {y : Path} (hy : y ∈ K)
    (hlip : LipschitzWith 1 y) (hface : ∀ i : Fin 4, ∃ s : ℝ, i ∈ faces v (y s)) (t : ℝ) :
    ¬ ActiveContact v (y t) := fun hact => by
  obtain ⟨S, hS, hc⟩ :=
    exists_carried_of_activeContact hv hL hle hy (carrier_subset hK hy) hlip hface hact
  exact hno S hS hc

end HearingTetrahedra.Wave.ImageEvaluation
