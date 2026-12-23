import HearingTetrahedra.Wave.RowEvaluation.OrbitCoverStatements
import HearingTetrahedra.Wave.RowEvaluation.RetracedPath

/-!
# The carrier of a retraced perpendicular

The carrier is one directed orbit, and it traces no other row of the census. The other rays of
the period form a compact set.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ImageEvaluation
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- The rays outside one carrier form a compact set. -/
theorem isCompact_other (hfin : (carriers v L).Finite) (hdis : (carriers v L).PairwiseDisjoint id)
    (hcomp : ∀ K ∈ carriers v L, IsCompact K) {K : Set Path} (hK : K ∈ carriers v L) :
    IsCompact (rays v L \ K) := by
  have h1 : rays v L \ K = ⋃ K' ∈ carriers v L \ {K}, K' := by
    ext y
    simp only [Set.mem_sdiff, mem_iUnion, exists_prop, mem_singleton_iff]
    constructor
    · rintro ⟨hy, hyK⟩
      obtain ⟨K', hK', hy'⟩ := exists_carrier hy
      exact ⟨K', ⟨hK', fun h => hyK (h ▸ hy')⟩, hy'⟩
    · rintro ⟨K', ⟨hK', hne⟩, hy⟩
      exact ⟨carrier_subset hK' hy, fun hyK =>
        disjoint_left.mp (hdis hK' hK hne) hy hyK⟩
  rw [h1]
  exact (hfin.subset sdiff_subset).isCompact_biUnion fun K' hK' => hcomp K' hK'.1

/-- The carrier of one directed orbit. -/
theorem orbitCover_single (hfin : (carriers v L).Finite)
    (hdis : (carriers v L).PairwiseDisjoint id) (hcomp : ∀ K ∈ carriers v L, IsCompact K)
    {K : Set Path} (hK : K ∈ carriers v L) (O : DirectedOrbit v L)
    (h : K = range (timeShift O.path)) : OrbitCover K fun _ : Unit => O where
  eq := by rw [h, iUnion_const]
  disjoint α β hne := (hne (Subsingleton.elim α β)).elim
  rest := isCompact_other hfin hdis hcomp hK
  shift _ hy c := periodicRay_shiftPath hy c

namespace RetracedFeet

variable {i j k l : Face} {A B d : Point} {row : Row} {e e' : Point ≃ᵃⁱ[ℝ] Point} {φ c : ℝ}
  {ε : Point} (F : RetracedFeet v i j k l A B d row L e e' φ c ε)

include F

/-- The positions of a ray along the perpendicular. -/
theorem runs_mem {y : Path} (hper : Function.Periodic y L) {x : ℝ} (h : Runs y A d L x) (t : ℝ) :
    ∃ T ∈ Icc 0 (L / 2), y t = A + T • d := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico F.perpendicular.pos t (x - L / 2)
  have h1 : t + n • L ∈ Icc (x - L / 2) (x + L / 2) := ⟨hn.1, by linarith [hn.2]⟩
  refine ⟨|t + n • L - x|, ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩, ?_⟩
  rw [← hper.zsmul n t, h _ h1]

/-- A feasible triangle with corners on the perpendicular has the perpendicular as its hull. -/
theorem contactSet_of_mem {q : Triple} (hq : FeasibleTriangle v q)
    (h : ∀ z ∈ ({q.1, q.2.1, q.2.2} : Set Point), ∃ T ∈ Icc 0 (L / 2), z = A + T • d) :
    contactSet q = segment ℝ A B := by
  have hP := F.perpendicular
  have hL : 0 < L / 2 := half_pos hP.pos
  obtain ⟨-, -, -, -, hall⟩ := hq
  have hface (m : Face) : ∃ z ∈ ({q.1, q.2.1, q.2.2} : Set Point), bary v m z = 0 := by
    rcases hall m with h1 | h1 | h1
    · exact ⟨q.1, by simp, mem_faces.mp h1⟩
    · exact ⟨q.2.1, by simp, mem_faces.mp h1⟩
    · exact ⟨q.2.2, by simp, mem_faces.mp h1⟩
  have hB : A + (L / 2) • d = B := F.direction.symm
  have hends {m : Face} {z : Point} {T : ℝ} (hT : T ∈ Icc 0 (L / 2)) (hz : z = A + T • d)
      (h0 : bary v m z = 0) : z = A ∨ z = B := by
    rcases hT.1.eq_or_lt with h1 | h1
    · left
      rw [hz, ← h1, zero_smul, add_zero]
    rcases hT.2.eq_or_lt with h2 | h2
    · right
      rw [hz, h2, hB]
    · rw [hz] at h0
      exact ((F.inside h1 h2 m).ne' h0).elim
  have hAmem : A ∈ ({q.1, q.2.1, q.2.2} : Set Point) := by
    obtain ⟨z, hz, h0⟩ := hface i
    obtain ⟨T, hT, hzT⟩ := h z hz
    rcases hends hT hzT h0 with h1 | h1
    · rwa [h1] at hz
    · rw [h1] at h0
      exact (hP.B_i.ne' h0).elim
  have hBmem : B ∈ ({q.1, q.2.1, q.2.2} : Set Point) := by
    obtain ⟨z, hz, h0⟩ := hface k
    obtain ⟨T, hT, hzT⟩ := h z hz
    rcases hends hT hzT h0 with h1 | h1
    · rw [h1] at h0
      exact (hP.A_k.ne' h0).elim
    · rwa [h1] at hz
  refine hull_eq_segment hAmem hBmem fun z hz => ?_
  obtain ⟨T, hT, hzT⟩ := h z hz
  rw [segment_eq_image']
  refine ⟨T / (L / 2), ⟨div_nonneg hT.1 hL.le, (div_le_one hL).mpr hT.2⟩, ?_⟩
  have h1 : B - A = (L / 2) • d := by rw [F.direction, add_sub_cancel_left]
  beta_reduce
  rw [h1, smul_smul, div_mul_cancel₀ _ hL.ne', hzT]

/-- A carrier that traces the perpendicular contains a ray that runs along it, with a given time at
the active foot. -/
theorem exists_runs {K : Set Path} (hK : K ⊆ rays v L) (hcover : ∀ y ∈ K, K = range (timeShift y))
    (hcar : Carries v L K (segment ℝ A B)) (x : ℝ) :
    ∃ y ∈ K, Runs y A d L x ∧ K = range (timeShift y) := by
  have hP := F.perpendicular
  obtain ⟨q, hq, -, -, y, hy, t₀, t₁, t₂, -, -, -, e₀, e₁, e₂⟩ := hcar
  have visit (p : Point) (hp : p ∈ ({q.1, q.2.1, q.2.2} : Set Point)) : ∃ t, y t = p := by
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨t₀, e₀⟩
    · exact ⟨t₁, e₁⟩
    · exact ⟨t₂, e₂⟩
  have hq' : convexHull ℝ {q.1, q.2.1, q.2.2} = segment ℝ A B := hq
  have yA := visit _ (left_mem_of_hull hq' hP.feet_ne)
  rw [segment_symm] at hq'
  have yB := visit _ (left_mem_of_hull hq' hP.feet_ne.symm)
  obtain ⟨a, b, -, hab, -, -, ha, hb, -, arc, -⟩ := hP.traversal (hK hy) yA yB
  change y a = A at ha
  change y b = B at hb
  have h1 : b - a = L / 2 := by
    have h2 := (arc b (right_mem_Icc.mpr hab)).2.1
    rw [hb] at h2
    exact h2.symm.trans hP.length
  have hmem : timeShift y (a - x) ∈ K := by
    rw [hcover y hy]
    exact mem_range_self _
  refine ⟨_, hmem, F.runs (hK hmem) ?_ ?_, hcover _ hmem⟩
  · rw [timeShift_apply, add_sub_cancel, ha]
  · rw [timeShift_apply, show x + L / 2 + (a - x) = b by linarith, hb]

/-- The carrier traces only the perpendicular. -/
theorem carries_unique {K : Set Path} (hK : K ⊆ rays v L) {y : Path} {x : ℝ}
    (hy : Runs y A d L x) (hcover : K = range (timeShift y)) (hyK : y ∈ K) {S : Set Point}
    (hcar : Carries v L K S) : S = segment ℝ A B := by
  obtain ⟨q, hq, hf, -, z, hz, t₀, t₁, t₂, -, -, -, e₀, e₁, e₂⟩ := hcar
  rw [← hq]
  rw [hcover] at hz
  obtain ⟨s, rfl⟩ := hz
  have hper := PeriodicRay.periodic (hK hyK)
  refine F.contactSet_of_mem hf fun p hp => ?_
  simp only [mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · rw [← e₀]
    exact F.runs_mem hper hy _
  · rw [← e₁]
    exact F.runs_mem hper hy _
  · rw [← e₂]
    exact F.runs_mem hper hy _

end RetracedFeet

end HearingTetrahedra.Wave.RowEvaluation
