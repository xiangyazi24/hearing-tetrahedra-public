import HearingTetrahedra.Wave.ImageEvaluation.ImageBoundaryPaths
import HearingTetrahedra.FirstActive.NonzeroPairBoundary
import HearingTetrahedra.Wave.FirstArrival.FirstClockPair

/-!
# The edges visited by a ray in a partition shape

In a partition shape a closed path that visits all faces and an edge whose opening is not right is
at least as long as the first active time, with equality only at active edges. Up to the first
active time a ray that avoids the active edges meets therefore only edges with right openings.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.FirstArrival HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.ContactTypes (SupportLabel)

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v w : Fin 4 → Point} {L : ℝ} {y : Path}

/-- Orthogonal gradients are the same as a right opening. -/
theorem inner_grad_eq_zero_iff (hv : AffineIndependent ℝ v) (i j : Face) :
    ⟪grad v i, grad v j⟫ = 0 ↔ dihedral v i j = Real.pi / 2 := by
  rw [dihedral_eq_pi_sub_angle_grad hv, InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  constructor <;> intro h <;> linarith

private theorem ActiveEdge.symm {i j : Face} (h : ActiveEdge v i j) : ActiveEdge v j i :=
  ⟨h.1.symm, by rw [dihedral_comm]; exact h.2⟩

private theorem halfLength_comm {i j k l k' l' : Face} (f : Four i j k l) (f' : Four i j k' l') :
    Real.sin (dihedral w k l) * pairWidth w i j =
      Real.sin (dihedral w k' l') * pairWidth w i j := by
  rcases ProductEndpoint.Four.complement_eq_or_swap f f' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [dihedral_comm]

private theorem halfLength_swap (i j k l : Face) :
    Real.sin (dihedral w k l) * pairWidth w i j = Real.sin (dihedral w k l) * pairWidth w j i := by
  rw [pairWidth, pairWidth, add_comm]

private theorem rhoSq_pos (C : NonzeroPairChart w) {T : ℝ} (hT : 0 < T) : 0 < C.rhoSq T := by
  have := C.D_pos
  rw [NonzeroPairChart.rhoSq]
  positivity

/-- The four nonright edges of a normalized chart: an edge that is not active is met only by paths
longer than the first active time. -/
private theorem lt_halfLength (C : NonzeroPairChart w) {d : ℝ}
    (hd : firstActive w = ((2 * d : ℝ) : WithTop ℝ)) :
    (ActiveEdge w (C.σ 1) (C.σ 3) ∨ dihedral w (C.σ 1) (C.σ 3) = Real.pi / 2) ∧
    (ActiveEdge w (C.σ 0) (C.σ 2) ∨
      d < Real.sin (dihedral w (C.σ 1) (C.σ 3)) * pairWidth w (C.σ 0) (C.σ 2)) ∧
    d < Real.sin (dihedral w (C.σ 1) (C.σ 2)) * pairWidth w (C.σ 0) (C.σ 3) ∧
    d < Real.sin (dihedral w (C.σ 0) (C.σ 3)) * pairWidth w (C.σ 1) (C.σ 2) := by
  obtain ⟨hu, -, hv, -⟩ := C.uv_bounds
  have hx := C.hx0
  have hy := C.hy0
  have hU := C.U_pos
  have hU1 := C.one_sub_U_pos
  have hac : 0 < C.x * C.y * C.U := by positivity
  rw [C.reflectionHalf_bd, C.reflectionHalf_bc, C.reflectionHalf_ad]
  by_cases hh : C.H = C.u * C.v
  · have hd' : d = C.dHinge := by
      rw [C.firstActive_hinge hh] at hd
      have := WithTop.coe_injective hd
      linarith
    have hd0 : 0 ≤ C.dHinge := by linarith [C.dHinge_gt_one hh]
    refine ⟨Or.inr (C.dihedral_bd_hinge hh), Or.inl (C.active_ac_hinge hh), ?_, ?_⟩
    · rw [hd', Real.lt_sqrt hd0, C.dHinge_sq, C.hinge_rhoSq_bc hh, ← one_div]
      exact one_div_lt_one_div_of_lt hy (C.hinge_y_lt_U hh)
    · rw [hd', Real.lt_sqrt hd0, C.dHinge_sq, C.hinge_rhoSq_ad hh, ← one_div]
      exact one_div_lt_one_div_of_lt hx (C.hinge_x_lt_U hh)
  · have hd' : d = Real.sqrt (C.rhoSq (C.x * C.y * C.U)) := by
      rw [C.firstActive_off_hinge hh, NonzeroPairChart.dOff] at hd
      have := WithTop.coe_injective hd
      linarith
    have h0 := (rhoSq_pos C hac).le
    rw [hd']
    refine ⟨Or.inl (C.active_bd_off_hinge hh), ?_, Real.sqrt_lt_sqrt h0 C.rhoSq_ac_lt_bc,
      Real.sqrt_lt_sqrt h0 C.rhoSq_ac_lt_ad⟩
    rcases C.rhoSq_ac_le_bd.eq_or_lt with h | h
    · exact Or.inl (C.active_ac_of_sum_one (C.rhoSq_ac_eq_bd_iff.mp h))
    · exact Or.inr (Real.sqrt_lt_sqrt h0 h)

private theorem right_of_halfLength_le (C : NonzeroPairChart w) {d : ℝ}
    (hd : firstActive w = ((2 * d : ℝ) : WithTop ℝ)) {i j k l : Face} (f : Four i j k l)
    (hact : ¬ ActiveEdge w i j) (h : Real.sin (dihedral w k l) * pairWidth w i j ≤ d) :
    dihedral w i j = Real.pi / 2 := by
  by_contra hne
  have f' : Four j i k l := ⟨f.ab.symm, f.bc, f.bd, f.ac, f.ad, f.cd⟩
  obtain ⟨hbd, hac, had, hbc⟩ := lt_halfLength C hd
  rcases C.nonright_cross_pairs ⟨f.ab, hne⟩ with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hbd.elim hact hne
  · exact hbd.elim (fun h1 => hact (ActiveEdge.symm h1))
      (fun h1 => hne ((dihedral_comm w _ _).trans h1))
  · rw [halfLength_comm f C.four_ac] at h
    exact hac.elim hact h.not_gt
  · rw [halfLength_swap, halfLength_comm f' C.four_ac] at h
    exact hac.elim (fun h1 => hact (ActiveEdge.symm h1)) h.not_gt
  · rw [halfLength_comm f C.four_ad] at h
    exact h.not_gt had
  · rw [halfLength_swap, halfLength_comm f' C.four_ad] at h
    exact h.not_gt had
  · rw [halfLength_comm f C.four_bc] at h
    exact h.not_gt hbc
  · rw [halfLength_swap, halfLength_comm f' C.four_bc] at h
    exact h.not_gt hbc

/-- **Visited edges of a partition shape.** Up to the first active time a periodic ray meets only
active edges and edges with right openings. -/
theorem right_of_meets_of_partition (hv : AffineIndependent ℝ v)
    (hh : (SupportLabel.pair false).Holds v) (hd : NonzeroPairComparisonDomain v) (hL : 0 < L)
    (hle : (L : WithTop ℝ) ≤ firstActive v) (hy : PeriodicRay v L y) {i j : Face} (hij : i ≠ j)
    (hact : ¬ ActiveEdge v i j) (hm : Meets v y i j) : ⟪grad v i, grad v j⟫ = 0 := by
  obtain ⟨F, hF0, hF⟩ := exists_firstActive_of_pair hv hh hd
  obtain ⟨s, hs, ⟨C⟩⟩ := NonzeroPairTransport.nonzeroPairChartTransport v hv hh hd
  have hne : {t | FeasibleTriangle v t}.Nonempty := by
    by_contra h
    have h1 : firstActive v = ⊤ := by simp [firstActive, h]
    rw [h1] at hF
    exact WithTop.coe_ne_top hF.symm
  have hFw : firstActive (s • v) = ((2 * (s * F / 2) : ℝ) : WithTop ℝ) := by
    rw [firstActive_smul v hv hs hne, hF, ← WithTop.coe_mul]
    congr 1
    ring
  have hLF : L ≤ F := by
    rw [hF] at hle
    exact WithTop.coe_le_coe.mp hle
  obtain ⟨k, l, f⟩ := exists_four hij
  obtain ⟨r, hr1, hr2⟩ := hm
  obtain ⟨a, ha⟩ := exists_mem_faces_of_periodicRay hv hL hy k
  obtain ⟨b, hb⟩ := exists_mem_faces_of_periodicRay hv hL hy l
  have hin := PeriodicRay.inside hy
  have h1 := markedTriangle_perimeter_lower_bound hv
    (⟨f, hin r, hin a, hin b, mem_faces.mpr hr1, mem_faces.mpr hr2, ha, hb⟩ :
      MarkedTriangle v i j k l (y r) (y a) (y b))
  have h2 : trianglePerimeter (y r, y a, y b) ≤ L := perimeter_le_period hL hy r a b
  rw [inner_grad_eq_zero_iff hv, ← dihedral_smul v hv hs]
  refine right_of_halfLength_le C hFw f (fun h => hact ⟨hij, ?_⟩) ?_
  · have h3 := h.2
    rwa [dihedral_smul v hv hs] at h3
  · rw [dihedral_smul v hv hs, pairWidth_smul v hv hs]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (h2.trans hLF)) hs.le
    linarith

end HearingTetrahedra.Wave.ImageEvaluation
