import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover
import HearingTetrahedra.Wave.OrbitCover.OpenContacts
import HearingTetrahedra.Wave.ImageEvaluation.ActiveContacts
import HearingTetrahedra.Wave.ImageEvaluation.PrimitivePeriod
import HearingTetrahedra.Wave.ImageEvaluation.RayMotion
import HearingTetrahedra.Wave.ImageEvaluation.VertexLength

/-!
# The two ends of the band exclusion

In a carrier with period at most the first active time at most one vertex is visited. If the
carrier traces no least contact set, the starting points of its rays do not fill the interior. A
motion that fixes a point keeps the side of this point with respect to a plane and its image, so
it carries the normal toward the point to the normal toward the point.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Dirichlet
open HearingTetrahedra.Rigidity HearingTetrahedra.Wave.OrbitCover HearingTetrahedra.Wave.PeriodicTrace
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- **At most one vertex.** Periodic rays of one period up to the first active time visit at most
one vertex. -/
theorem vertex_eq_of_visits (hv : AffineIndependent ℝ v) (hs : WaveShape v) (hL : 0 < L)
    (hle : (L : WithTop ℝ) ≤ firstActive v) {y z : Path} (hy : PeriodicRay v L y)
    (hz : PeriodicRay v L z) {i j : Fin 4} (hi : ∃ t, y t = v i) (hj : ∃ t, z t = v j) :
    i = j := by
  by_contra hij
  obtain ⟨hpi, hLi⟩ := productVertex_and_period_eq_of_le_firstActive hv hs hL hle hy hi
  obtain ⟨-, hLj⟩ := productVertex_and_period_eq_of_le_firstActive hv hs hL hle hz hj
  have hn : NonDiametral v := by
    obtain ⟨l, hl, hh, hd⟩ := hs
    match l, hl, hh, hd with
    | .interior k, _, hh, _ =>
      exact HearingTetrahedra.Wave.ForbiddenArc.strict_label_nonDiametral hv k hh
    | .triangle true, _, hh, _ =>
      exact HearingTetrahedra.Wave.ForbiddenArc.triangle_label_nonDiametral hv hh
    | .pair false, _, hh, hd =>
      exact absurd (hle.trans_lt (firstActive_lt_altitude_of_partition hv hh (hd rfl) j))
        (not_lt_of_ge (WithTop.coe_le_coe.mpr hLj.ge))
  have hb : L ≤ 2 * min (minAltitude v) (width v) :=
    WithTop.coe_le_coe.mp (hle.trans (firstActive_le_two_mul_min_of_nonDiametral hv hn))
  have hw : altitude v j ≤ pairWidth v j i := by
    have h1 := width_le_pair v j i (Ne.symm hij)
    have h2 := min_le_right (minAltitude v) (width v)
    linarith
  have hgj : 0 < ‖grad v j‖ := norm_pos_iff.mpr (OrbitCover.grad_ne_zero hv j)
  have hgi : 0 < ‖grad v i‖ := norm_pos_iff.mpr (OrbitCover.grad_ne_zero hv i)
  have hsum : 0 < ‖grad v j + grad v i‖ := by
    have h1 : 0 < pairWidth v j i := lt_of_lt_of_le (by
      rw [altitude]
      exact inv_pos.mpr hgj) hw
    rwa [pairWidth, inv_pos] at h1
  have hnorm : ‖grad v j + grad v i‖ ≤ ‖grad v j‖ := by
    rwa [altitude, pairWidth, inv_le_inv₀ hgj hsum] at hw
  have hneg : ⟪grad v j, grad v i⟫ < 0 := by
    have h1 := norm_add_sq_real (grad v j) (grad v i)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_pos_of_pos hgi]
  have halt : altitude v i = altitude v j := by linarith
  have hnegl (l : Fin 4) (hlj : l ≠ j) : ⟪grad v j, grad v l⟫ ≠ 0 := by
    have hw' : altitude v j ≤ pairWidth v j l := by
      have h1 := width_le_pair v j l hlj.symm
      have h2 := min_le_right (minAltitude v) (width v)
      linarith
    have hgl : 0 < ‖grad v l‖ := norm_pos_iff.mpr (OrbitCover.grad_ne_zero hv l)
    have hsum' : 0 < ‖grad v j + grad v l‖ := by
      have h1 : 0 < pairWidth v j l := lt_of_lt_of_le (by
        rw [altitude]
        exact inv_pos.mpr hgj) hw'
      rwa [pairWidth, inv_pos] at h1
    have hnorm' : ‖grad v j + grad v l‖ ≤ ‖grad v j‖ := by
      rwa [altitude, pairWidth, inv_le_inv₀ hgj hsum'] at hw'
    intro h0
    have h1 := norm_add_sq_real (grad v j) (grad v l)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hnorm' 2
    nlinarith [sq_pos_of_pos hgl]
  obtain ⟨a, k, l, ha, hk, hl, hak, hal, hkl, h1, h2⟩ := hpi
  have zero {m n : Fin 4} (hd : dihedral v m n = Real.pi / 2) : ⟪grad v m, grad v n⟫ = 0 := by
    rw [cos_dihedral hv, hd, Real.cos_pi_div_two, mul_zero, neg_zero]
  have key : ∀ i j a k l : Fin 4, i ≠ j → a ≠ i → k ≠ i → l ≠ i → a ≠ k → a ≠ l → k ≠ l →
      j = a ∨ j = k ∨ j = l := by decide
  rcases key i j a k l hij ha hk hl hak hal hkl with rfl | rfl | rfl
  · exact hnegl k hak.symm (zero h1)
  · refine hnegl a hak ?_
    rw [real_inner_comm]
    exact zero h1
  · refine hnegl a hal ?_
    rw [real_inner_comm]
    exact zero h2

/-- **The interior is not filled.** In a compact carrier that traces no least contact set, some
interior point is not the starting point of a ray. -/
theorem not_interior_subset_starts (hv : AffineIndependent ℝ v) (hs : WaveShape v) (hL : 0 < L)
    (hle : (L : WithTop ℝ) ≤ firstActive v) {K : Set Path} (hK : K ∈ carriers v L)
    (hKc : IsCompact K) (hno : ∀ S, MinimizingContactSet v L S → ¬ Carries v L K S) :
    ¬ (tetrahedronInterior v : Set Point) ⊆ (fun y : Path => y 0) '' K := by
  intro hfill
  have hfin : firstActive v ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.coe_ne_top) (firstActive_le_two_mul_minAltitude hv hs)
  have hne : {t | FeasibleTriangle v t}.Nonempty := by
    by_contra h
    exact hfin (by simp [firstActive, h])
  obtain ⟨t, ht⟩ := hne
  have hin : Inside v t.1 := ht.1
  have hact : ActiveContact v t.1 := ht.2.2.2.1
  obtain ⟨w, hw⟩ := interior_nonempty hv
  have hwk := (ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv w).mp hw
  have : (nhdsWithin (0 : ℝ) (Ioo (0:ℝ) 1)).NeBot := left_nhdsWithin_Ioo_neBot one_pos
  have hcl : t.1 ∈ closure (tetrahedronInterior v : Set Point) := by
    have hc : Continuous fun r : ℝ => (1 - r) • t.1 + r • w := by fun_prop
    have h0 : (1 - (0 : ℝ)) • t.1 + (0 : ℝ) • w = t.1 := by simp
    rw [← h0]
    refine mem_closure_of_tendsto (b := nhdsWithin (0 : ℝ) (Ioo 0 1))
      (hc.continuousWithinAt (s := Ioo 0 1) (x := 0)) ?_
    refine eventually_nhdsWithin_of_forall fun r hr => ?_
    rw [SetLike.mem_coe, ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv]
    intro k
    rw [OrbitCover.bary_combination k t.1 w (by ring)]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hr.2]) (hin k))
      (mul_pos hr.1 (hwk k))
  have himage : IsClosed ((fun y : Path => y 0) '' K) :=
    (hKc.image (continuous_eval_const 0)).isClosed
  obtain ⟨y, hyK, hy0⟩ := closure_minimal hfill himage hcl
  have hy : PeriodicRay v L y := carrier_subset hK hyK
  refine not_activeContact_of_not_carries hv hL hle hK hno hyK (lipschitz_of_periodicRay hy)
    (exists_mem_faces_of_periodicRay hv hL hy) 0 ?_
  change y 0 = t.1 at hy0
  rwa [hy0]

end HearingTetrahedra.Wave.ImageEvaluation
