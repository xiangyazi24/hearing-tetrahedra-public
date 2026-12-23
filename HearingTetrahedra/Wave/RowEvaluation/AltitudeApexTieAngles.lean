import HearingTetrahedra.Wave.OrbitCover.AltitudeStraight
import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustRow

/-!
# The angles of the apex row of an altitude band with a tie

The top end of a straight altitude cover is a tied perpendicular row, so the carrier has a tie.
The apex row lies on the altitude member. So one of the two squared gradients of its active faces
is twice the pairing, and the frozen angle is `π / 2 - β` or `2 β - π / 2`. In both cases it is
not zero and it is an optical pole, and `ν = π / β` lies between two and three.
-/

noncomputable section

open Set WithLp
open scoped RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.AreaNormals HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Inverse
open HearingTetrahedra.FirstActive ProductEndpoint
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover ProductChart

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}

/-- Active edges in the chart. -/
private theorem chart_active' (A : MinimumAltitudeChart v) (hv : AffineIndependent ℝ v)
    (a b : Face) : ActiveEdge A.vertices a b ↔ ActiveEdge v (A.perm a) (A.perm b) := by
  have h : dihedral A.vertices a b = dihedral v (A.perm a) (A.perm b) := by
    change dihedral ((A.scale • v) ∘ A.perm) a b = _
    rw [dihedral_permute _ (affineIndependent_smul v hv A.scale_pos),
      dihedral_smul v hv A.scale_pos]
  simp only [ActiveEdge, h, ne_eq, A.perm.injective.eq_iff]

/-- **The tie at the apex row.** One of the two active faces of the apex row has its squared
gradient equal to twice the pairing. -/
theorem apexBand_tie (hv : AffineIndependent ℝ v) (hs : WaveShape v) (hL : 0 < L)
    (hfirst : firstActive v = (L : WithTop ℝ)) {n : ℕ} {hv' : AffineIndependent ℝ v}
    {hL' : 0 < L} {rows : Fin n → PhysicalRow v hv' L hL'} (proper : ∀ i, ProperOwner (rows i))
    {K : Set Path} (hK : K ∈ carriers v L) {carried : Finset (Fin n)} {x : ℝ → Path} {width : ℝ}
    {endRow : Bool → Fin n} {middle : Option (Fin n)}
    (data : AltitudeStraightData rows K carried x width endRow middle)
    (ho : (rows (endRow false)).row.owner = .apex) :
    ‖grad v ((rows (endRow false)).ρ 0)‖ ^ 2 =
        2 * -⟪grad v ((rows (endRow false)).ρ 0), grad v ((rows (endRow false)).ρ 1)⟫ ∨
      ‖grad v ((rows (endRow false)).ρ 1)‖ ^ 2 =
        2 * -⟪grad v ((rows (endRow false)).ρ 0), grad v ((rows (endRow false)).ρ 1)⟫ := by
  have hw : 0 < width := data.band.width_pos
  have inK (s : ℝ) (hs : s ∈ Icc 0 width) : range (timeShift (x s)) ⊆ K := by
    intro y hy
    rw [data.union]
    exact mem_iUnion₂.2 ⟨s, hs, hy⟩
  have carries (b : Bool) : PeriodicTrace.Carries v L K (rows (endRow b)).contact := by
    obtain ⟨q, hq, hf, h, y, hy, rest⟩ := data.carries b
    refine ⟨q, hq, hf, h, y, inK _ ?_ hy, rest⟩
    cases b
    · exact ⟨le_rfl, hw.le⟩
    · exact ⟨hw.le, le_rfl⟩
  have htop := data.top
  have hQ : (rows (endRow true)).row.key.Q = 1 := htop.2.1
  obtain ⟨A, G, hA, hKG, -⟩ := altitude_carrier hv hs hL hfirst (rows (endRow true))
    (proper _) (Or.inl ⟨hQ, htop.2.2⟩) hK (carries true)
  -- the carrier has a tie
  have tie : sqK G = 2 * pairing G ∨ sqJ G = 2 * pairing G := by
    obtain ⟨r, hr, hS⟩ := onSegment_of_carries A G hv hKG (carries true)
    have h0 : r ≠ 0 := by
      intro h0
      have h1 := (row_of_onSegment A G (rows (endRow true)) hA hr hS).1 h0
      rcases htop.1 with h2 | h2 <;> rw [h1] at h2 <;> exact absurd h2 (by decide)
    rcases hr.1 with h | ⟨-, t⟩ | ⟨-, t⟩
    · exact absurd h h0
    · exact Or.inl t
    · exact Or.inr t
  -- the apex row lies on the altitude member
  obtain ⟨r, hr, hS⟩ := onSegment_of_carries A G hv hKG (carries false)
  set P := rows (endRow false) with hP
  have r0 : r = 0 := by
    by_contra h0
    rcases ((row_of_onSegment A G P hA hr hS).2 h0).1 with h | h <;>
      rw [ho] at h <;> exact absurd h (by decide)
  have ends := hr.1
  set a := A.perm.symm (P.ρ 0) with haa
  set b := A.perm.symm (P.ρ 1) with hbb
  have pa : A.perm a = P.ρ 0 := A.perm.apply_symm_apply _
  have pb : A.perm b = P.ρ 1 := A.perm.apply_symm_apply _
  have act : ActiveEdge A.vertices a b := by
    rw [chart_active' A hv, pa, pb]
    exact row_activeEdge P
  have marked : A.scale • P.cycle.1 ∈ segment ℝ (path G r 0) (path G r 1) := by
    rw [← hS]
    exact ⟨P.cycle.1, subset_convexHull ℝ _ (Or.inl rfl), rfl⟩
  obtain ⟨τ, hτ, eτ⟩ := mem_segment_end G ends marked
  have m0 : bary A.vertices a (path G r τ) = 0 := by
    rw [eτ, chart_bary A hv, pa]
    exact (row_marked P).1
  have m1 : bary A.vertices b (path G r τ) = 0 := by
    rw [eτ, chart_bary A hv, pb]
    exact (row_marked P).2
  have pair : OrbitCover.SamePair a b G.j.succ G.k.succ := by
    rcases end_faces G ends hτ act m0 m1 with ⟨-, -, pair⟩ | ⟨c, -⟩ | ⟨c, -⟩
    · exact pair
    · exact absurd (r0.symm.trans c) zero_ne_one
    · rw [r0] at c
      norm_num at c
  -- the tie for the two faces of the apex row
  have hcs := A.scale_pos
  have grad_v (m : Face) : grad v (A.perm m) = A.scale • grad A.vertices m := by
    rw [chart_grad A hv, smul_smul, mul_inv_cancel₀ hcs.ne', one_smul]
  have ej : sqJ G = ‖grad A.vertices G.j.succ‖ ^ 2 := rfl
  have ek : sqK G = ‖grad A.vertices G.k.succ‖ ^ 2 := rfl
  have ep : pairing G = -⟪grad A.vertices G.j.succ, grad A.vertices G.k.succ⟫ := rfl
  have chart : ‖grad A.vertices a‖ ^ 2 = 2 * -⟪grad A.vertices a, grad A.vertices b⟫ ∨
      ‖grad A.vertices b‖ ^ 2 = 2 * -⟪grad A.vertices a, grad A.vertices b⟫ := by
    rw [ej, ek, ep] at tie
    rcases pair with ⟨ea, eb⟩ | ⟨ea, eb⟩
    · rw [ea, eb]
      exact tie.symm
    · rw [ea, eb, real_inner_comm]
      exact tie
  rw [← pa, ← pb, grad_v, grad_v, real_inner_smul_left, real_inner_smul_right, norm_smul,
    norm_smul, Real.norm_of_nonneg hcs.le, mul_pow, mul_pow]
  rcases chart with h | h
  · left
    linear_combination A.scale ^ 2 * h
  · right
    linear_combination A.scale ^ 2 * h

/-- **The frozen angle of the apex row of a band with a tie** is not zero and is an optical pole,
and `ν` is not an integer. These are the hypotheses on the angles for the chain at the apex. -/
theorem apexBand_angles (hv : AffineIndependent ℝ v) (hs : WaveShape v) (hL : 0 < L)
    (hfirst : firstActive v = (L : WithTop ℝ)) {n : ℕ} {hv' : AffineIndependent ℝ v}
    {hL' : 0 < L} {rows : Fin n → PhysicalRow v hv' L hL'} (proper : ∀ i, ProperOwner (rows i))
    {K : Set Path} (hK : K ∈ carriers v L) {carried : Finset (Fin n)} {x : ℝ → Path} {width : ℝ}
    {endRow : Bool → Fin n} {middle : Option (Fin n)}
    (data : AltitudeStraightData rows K carried x width endRow middle)
    (ho : (rows (endRow false)).row.owner = .apex) :
    areaFrozenAngle v L hL' (rows (endRow false)).ρ (rows (endRow false)).row.key ≠ 0 ∧
      Real.sin (Real.pi * (Real.pi / (rows (endRow false)).row.key.angle)) ≠ 0 ∧
      Real.cos (Real.pi / (rows (endRow false)).row.key.angle *
          (areaFrozenAngle v L hL' (rows (endRow false)).ρ (rows (endRow false)).row.key -
            (-1) * areaFrozenAngle v L hL' (rows (endRow false)).ρ (rows (endRow false)).row.key)) =
        Real.cos (Real.pi * (Real.pi / (rows (endRow false)).row.key.angle)) := by
  have tie := apexBand_tie hv hs hL hfirst proper hK data ho
  set P := rows (endRow false) with hP
  have hshape := P.row.shape
  simp only [ho] at hshape
  obtain ⟨-, -, hlo, hhi⟩ := hshape
  have hπ := Real.pi_pos
  have hγ := P.row.key.anglePos
  have hcos : Real.cos P.row.key.angle = -⟪grad v (P.ρ 0), grad v (P.ρ 1)⟫ /
      (‖grad v (P.ρ 0)‖ * ‖grad v (P.ρ 1)‖) := by
    rw [row_key_angle_eq_dihedral, cos_dihedral_grad hv]
  have hcpos : 0 < Real.cos P.row.key.angle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩
  have hp : 0 < ‖grad v (P.ρ 0)‖ :=
    norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv _)
  have hq : 0 < ‖grad v (P.ρ 1)‖ :=
    norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv _)
  have hsinδ := row_frozen P
  have hres := row_resultant P
  have hchart := abs_lt.mp P.frozen_chart
  have hQ := P.row.key.Qpos
  have hsq : ‖grad v (P.ρ 0) + grad v (P.ρ 1)‖ ^ 2 = ‖grad v (P.ρ 0)‖ ^ 2 +
      2 * ⟪grad v (P.ρ 0), grad v (P.ρ 1)⟫ + ‖grad v (P.ρ 1)‖ ^ 2 := norm_add_sq_real _ _
  rw [inner_add_right, real_inner_self_eq_norm_sq] at hsinδ
  generalize ‖grad v (P.ρ 0) + grad v (P.ρ 1)‖ = s at hsq hres
  have hs0 : 0 ≤ L / 2 := (half_pos hL).le
  generalize ‖grad v (P.ρ 0)‖ = p at tie hcos hsinδ hsq hp
  generalize ‖grad v (P.ρ 1)‖ = q at tie hcos hsq hq
  generalize ⟪grad v (P.ρ 0), grad v (P.ρ 1)⟫ = w at tie hcos hsinδ hsq
  generalize hδ : areaFrozenAngle v L hL' P.ρ P.row.key = δ at hsinδ hchart ⊢
  have hL2 : 0 < L / 2 := half_pos hL
  have hs_pos : 0 < s := by
    refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) fun h => ?_
    · have := mul_neg_of_pos_of_neg hL2 h
      rw [hres] at this
      exact absurd this (not_lt.mpr hQ.le)
    · rw [← h, mul_zero] at hres
      exact hQ.ne hres
  have value : δ = Real.pi / 2 - P.row.key.angle ∨ δ = 2 * P.row.key.angle - Real.pi / 2 := by
    have inj (z : ℝ) (h1 : -(Real.pi / 2) ≤ z) (h2 : z ≤ Real.pi / 2)
        (h : Real.sin δ = Real.sin z) : δ = z :=
      Real.injOn_sin ⟨hchart.1.le, hchart.2.le⟩ ⟨h1, h2⟩ h
    rcases tie with t | t
    · left
      have hsq' : s = q := by
        refine (pow_left_inj₀ hs_pos.le hq.le two_ne_zero).mp ?_
        rw [hsq, t]
        ring
      refine inj _ (by linarith) (by linarith) ?_
      rw [Real.sin_pi_div_two_sub, hcos, eq_div_iff (mul_pos hp hq).ne']
      refine mul_left_cancel₀ hL2.ne' ?_
      rw [← hres, hsq'] at hsinδ
      linear_combination hsinδ + (L / 2) * t
    · right
      have hsq' : s = p := by
        refine (pow_left_inj₀ hs_pos.le hp.le two_ne_zero).mp ?_
        rw [hsq, t]
        ring
      have h1 : Real.sin δ * p ^ 2 = p ^ 2 + w := by
        refine mul_left_cancel₀ hL2.ne' ?_
        rw [← hres, hsq'] at hsinδ
        linear_combination hsinδ
      refine inj _ (by linarith) (by linarith) ?_
      rw [Real.sin_sub_pi_div_two, Real.cos_two_mul, hcos]
      have h2 : (-w / (p * q)) ^ 2 = -w / (2 * p ^ 2) := by
        have hp' := hp.ne'
        have hq' := hq.ne'
        rw [div_pow, mul_pow, t]
        have hw' : w ≠ 0 := by
          intro h
          rw [h, neg_zero, mul_zero] at t
          exact hq' (pow_eq_zero_iff two_ne_zero |>.mp t)
        field_simp
      rw [h2]
      have hp' := hp.ne'
      field_simp
      linear_combination h1
  have hnu : Real.pi / P.row.key.angle < 3 := by
    rw [div_lt_iff₀ hγ]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rcases value with h | h <;> intro h0 <;> linarith
  · intro h
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
    refine P.row.key.active k ?_
    exact (mul_right_cancel₀ hπ.ne' (hk.trans (mul_comm _ _))).symm
  · have hne := hγ.ne'
    rcases value with h | h
    · rw [show Real.pi / P.row.key.angle * (δ - -1 * δ) =
          Real.pi * (Real.pi / P.row.key.angle) - 2 * Real.pi by
        rw [h]
        field_simp
        ring, Real.cos_sub_two_pi]
    · rw [show Real.pi / P.row.key.angle * (δ - -1 * δ) =
          2 * (2 * Real.pi) - Real.pi * (Real.pi / P.row.key.angle) by
        rw [h]
        field_simp
        ring]
      have := Real.cos_nat_mul_two_pi_sub (Real.pi * (Real.pi / P.row.key.angle)) 2
      rwa [Nat.cast_ofNat] at this

end HearingTetrahedra.Wave.RowEvaluation
