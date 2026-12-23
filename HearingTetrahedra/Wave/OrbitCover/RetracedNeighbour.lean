import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedCompressed
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedTopology
import HearingTetrahedra.Wave.OrbitCover.EdgeCoordinates
import HearingTetrahedra.Wave.OrbitCover.EdgeLimit
import HearingTetrahedra.Wave.OrbitCover.FaceContact
import HearingTetrahedra.Wave.OrbitCover.Perpendicular

/-!
# Periodic rays near a retraced perpendicular

A periodic ray close to a retraced perpendicular meets the active edge, because the angle of the
perpendicular in the active wedge is not optical. It also touches both mirror faces. Since its
length is twice the perpendicular, it passes through both feet.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace
open scoped Topology RealInnerProductSpace ContDiff

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {i j k l : Face} {A B : Point} {L : ℝ}

/-- The part between two times of a path of speed at most one that joins two points at the
least possible time lies on the segment. -/
theorem between {y : Path} (hy : LipschitzWith 1 y) {a b u : ℝ} (hu : u ∈ Icc a b)
    (hab : dist (y a) (y b) = b - a) :
    y u ∈ segment ℝ (y a) (y b) ∧ dist (y a) (y u) = u - a ∧ dist (y u) (y b) = b - u := by
  have h1 := hy.dist_le_mul a u
  have h2 := hy.dist_le_mul u b
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hu.1])]
    at h1
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]
    at h2
  have h3 := dist_triangle (y a) (y u) (y b)
  have h4 : dist (y a) (y u) + dist (y u) (y b) = dist (y a) (y b) := by linarith
  exact ⟨mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp h4), by linarith, by linarith⟩

/-- A barycentric coordinate that is positive at one end and zero at the other end of a
segment is positive off the second end. -/
theorem bary_pos_of_segment {m : Face} {x : Point} (hA : 0 < bary v m A) (hB : bary v m B = 0)
    (hx : x ∈ segment ℝ A B) (hne : x ≠ B) : 0 < bary v m x := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  rw [bary_combination _ _ _ hab, hB, mul_zero, add_zero]
  apply mul_pos _ hA
  refine lt_of_le_of_ne ha fun h0 => hne ?_
  rw [← h0, zero_add] at hab
  rw [← h0, hab, zero_smul, one_smul, zero_add]

namespace Perpendicular

variable (P : Perpendicular v i j k l A B L)

include P

/-- The optical condition fails for the coordinates of a point of the perpendicular. -/
theorem not_optical {W : Set Point} (D : EdgeWedge v W) (hf : D.foot = A)
    (hν : D.ν = Real.pi / dihedral v i j) (hgi : grad v i = ‖grad v i‖ • D.b)
    (hgj : grad v j = ‖grad v j‖ • (Real.sin (dihedral v i j) • D.a -
      Real.cos (dihedral v i j) • D.b))
    (ni : 0 < ‖grad v i‖) (nj : 0 < ‖grad v j‖) (hα : dihedral v i j ∈ Ioo 0 Real.pi)
    (haa : ⟪D.a, D.a⟫ = 1) (hbb : ⟪D.b, D.b⟫ = 1) (hab : ⟪D.a, D.b⟫ = 0)
    (hae : ⟪D.a, D.e⟫ = 0) (hbe : ⟪D.b, D.e⟫ = 0)
    {M : Point} (hM : M - A = (1 / 2 : ℝ) • (B - A)) :
    D.distSq M = (L / 4) ^ 2 ∧
    D.cosine M ^ 2 + D.cosine M ^ 2 - 2 * D.cosine M * D.cosine M * Real.cos (D.ν * Real.pi) ≠
      Real.sin (D.ν * Real.pi) ^ 2 := by
  have hL := P.pos
  obtain ⟨φ, hφ, hs, hreg⟩ := P.regular
  have hφ' := abs_lt.mp hφ
  have hcosφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ'
  have hba : ⟪D.b, D.a⟫ = 0 := by rw [real_inner_comm, hab]
  have hsinα := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hBA : B - A = (L / 2) ^ 2 • (‖grad v i‖ • D.b + ‖grad v j‖ •
      (Real.sin (dihedral v i j) • D.a - Real.cos (dihedral v i j) • D.b)) := by
    rw [← hgi, ← hgj]
    exact P.ray
  have hx : ⟪B - A, D.a⟫ = (L / 2) ^ 2 * (‖grad v j‖ * Real.sin (dihedral v i j)) := by
    rw [hBA]
    simp only [real_inner_smul_left, inner_add_left, inner_sub_left, haa, hba]
    ring
  have he : ⟪B - A, D.e⟫ = 0 := by
    rw [hBA]
    simp only [real_inner_smul_left, inner_add_left, inner_sub_left, hae, hbe]
    ring
  have hy : ⟪B - A, D.b⟫ = L / 2 * Real.sin φ := by
    rw [hgi, real_inner_smul_right] at hs
    apply mul_left_cancel₀ ni.ne'
    rw [hs, norm_smul, norm_norm]
    have hb1 : ‖D.b‖ = 1 := by
      rw [real_inner_self_eq_norm_sq] at hbb
      nlinarith [norm_nonneg D.b]
    rw [hb1]
    ring
  have hnorm : ‖B - A‖ = L / 2 := by rw [← dist_eq_norm, dist_comm, P.length]
  have hsq := D.norm_sq (B - A)
  rw [hnorm, he, hy] at hsq
  have hxpos : 0 < ⟪B - A, D.a⟫ := by
    rw [hx]
    positivity
  have hx' : ⟪B - A, D.a⟫ = L / 2 * Real.cos φ := by
    have h1 := Real.sin_sq_add_cos_sq φ
    have h2 : ⟪B - A, D.a⟫ ^ 2 = (L / 2 * Real.cos φ) ^ 2 := by
      linear_combination -hsq - (L / 2) ^ 2 * h1
    exact (sq_eq_sq₀ hxpos.le (by positivity)).mp h2
  have hMa : ⟪M - D.foot, D.a⟫ = L / 4 * Real.cos φ := by
    rw [hf, hM, real_inner_smul_left, hx']
    ring
  have hMb : ⟪M - D.foot, D.b⟫ = L / 4 * Real.sin φ := by
    rw [hf, hM, real_inner_smul_left, hy]
    ring
  have hpos : D.pos M = ((L / 4 : ℝ) : ℂ) *
      (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · rw [EdgeWedge.pos, hMa]
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    · rw [EdgeWedge.pos, hMb]
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  have harg : (D.pos M).arg = φ := by
    rw [hpos]
    exact Complex.arg_mul_cos_add_sin_mul_I (by positivity)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨?_, ?_⟩
  · rw [EdgeWedge.distSq, hMa, hMb]
    linear_combination (L / 4) ^ 2 * Real.sin_sq_add_cos_sq φ
  · intro h
    rw [EdgeWedge.cosine, harg, hν] at h
    set ν := Real.pi / dihedral v i j
    have h1 : Real.cos (ν * Real.pi) ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp h1
      apply P.active (n * 2)
      push_cast
      apply mul_right_cancel₀ Real.pi_ne_zero
      rw [← hn]
      ring
    apply hreg
    rw [mul_assoc, Real.cos_two_mul, mul_comm Real.pi]
    have h2 : (1 - Real.cos (ν * Real.pi)) *
        (2 * Real.cos (ν * φ) ^ 2 - 1 - Real.cos (ν * Real.pi)) = 0 := by
      rw [Real.sin_sq] at h
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h1.symm))

/-- Periodic rays close to a ray that runs along the perpendicular pass through both feet. -/
theorem eventually_through {y : Path} (hy : PeriodicRay v L y) (hA : y 0 = A)
    (hB : y (L / 2) = B) :
    ∀ᶠ z : Path in 𝓝 y, z ∈ rays v L → (∃ t, z t = A) ∧ ∃ t, z t = B := by
  have hL := P.pos
  have hlip := lipschitz_of_periodicRay hy
  have hper := PeriodicRay.periodic hy
  have hB' : y (-(L / 2)) = B := by
    rw [← hB, ← hper (-(L / 2))]
    congr 1
    ring
  have hlen := P.length
  have seg1 (u : ℝ) (hu : u ∈ Icc 0 (L / 2)) : y u ∈ segment ℝ A B ∧ dist A (y u) = u ∧
      dist (y u) B = L / 2 - u := by
    have h1 := between hlip hu (by rw [hA, hB, hlen, sub_zero])
    rwa [hA, hB, sub_zero] at h1
  have seg2 (u : ℝ) (hu : u ∈ Icc (-(L / 2)) 0) : y u ∈ segment ℝ A B ∧ dist A (y u) = -u ∧
      dist (y u) B = L / 2 + u := by
    have h1 := between hlip hu (by rw [hA, hB', dist_comm, hlen]; ring)
    rw [hA, hB', segment_symm, dist_comm B, dist_comm (y u) A] at h1
    exact ⟨h1.1, by linarith [h1.2.2], by linarith [h1.2.1]⟩
  have nearA (u : ℝ) (hu : u ∈ Icc (-(L / 4)) (L / 4)) : y u ∈ segment ℝ A B ∧ y u ≠ B := by
    rcases le_total 0 u with h | h
    · obtain ⟨h1, -, h2⟩ := seg1 u ⟨h, by linarith [hu.2]⟩
      refine ⟨h1, fun h3 => ?_⟩
      rw [h3, dist_self] at h2
      linarith [hu.2]
    · obtain ⟨h1, -, h2⟩ := seg2 u ⟨by linarith [hu.1], h⟩
      refine ⟨h1, fun h3 => ?_⟩
      rw [h3, dist_self] at h2
      linarith [hu.1]
  have nearB (u : ℝ) (hu : u ∈ Icc (L / 2 - L / 4) (L / 2 + L / 4)) :
      y u ∈ segment ℝ A B ∧ y u ≠ A := by
    rcases le_total u (L / 2) with h | h
    · obtain ⟨h1, h2, -⟩ := seg1 u ⟨by linarith [hu.1], h⟩
      refine ⟨h1, fun h3 => ?_⟩
      rw [h3, dist_self] at h2
      linarith [hu.1]
    · obtain ⟨h1, h2, -⟩ := seg2 (u - L) ⟨by linarith, by linarith [hu.2]⟩
      rw [hper.sub_eq] at h1 h2
      refine ⟨h1, fun h3 => ?_⟩
      rw [h3, dist_self] at h2
      linarith [hu.2]
  have quarter (u : ℝ) (h1 : dist A (y u) = L / 4) (h2 : dist (y u) B = L / 4) :
      y u - A = (1 / 2 : ℝ) • (B - A) := by
    have h3 : y u = midpoint ℝ A B :=
      eq_midpoint_of_dist_eq_half (by rw [h1, hlen]; ring) (by rw [h2, hlen]; ring)
    rw [h3, midpoint_sub_left, invOf_eq_inv, one_div]
  have qp := seg1 (L / 4) ⟨by linarith, by linarith⟩
  have qm := seg2 (-(L / 4)) ⟨by linarith, by linarith⟩
  have q1 := quarter (L / 4) qp.2.1 (by rw [qp.2.2]; ring)
  have q2 := quarter (-(L / 4)) (by rw [qm.2.1]; ring) (by rw [qm.2.2]; ring)
  obtain ⟨D, hf, hν, hgi, hgj, ni, nj, hα, haa, hbb, hab, hae, hbe, -⟩ :=
    exists_edgeWedge P.independent P.ne P.A_i P.A_j
  obtain ⟨s1, o1⟩ := P.not_optical D hf hν hgi hgj ni nj hα haa hbb hab hae hbe q1
  have eqM : y (-(L / 4)) = y (L / 4) := by
    have h1 := q2.trans q1.symm
    exact sub_left_injective h1
  have hin (u : ℝ) : Inside v (y u) := by
    obtain ⟨Γ, -, -, hs⟩ := hy
    rw [← hs, ← lift_space]
    exact (lift (Γ u)).property.1
  have hδ : 0 < L / 4 := by positivity
  have offB (u : ℝ) (hu : u ∈ Icc (-(L / 4)) (L / 4)) (m : Face) (hi : m ≠ i) (hj : m ≠ j) :
      0 < bary v m (y u) := by
    obtain ⟨h1, h2⟩ := nearA u hu
    rcases P.cover m with rfl | rfl | rfl | rfl
    · exact (hi rfl).elim
    · exact (hj rfl).elim
    · exact bary_pos_of_segment P.A_k P.B_k h1 h2
    · exact bary_pos_of_segment P.A_l P.B_l h1 h2
  have offA (u : ℝ) (hu : u ∈ Icc (L / 2 - L / 4) (L / 2 + L / 4)) :
      0 < bary v i (y u) ∧ 0 < bary v j (y u) := by
    obtain ⟨h1, h2⟩ := nearB u hu
    rw [segment_symm] at h1
    exact ⟨bary_pos_of_segment P.B_i P.A_i h1 h2, bary_pos_of_segment P.B_j P.A_j h1 h2⟩
  have hquarter : L / 4 ∈ Icc (L / 2 - L / 4) (L / 2 + L / 4) := ⟨by linarith, by linarith⟩
  have wM : y (L / 4) ∈ edgeRegion v i j :=
    ⟨Or.inl (offA _ hquarter).1, offB _ ⟨by linarith, le_rfl⟩⟩
  have meets := D.eventually_meets y hδ (pow_pos hδ 2)
    (by rw [hA, EdgeWedge.distSq, hf, sub_self, inner_zero_left, inner_zero_left]; ring)
    (by rw [eqM]; exact s1) s1 (hin _) (hin _) (by rw [eqM]; exact wM) wM (by rw [eqM]; exact o1)
  have openA : IsOpen {x : Point | ∀ m, m ≠ i → m ≠ j → 0 < bary v m x} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun m => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_bary m)
  have openB : IsOpen {x : Point | 0 < bary v i x ∧ 0 < bary v j x} :=
    (isOpen_lt continuous_const (continuous_bary i)).inter
      (isOpen_lt continuous_const (continuous_bary j))
  have evA := ContinuousMap.eventually_mapsTo (f := y) isCompact_Icc openA offB
  have evB := ContinuousMap.eventually_mapsTo (f := y) isCompact_Icc openB offA
  have corner : shiftPath y (L / 2) (L / 4) + shiftPath y (L / 2) (-(L / 4)) -
      (2 : ℝ) • shiftPath y (L / 2) 0 = A - B := by
    have e1 : shiftPath y (L / 2) (L / 4) = y (L / 4) := by
      change y (L / 4 + L / 2) = _
      rw [← eqM, ← hper (-(L / 4))]
      congr 1
      ring
    have e2 : shiftPath y (L / 2) (-(L / 4)) = y (L / 4) := by
      change y (-(L / 4) + L / 2) = _
      congr 1
      ring
    have e3 : shiftPath y (L / 2) 0 = B := by
      change y (0 + L / 2) = _
      rw [zero_add, hB]
    rw [e1, e2, e3, eq_add_of_sub_eq q1]
    module
  have shiftTendsto : Tendsto (fun z : Path => shiftPath z (L / 2)) (𝓝 y)
      (𝓝 (shiftPath y (L / 2))) := (continuous_shiftPath_apply (L / 2)).tendsto y
  have touchK := shiftTendsto.eventually (eventually_touches (v := v) (shiftPath y (L / 2))
    (I := {l}) (w := grad v k) (by rintro m rfl; rw [real_inner_comm, P.orthogonal]) hδ
    (by rw [corner, real_inner_comm, ← bary_sub, P.B_k, sub_zero]; exact P.A_k.ne'))
  have touchL := shiftTendsto.eventually (eventually_touches (v := v) (shiftPath y (L / 2))
    (I := {k}) (w := grad v l) (by rintro m rfl; exact P.orthogonal) hδ
    (by rw [corner, real_inner_comm, ← bary_sub, P.B_l, sub_zero]; exact P.A_l.ne'))
  filter_upwards [meets, evA, evB, touchK, touchL] with z hz1 hz2 hz3 hz4 hz5 hz
  have zlip := lipschitz_of_periodicRay hz
  have zper := PeriodicRay.periodic hz
  have zin (u : ℝ) (m : Face) : 0 ≤ bary v m (z u) := by
    obtain ⟨Γ, -, -, hs⟩ := hz
    rw [← hs, ← lift_space]
    exact (lift (Γ u)).property.1 m
  obtain ⟨t₁, ht₁, a₁, a₂⟩ : ∃ t ∈ Icc (-(L / 4)) (L / 4),
      bary v i (z t) = 0 ∧ bary v j (z t) = 0 := by
    obtain ⟨Γ, hΓ, -, hs⟩ := hz
    have h1 := hz1 Γ hΓ hs
    push Not at h1
    obtain ⟨t, ht, h2⟩ := h1
    have h3 : ¬ (0 < bary v i (z t) ∨ 0 < bary v j (z t)) := fun h => h2 ⟨h, hz2 ht⟩
    push Not at h3
    exact ⟨t, ht, le_antisymm h3.1 (zin t i), le_antisymm h3.2 (zin t j)⟩
  have hshift (t : ℝ) (ht : t ∈ Icc (-(L / 4)) (L / 4)) :
      t + L / 2 ∈ Icc (L / 2 - L / 4) (L / 2 + L / 4) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨Γ', hΓ', -, hs'⟩ := periodicRay_shiftPath hz (L / 2)
  obtain ⟨t₂, ht₂, b₁⟩ : ∃ t ∈ Icc (L / 2 - L / 4) (L / 2 + L / 4), bary v k (z t) = 0 := by
    have h1 := hz4 Γ' hΓ' hs'
    push Not at h1
    obtain ⟨t, ht, h2⟩ := h1
    refine ⟨t + L / 2, hshift t ht, ?_⟩
    have h3 : ¬ ∀ m ∉ ({l} : Set Face), 0 < bary v m (z (t + L / 2)) := h2
    push Not at h3
    obtain ⟨m, hm, h4⟩ := h3
    have h5 := hz3 (hshift t ht)
    rcases P.cover m with rfl | rfl | rfl | rfl
    · exact absurd h5.1 (not_lt.mpr h4)
    · exact absurd h5.2 (not_lt.mpr h4)
    · exact le_antisymm h4 (zin _ _)
    · exact absurd rfl hm
  obtain ⟨t₃, ht₃, b₂⟩ : ∃ t ∈ Icc (L / 2 - L / 4) (L / 2 + L / 4), bary v l (z t) = 0 := by
    have h1 := hz5 Γ' hΓ' hs'
    push Not at h1
    obtain ⟨t, ht, h2⟩ := h1
    refine ⟨t + L / 2, hshift t ht, ?_⟩
    have h3 : ¬ ∀ m ∉ ({k} : Set Face), 0 < bary v m (z (t + L / 2)) := h2
    push Not at h3
    obtain ⟨m, hm, h4⟩ := h3
    have h5 := hz3 (hshift t ht)
    rcases P.cover m with rfl | rfl | rfl | rfl
    · exact absurd h5.1 (not_lt.mpr h4)
    · exact absurd h5.2 (not_lt.mpr h4)
    · exact absurd rfl hm
    · exact le_antisymm h4 (zin _ _)
  have hd (a b : ℝ) (h : a ≤ b) : dist (z a) (z b) ≤ b - a := by
    have h1 := zlip.dist_le_mul a b
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)] at h1
  have hle : dist (z t₁) (z t₂) + dist (z t₂) (z t₃) + dist (z t₃) (z t₁) ≤ L := by
    rcases le_total t₂ t₃ with h | h
    · have h1 := hd t₁ t₂ (by linarith [ht₁.2, ht₂.1])
      have h2 := hd t₂ t₃ h
      have h3 := hd t₃ (t₁ + L) (by linarith [ht₁.1, ht₃.2])
      rw [zper t₁] at h3
      linarith
    · have h1 := hd t₁ t₃ (by linarith [ht₁.2, ht₃.1])
      have h2 := hd t₃ t₂ h
      have h3 := hd t₂ (t₁ + L) (by linarith [ht₁.1, ht₂.2])
      rw [zper t₁] at h3
      rw [dist_comm (z t₁) (z t₂), dist_comm (z t₂) (z t₃), dist_comm (z t₃) (z t₁)]
      linarith
  obtain ⟨c1, c2, -⟩ := P.triangle a₁ a₂ b₁ b₂ hle
  exact ⟨⟨t₁, c1⟩, ⟨t₂, c2⟩⟩

end Perpendicular

end HearingTetrahedra.Wave.OrbitCover
