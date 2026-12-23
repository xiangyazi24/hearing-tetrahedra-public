import HearingTetrahedra.Wave.RowEvaluation.BandDevelopment
import HearingTetrahedra.Wave.RowEvaluation.BandPieceChains

/-!
# A piece in the common strip

The chain of a piece is developed into the fixed strip of the band. If a tuple on a line of the
strip lies in the developed support of the piece, then the member of the family with the same
parameter and phase visits the piece. The development agrees, up to motions of the marks and one
reflection of the normal coordinate, with frames along this member that do not depend on the
piece.
-/

noncomputable section

open Filter Function MeasureTheory Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {m : ℕ} {ι : Type*} {L width σ : ℝ} {z : ι → ℝ → Path}
  {Φ : MarkedPoint m → ℝ} {η δ d₀ ρ : ℝ} {E : OrthonormalBasis (Fin 3) ℝ Point} {p : Point}
  {G : Point ≃ᵃⁱ[ℝ] Point}

/-- The point of the strip with the given coordinates. -/
def stripPoint (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (S Y : ℝ) : Point :=
  p + S • E 0 + Y • E 1

/-- The glide moves the longitudinal coordinate. -/
theorem IsGlide.apply_stripPoint (h : IsGlide G E p L) (S Y : ℝ) :
    G (stripPoint E p S Y) = stripPoint E p (S + L) Y := by
  rw [stripPoint, motion_add, motion_add, h.base, map_smul, map_smul, h.along, h.across,
    stripPoint]
  module

/-- The powers of the glide fix the directions of the plane and move the points of the plane. -/
theorem IsGlide.zpow_stripPoint (h : IsGlide G E p L) (r : ℤ) :
    (∀ S Y, (G ^ r) (stripPoint E p S Y) = stripPoint E p (S + r * L) Y) ∧
      (G ^ r).linearIsometryEquiv (E 0) = E 0 ∧ (G ^ r).linearIsometryEquiv (E 1) = E 1 := by
  have h1 : ∀ S Y, (G ^ r) (stripPoint E p S Y) = stripPoint E p (S + r * L) Y := by
    induction r using Int.induction_on with
    | zero =>
      intro S Y
      rw [zpow_zero, Int.cast_zero, zero_mul, add_zero]
      rfl
    | succ r ih =>
      intro S Y
      rw [zpow_add_one]
      change (G ^ (r : ℤ)) (G _) = _
      rw [h.apply_stripPoint, ih]
      congr 1
      push_cast
      ring
    | pred r ih =>
      intro S Y
      rw [zpow_sub_one]
      change (G ^ (-(r : ℤ))) (G⁻¹ _) = _
      have h2 : G⁻¹ (stripPoint E p S Y) = stripPoint E p (S - L) Y := by
        have h3 := h.apply_stripPoint (S - L) Y
        rw [sub_add_cancel] at h3
        rw [← h3]
        exact G.symm_apply_apply _
      rw [h2, ih]
      congr 1
      push_cast
      ring
  refine ⟨h1, ?_, ?_⟩
  · have h2 : (G ^ r).linearIsometryEquiv (E 0) =
        (G ^ r) (stripPoint E p 1 0) - (G ^ r) (stripPoint E p 0 0) := by
      rw [show stripPoint E p 1 0 = stripPoint E p 0 0 + E 0 by simp only [stripPoint]; module,
        motion_add, add_sub_cancel_left]
    rw [h2, h1, h1]
    simp only [stripPoint]
    module
  · have h2 : (G ^ r).linearIsometryEquiv (E 1) =
        (G ^ r) (stripPoint E p 0 1) - (G ^ r) (stripPoint E p 0 0) := by
      rw [show stripPoint E p 0 1 = stripPoint E p 0 0 + E 1 by simp only [stripPoint]; module,
        motion_add, add_sub_cancel_left]
    rw [h2, h1, h1]
    simp only [stripPoint]
    module

/-- The next mark on a line of the strip, moved by the motion of the gap, is the end of the
gap. -/
theorem IsGlide.closedMotions_stripPoint (h : IsGlide G E p L) {t : Fin (m + 1) → ℝ}
    (hL : ∑ j, t j = L) (S Y : ℝ) (j : Fin (m + 1)) :
    closedMotions m G j (stripPoint E p (S + markTime t (j + 1)) Y) =
      stripPoint E p (S + markTime t j) Y + t j • E 0 := by
  induction j using Fin.lastCases with
  | last =>
    rw [closedMotions_last, Fin.last_add_one, markTime_zero_eq, add_zero, h.apply_stripPoint,
      ← hL, ← markTime_last_eq]
    simp only [stripPoint]
    module
  | cast j =>
    rw [closedMotions_castSucc, Fin.coeSucc_eq_succ, markTime_succ_eq]
    change stripPoint E p _ Y = _
    simp only [stripPoint]
    module

/-- The same member with a phase that differs by periods. -/
theorem DirectedBand.timeShift_add_period (hz : DirectedBand v L width z) {i : ι} {s : ℝ}
    (hs : s ∈ Icc 0 width) (φ : ℝ) (k : ℤ) :
    timeShift (z i s) (φ + k * L) = timeShift (z i s) φ := by
  ext1 u
  rw [timeShift_apply, timeShift_apply, ← add_assoc]
  exact (PeriodicRay.periodic (hz.rays_mem i s hs)).int_mul k (u + φ)

variable {P : RemainderPiece v m (bandCore width σ z) Φ η δ d₀} {C : PieceCenter P ρ}
  {ζ ζ' : MarkedPoint m} {s Y S φ : ℝ} {d d' n : Fin (m + 1) → Point}
  {M M' F : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}

/-- The development of the chain of a ray of a piece: motions that move the lines of the strip to
the lines of the chain, such that the developed chain closes with the glide. -/
structure Develops (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (G : Point ≃ᵃⁱ[ℝ] Point)
    (C : PieceCenter P ρ) (ζ : MarkedPoint m) (s φ : ℝ) (d n : Fin (m + 1) → Point)
    (M F : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) : Prop where
  /-- The transverse field at the mark in the interior. -/
  normal : n C.a = C.n
  /-- The transverse field is parallel. -/
  parallel : ∀ j, (M j).linearIsometryEquiv (n (j + 1)) = n j
  /-- The points of the ray. -/
  point : ∀ j, F j (stripPoint E p (φ + markTime ζ.2 j) s) = ζ.1 j
  /-- The velocities. -/
  along : ∀ j, (F j).linearIsometryEquiv (E 0) = d j
  /-- The transverse directions. -/
  across : ∀ j, (F j).linearIsometryEquiv (E 1) = n j
  /-- The developed chain. -/
  chain : ∀ j x, M j (F (j + 1) x) = F j (closedMotions m G j x)

/-- Every ray of a piece has a development. -/
theorem PieceRay.exists_develops (hv : AffineIndependent ℝ v) (hσ : 0 < σ)
    (hz : DirectedBand v L width z) (hB : BandScale v L width z d₀ δ ρ) (hη : 0 < η)
    (h : PieceRay C L ζ s φ d M) (hG : IsGlide G E p L) :
    ∃ n F, Develops E p G C ζ s φ d n M F := by
  obtain ⟨n, hna, hn, hnd, hnM, -⟩ := h.exists_parallel hv hσ hz hB hη
  obtain ⟨F, hF, hc⟩ := h.chain.exists_development h.length hn hnd hnM h.sign hG φ s
  exact ⟨n, F, hna, hnM, fun j => (hF j).1, fun j => (hF j).2.1, fun j => (hF j).2.2, hc⟩

/-- The development of another line of the strip. -/
theorem Develops.apply_stripPoint (hF : Develops E p G C ζ s φ d n M F) (j : Fin (m + 1))
    (S' Y : ℝ) : F j (stripPoint E p S' Y) =
      ζ.1 j + ((S' - φ - markTime ζ.2 j) • d j + (Y - s) • n j) := by
  rw [show stripPoint E p S' Y = stripPoint E p (φ + markTime ζ.2 j) s +
    ((S' - φ - markTime ζ.2 j) • E 0 + (Y - s) • E 1) by simp only [stripPoint]; module,
    motion_add, map_add, map_smul, map_smul, hF.point, hF.along, hF.across]

/-- **Lines of the strip in the support of a piece are members of the band.** -/
theorem Develops.exists_visit (hv : AffineIndependent ℝ v) (hσ : 0 < σ)
    (hz : DirectedBand v L width z) (hB : BandScale v L width z d₀ δ ρ) (hη : 0 < η)
    (hΦ : SeesBand v L δ (bandCore width σ z) (tsupport P.u)) (hG : IsGlide G E p L)
    (h : PieceRay C L ζ s φ d M) (hF : Develops E p G C ζ s φ d n M F)
    {t : Fin (m + 1) → ℝ} (hL : ∑ j, t j = L) (r : ℤ)
    (hmem : ((fun j => F j ((G ^ r) (stripPoint E p (S + markTime t j) Y)), t) :
      MarkedPoint m) ∈ tsupport P.u) :
    Y ∈ Icc σ (width - σ) ∧
      ((fun j => timeShift (z C.i Y) S (markTime t j), t) : MarkedPoint m) ∈ tsupport P.u := by
  have hT := P.tupleBalls hη
  have hpt (j) : (G ^ r) (stripPoint E p (S + markTime t j) Y) =
      stripPoint E p (S + r * L + markTime t j) Y := by
    rw [(hG.zpow_stripPoint r).1]
    congr 1
    ring
  simp only [hpt] at hmem
  have hu : UnfoldsAlong M d
      ((fun j => F j (stripPoint E p (S + r * L + markTime t j) Y), t) : MarkedPoint m) := by
    refine fun j => ⟨h.chain.unit j, ?_, (h.chain.carries j).2⟩
    change M j (F (j + 1) (stripPoint E p (S + r * L + markTime t (j + 1)) Y)) -
      F j (stripPoint E p (S + r * L + markTime t j) Y) = t j • d j
    rw [hF.chain, hG.closedMotions_stripPoint hL, motion_add, map_smul, hF.along]
    abel
  obtain ⟨y, hy, h1, -, -⟩ := exists_ray_and_chain hv hT P.inner h.chain.mem
    (fun j => Metric.closedBall_subset_ball (by linarith [P.radius_pos j])
      (P.mem_closedBall hmem j)) (P.delay_mem _ hmem) hu
  choose g hg hgz using h1
  have hg' (j) : g j ∈ contactGroup v (P.K j) := by
    rw [← P.faces_mark]
    exact hg j
  have h3 := P.motion_mem_tsupport hg' hmem
  obtain ⟨s₁, φ₁, d₁, M₁, rfl, h4⟩ := C.exists_pieceRay hv hσ hz hB hη hΦ h3 hy hgz
  have hga : g C.a = 1 := by
    have h5 := hg C.a
    rw [C.faces] at h5
    exact eq_one_of_mem_empty h5
  -- the parameters are read off at the mark in the interior
  have h5 := h4.mark
  dsimp only at h5
  rw [hga] at h5
  have h6 : F C.a (stripPoint E p (S + r * L + markTime t C.a) Y) =
      P.base (markTime P.delays C.a) + (φ₁ - C.φ + (markTime t C.a - markTime P.delays C.a)) •
        C.c + (s₁ - C.s) • C.n := h5
  rw [hF.apply_stripPoint, h.mark, h.velocity, hF.normal] at h6
  have h7 : (S + r * L - φ₁) • C.c + (Y - s₁) • C.n = 0 := by
    have h8 := sub_eq_zero.mpr h6
    rw [← h8]
    module
  obtain ⟨h8, h9⟩ := abs_coordinates_le C.norm_n C.norm_c C.orth (S + r * L - φ₁) (Y - s₁)
  rw [h7, norm_zero] at h8 h9
  have h10 : φ₁ = S + r * L := (sub_eq_zero.mp (abs_nonpos_iff.mp h8)).symm
  have h11 : s₁ = Y := (sub_eq_zero.mp (abs_nonpos_iff.mp h9)).symm
  subst h10 h11
  refine ⟨h4.s_mem, ?_⟩
  have hs' : s₁ ∈ Icc 0 width := ⟨hσ.le.trans h4.s_mem.1, by linarith [h4.s_mem.2]⟩
  have h12 : (fun j => g j (F j (stripPoint E p (S + r * L + markTime t j) s₁))) =
      fun j => timeShift (z C.i s₁) S (markTime t j) := by
    funext j
    rw [← hz.timeShift_add_period hs' S r]
    exact hgz j
  rw [← h12]
  exact h3

/-- **The development agrees with frames along the visiting member.** The frames `H` are carried
along the member by its own transfer motions, and at the first mark their transverse vector is the
derivative of the family. -/
theorem Develops.exists_frames (hv : AffineIndependent ℝ v) (hσ : 0 < σ)
    (hz : DirectedBand v L width z) (hB : BandScale v L width z d₀ δ ρ) (hη : 0 < η)
    (hG : IsGlide G E p L) (h : PieceRay C L ζ s φ d M)
    (hF : Develops E p G C ζ s φ d n M F) (k : ℤ) (h' : PieceRay C L ζ' Y (S + k * L) d' M')
    {H : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point} (hH0 : H 0 (stripPoint E p S Y) = ζ'.1 0)
    (hHd : (H 0).linearIsometryEquiv (E 0) = d' 0) {N : Point}
    (hHn : (H 0).linearIsometryEquiv (E 1) = N)
    (hHs : ∀ j : Fin m, H j.succ = (M' j.castSucc)⁻¹ * H j.castSucc) {u : ℝ}
    (hu : u ∈ Icc 0 (ζ'.2 0)) (hin : ∀ k, 0 < bary v k (ζ'.1 0 + u • d' 0))
    (hN : ∀ᶠ β in 𝓝[>] (0 : ℝ), timeShift (z C.i (Y + β)) S u = ζ'.1 0 + u • d' 0 + β • N) :
    ∃ g : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point, (∀ j, g j ∈ contactGroup v (P.K j)) ∧
      ((∀ j x, g j (F j ((G ^ k) x)) = H j x) ∨
        ∀ j x, g j (F j ((G ^ k) x)) = H j (bandMirror E p 2 x)) := by
  obtain ⟨g, hg, hc, hM⟩ := h.exists_compare hv hη h' hF.normal hF.parallel
  obtain ⟨n', hna', -, -, hnM', hn'⟩ := h'.exists_parallel hv hσ hz hB hη
  have hga : g C.a = 1 := by
    have h1 := hg C.a
    rw [P.deep_free C.a C.deep] at h1
    exact eq_one_of_mem_empty h1
  -- the transverse fields correspond
  have hgn (j) : (g j).linearIsometryEquiv (n j) = n' j := by
    refine cyclic_induction (P := fun j => (g j).linearIsometryEquiv (n j) = n' j) C.a ?_
      (fun j hj => ?_) j
    · rw [hga, hna', hF.normal]
      rfl
    · apply (M' j).linearIsometryEquiv.injective
      rw [hnM', ← hj, hM j]
      change (g j).linearIsometryEquiv ((M j).linearIsometryEquiv
        ((g (j + 1))⁻¹.linearIsometryEquiv ((g (j + 1)).linearIsometryEquiv (n (j + 1))))) = _
      have h1 : (g (j + 1))⁻¹.linearIsometryEquiv ((g (j + 1)).linearIsometryEquiv (n (j + 1))) =
          n (j + 1) := (g (j + 1)).linearIsometryEquiv.symm_apply_apply _
      rw [h1, hF.parallel]
  have hY : Y ∈ Ioo 0 width := ⟨hσ.trans_le h'.s_mem.1, by linarith [h'.s_mem.2]⟩
  have hnN : n' 0 = N := by
    have h1 : ∀ᶠ β in 𝓝[>] (0 : ℝ), β ∈ Ioo 0 (width - Y) :=
      Ioo_mem_nhdsGT (by linarith [hY.2])
    obtain ⟨β, ⟨h2, h3⟩, h4⟩ := (((hn' 0 u hu hin).and hN).and h1).exists
    rw [markTime_zero_eq, zero_add, hz.timeShift_add_period
      ⟨by linarith [hY.1, h4.1], by linarith [h4.2]⟩, h3, add_right_inj] at h2
    exact (smul_right_injective Point h4.1.ne' h2).symm
  have hA0 : ∀ j, g j (F j ((G ^ k) (stripPoint E p (S + markTime ζ'.2 j) Y))) = ζ'.1 j := by
    intro j
    rw [(hG.zpow_stripPoint k).1, hF.apply_stripPoint, ← (hc j).1]
    congr 2
    module
  have hflip : (∀ x, (g 0 * F 0 * G ^ k) x = H 0 x) ∨
      ∀ x, (g 0 * F 0 * G ^ k) x = H 0 (bandMirror E p 2 x) := by
    refine eq_or_eq_flip (a := stripPoint E p S Y) ?_ ?_ ?_ ?_
    · rw [stripPoint, add_assoc, add_sub_cancel_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, E.inner_eq_ite, E.inner_eq_ite, if_neg (by decide),
        if_neg (by decide), mul_zero, mul_zero, add_zero]
    · have h1 := hA0 0
      rw [markTime_zero_eq, add_zero] at h1
      rw [hH0, ← h1]
      rfl
    · change (g 0).linearIsometryEquiv ((F 0).linearIsometryEquiv
        ((G ^ k).linearIsometryEquiv (E 0))) = _
      rw [(hG.zpow_stripPoint k).2.1, hF.along, (hc 0).2, hHd]
    · change (g 0).linearIsometryEquiv ((F 0).linearIsometryEquiv
        ((G ^ k).linearIsometryEquiv (E 1))) = _
      rw [(hG.zpow_stripPoint k).2.2, hF.across, hgn, hnN, hHn]
  have hstep (j : Fin m) (x : Point) : g j.succ (F j.succ ((G ^ k) x)) =
      (M' j.castSucc)⁻¹ (g j.castSucc (F j.castSucc ((G ^ k) x))) := by
    have h1 := hF.chain j.castSucc ((G ^ k) x)
    rw [closedMotions_castSucc, Fin.coeSucc_eq_succ] at h1
    change M j.castSucc (F j.succ ((G ^ k) x)) = F j.castSucc ((G ^ k) x) at h1
    have h2 := hM j.castSucc
    rw [Fin.coeSucc_eq_succ] at h2
    have h3 : M' j.castSucc (g j.succ (F j.succ ((G ^ k) x))) =
        g j.castSucc (F j.castSucc ((G ^ k) x)) := by
      rw [h2, ← h1]
      change g j.castSucc (M j.castSucc ((g j.succ)⁻¹ (g j.succ (F j.succ ((G ^ k) x))))) = _
      have h4 : (g j.succ)⁻¹ (g j.succ (F j.succ ((G ^ k) x))) = F j.succ ((G ^ k) x) :=
        (g j.succ).symm_apply_apply _
      rw [h4]
    rw [← h3]
    exact ((M' j.castSucc).symm_apply_apply _).symm
  refine ⟨g, hg, hflip.imp (fun h0 j => ?_) fun h0 j => ?_⟩
  · induction j using Fin.induction with
    | zero => exact h0
    | succ j ih =>
      intro x
      rw [hstep, ih, hHs]
      rfl
  · induction j using Fin.induction with
    | zero => exact h0
    | succ j ih =>
      intro x
      rw [hstep, ih, hHs]
      rfl

end HearingTetrahedra.Wave.RowEvaluation
