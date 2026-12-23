import HearingTetrahedra.Wave.RowEvaluation.BandExpansion
import HearingTetrahedra.Wave.RowEvaluation.BandStripAverage

/-!
# The common development of a band

The chain of a closed ray of a band is moved to a fixed plane strip. The ray becomes a line of the
strip, its neighbours become parallel lines, and the chain closes with a fixed glide.
-/

noncomputable section

open Filter Function MeasureTheory Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {m : ℕ} {E : OrthonormalBasis (Fin 3) ℝ Point} {p : Point} {L : ℝ}

/-- A point in the coordinates of a basis. -/
theorem sum_coordinates (E : OrthonormalBasis (Fin 3) ℝ Point) (x : Point) :
    x = ⟪x, E 0⟫ • E 0 + ⟪x, E 1⟫ • E 1 + ⟪x, E 2⟫ • E 2 := by
  conv_lhs => rw [← E.sum_repr x]
  simp only [Fin.sum_univ_three, E.repr_apply_apply, real_inner_comm]

/-- The motion with the given orthonormal frame at a given point. -/
def frameMotion (E F : OrthonormalBasis (Fin 3) ℝ Point) (a b : Point) : Point ≃ᵃⁱ[ℝ] Point :=
  ((AffineIsometryEquiv.vaddConst ℝ a).symm.trans
    (E.equiv F (Equiv.refl _)).toAffineIsometryEquiv).trans (AffineIsometryEquiv.vaddConst ℝ b)

/-- The base point of the frame. -/
theorem frameMotion_base (E F : OrthonormalBasis (Fin 3) ℝ Point) (a b : Point) :
    frameMotion E F a b a = b := by
  change (E.equiv F (Equiv.refl _)) (a - a) + b = b
  rw [sub_self, map_zero, zero_add]

/-- The vectors of the frame. -/
theorem frameMotion_linear (E F : OrthonormalBasis (Fin 3) ℝ Point) (a b : Point) (i : Fin 3) :
    (frameMotion E F a b).linearIsometryEquiv (E i) = F i := by
  have h : (frameMotion E F a b).linearIsometryEquiv (E i) =
      frameMotion E F a b (a + E i) - frameMotion E F a b a := by
    rw [motion_add, add_sub_cancel_left]
  rw [h, frameMotion_base]
  change (E.equiv F (Equiv.refl _)) (a + E i - a) + b - b = F i
  rw [add_sub_cancel_left, add_sub_cancel_right, OrthonormalBasis.equiv_apply_basis]
  rfl

/-- Two motions that agree at a point and on a frame are equal. -/
theorem motion_ext_frame {M N : Point ≃ᵃⁱ[ℝ] Point} (E : OrthonormalBasis (Fin 3) ℝ Point)
    {a : Point} (h : M a = N a)
    (hE : ∀ i, M.linearIsometryEquiv (E i) = N.linearIsometryEquiv (E i)) : M = N := by
  have h1 : M.linearIsometryEquiv = N.linearIsometryEquiv := by
    refine LinearIsometryEquiv.toLinearEquiv_injective (LinearEquiv.toLinearMap_injective ?_)
    exact E.toBasis.ext fun i => by simpa using hE i
  refine AffineIsometryEquiv.ext fun x => ?_
  rw [show x = a + (x - a) by abel, motion_add, motion_add, h, h1]

/-- A unit vector that is orthogonal to two vectors of a frame is the third one up to the sign. -/
theorem normal_eq_or (E : OrthonormalBasis (Fin 3) ℝ Point) {u : Point} (hu : ‖u‖ = 1)
    (h0 : ⟪u, E 0⟫ = 0) (h1 : ⟪u, E 1⟫ = 0) : u = E 2 ∨ u = -E 2 := by
  have h := sum_coordinates E u
  rw [h0, h1, zero_smul, zero_smul, zero_add, zero_add] at h
  have h2 : |⟪u, E 2⟫| = 1 := by
    have h3 := congrArg norm h
    rw [hu, norm_smul, E.norm_eq_one, mul_one, Real.norm_eq_abs] at h3
    exact h3.symm
  rcases (abs_eq zero_le_one).mp h2 with h3 | h3
  · left
    rw [h, h3, one_smul]
  · right
    rw [h, h3, neg_one_smul]

/-- Two orthogonal unit vectors extend to a frame. -/
theorem exists_frame {d n : Point} (hd : ‖d‖ = 1) (hn : ‖n‖ = 1) (h : ⟪n, d⟫ = 0) :
    ∃ F : OrthonormalBasis (Fin 3) ℝ Point, F 0 = d ∧ F 1 = n := by
  have h1 : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict ![d, n, 0]) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      rcases hi with rfl | hi
      · exact hd
      · rw [mem_singleton_iff] at hi
        subst hi
        exact hn
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have h2 : i ≠ j := fun h => hij (Subtype.ext h)
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · exact absurd rfl h2
      · rw [mem_singleton_iff] at hj
        subst hj
        change ⟪d, n⟫ = 0
        rw [real_inner_comm, h]
      · rw [mem_singleton_iff] at hi
        subst hi
        exact h
      · rw [mem_singleton_iff] at hi hj
        exact absurd (hi.trans hj.symm) h2
  obtain ⟨F, hF⟩ := h1.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨F, hF 0 (by simp), hF 1 (by simp)⟩

/-- The frame with the opposite normal. -/
theorem exists_flipped_frame (E : OrthonormalBasis (Fin 3) ℝ Point) :
    ∃ F : OrthonormalBasis (Fin 3) ℝ Point, F 0 = E 0 ∧ F 1 = E 1 ∧ F 2 = -E 2 := by
  have h (i : Fin 3) : (E.map (bandMirrorIso E 0 2).linearIsometryEquiv) i =
      E i - (2 * ⟪E i, E 2⟫) • E 2 := by
    have h1 := motion_add (bandMirrorIso E 0 2) 0 (E i)
    have h2 : (bandMirrorIso E 0 2).linearIsometryEquiv (E i) =
        bandMirrorIso E 0 2 (0 + E i) - bandMirrorIso E 0 2 0 := by
      rw [h1, add_sub_cancel_left]
    rw [OrthonormalBasis.map_apply, h2, bandMirrorIso_apply, bandMirrorIso_apply, bandMirror,
      bandMirror]
    simp
  refine ⟨E.map (bandMirrorIso E 0 2).linearIsometryEquiv, ?_, ?_, ?_⟩
  · rw [h, E.inner_eq_ite, if_neg (by decide)]
    simp
  · rw [h, E.inner_eq_ite, if_neg (by decide)]
    simp
  · rw [h, E.inner_eq_ite, if_pos rfl]
    module

/-- Every strip has a glide. -/
theorem exists_isGlide (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (L : ℝ) :
    ∃ G : Point ≃ᵃⁱ[ℝ] Point, IsGlide G E p L := by
  obtain ⟨F, h0, h1, h2⟩ := exists_flipped_frame E
  refine ⟨frameMotion E F p (p + L • E 0), frameMotion_base _ _ _ _, ?_, ?_, ?_⟩
  · rw [frameMotion_linear, h0]
  · rw [frameMotion_linear, h1]
  · rw [frameMotion_linear, h2]

/-- Two motions that agree on the plane of the strip differ at most by the reflection of the
normal coordinate. -/
theorem eq_or_eq_flip {A H : Point ≃ᵃⁱ[ℝ] Point} {a : Point} (ha : ⟪a - p, E 2⟫ = 0)
    (h : A a = H a) (h0 : A.linearIsometryEquiv (E 0) = H.linearIsometryEquiv (E 0))
    (h1 : A.linearIsometryEquiv (E 1) = H.linearIsometryEquiv (E 1)) :
    (∀ x, A x = H x) ∨ ∀ x, A x = H (bandMirror E p 2 x) := by
  have hin (i : Fin 3) (hi : A.linearIsometryEquiv (E i) = H.linearIsometryEquiv (E i))
      (hi2 : i ≠ 2) : ⟪H.linearIsometryEquiv.symm (A.linearIsometryEquiv (E 2)), E i⟫ = 0 := by
    rw [← H.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply, ← hi,
      LinearIsometryEquiv.inner_map_map, E.inner_eq_ite, if_neg hi2.symm]
  have hu : ‖H.linearIsometryEquiv.symm (A.linearIsometryEquiv (E 2))‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, E.norm_eq_one]
  rcases normal_eq_or E hu (hin 0 h0 (by decide)) (hin 1 h1 (by decide)) with h2 | h2
  · left
    have h3 : A = H := by
      refine motion_ext_frame E h fun i => ?_
      fin_cases i
      · exact h0
      · exact h1
      · exact (LinearIsometryEquiv.symm_apply_eq _).mp h2
    exact fun x => h3 ▸ rfl
  · right
    intro x
    have h4 : A.linearIsometryEquiv (E 2) = -H.linearIsometryEquiv (E 2) := by
      rw [← map_neg]
      exact (LinearIsometryEquiv.symm_apply_eq _).mp h2
    have h5 : bandMirror E p 2 x = a + (x - a - (2 * ⟪x - a, E 2⟫) • E 2) := by
      have h6 : ⟪x - p, E 2⟫ = ⟪x - a, E 2⟫ := by
        rw [show x - p = (x - a) + (a - p) by abel, inner_add_left, ha, add_zero]
      rw [bandMirror, h6]
      abel
    rw [h5, motion_add H, ← h]
    conv_lhs => rw [show x = a + (x - a) by abel, motion_add]
    congr 1
    have h7 : H.linearIsometryEquiv (x - a - (2 * ⟪x - a, E 2⟫) • E 2) =
        H.linearIsometryEquiv (x - a) - (2 * ⟪x - a, E 2⟫) • H.linearIsometryEquiv (E 2) := by
      rw [map_sub, map_smul]
    rw [h7]
    conv_lhs => rw [sum_coordinates E (x - a)]
    rw [show H.linearIsometryEquiv (x - a) = H.linearIsometryEquiv (⟪x - a, E 0⟫ • E 0 +
      ⟪x - a, E 1⟫ • E 1 + ⟪x - a, E 2⟫ • E 2) by rw [← sum_coordinates E (x - a)]]
    simp only [map_add, map_smul, h0, h1, h4]
    module

/-- The time of the next mark. -/
theorem markTime_succ_eq (t : Fin (m + 1) → ℝ) (j : Fin m) :
    markTime t j.succ = markTime t j.castSucc + t j.castSucc := by
  have h1 := delay_eq_next t j.castSucc
  rw [dif_pos (by simp)] at h1
  have h2 : (⟨(j.castSucc : ℕ) + 1, by simp⟩ : Fin (m + 1)) =
      j.succ := Fin.ext (by simp)
  rw [h2] at h1
  linarith

/-- The time of the first mark. -/
theorem markTime_zero_eq (t : Fin (m + 1) → ℝ) : markTime t 0 = 0 := by
  rw [markTime, show Finset.Iio (0 : Fin (m + 1)) = ∅ from rfl, Finset.sum_empty]

/-- The time of the last mark. -/
theorem markTime_last_eq (t : Fin (m + 1) → ℝ) :
    markTime t (Fin.last m) + t (Fin.last m) = ∑ j, t j := by
  have h1 := delay_eq_next t (Fin.last m)
  rw [dif_neg (by simp)] at h1
  linarith

/-- **The common development.** The chain of a closed ray of length `L` whose neighbours are
parallel to it, in the directions `n j`, is moved to the plane strip. The motions `F j` take the
strip to the marks: the line at height `s` goes to the ray, with the phase `φ`, and the transverse
direction goes to `n j`. After this change of positions the chain closes with the glide of the
strip. -/
theorem CyclicChain.exists_development {q x d n : Fin (m + 1) → Point} {t : Fin (m + 1) → ℝ}
    {M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point} (h : CyclicChain v q x d t M) (hL : ∑ j, t j = L)
    (hn : ∀ j, ‖n j‖ = 1) (hnd : ∀ j, ⟪n j, d j⟫ = 0)
    (hnM : ∀ j, (M j).linearIsometryEquiv (n (j + 1)) = n j)
    (hdet : ∏ j, motionDet (M j) = -1) {G : Point ≃ᵃⁱ[ℝ] Point} (hG : IsGlide G E p L)
    (φ s : ℝ) :
    ∃ F : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point,
      (∀ j, F j (p + (φ + markTime t j) • E 0 + s • E 1) = x j ∧
        (F j).linearIsometryEquiv (E 0) = d j ∧ (F j).linearIsometryEquiv (E 1) = n j) ∧
      ∀ j y, M j (F (j + 1) y) = F j (closedMotions m G j y) := by
  obtain ⟨b, hb0, hb1⟩ := exists_frame (h.unit 0) (hn 0) (hnd 0)
  let F : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point := fun j =>
    Fin.induction (motive := fun _ => Point ≃ᵃⁱ[ℝ] Point)
      (frameMotion E b (p + φ • E 0 + s • E 1) (x 0)) (fun i A => (M i.castSucc)⁻¹ * A) j
  have hF0 : F 0 = frameMotion E b (p + φ • E 0 + s • E 1) (x 0) := rfl
  have hFs (j : Fin m) : F j.succ = (M j.castSucc)⁻¹ * F j.castSucc := rfl
  have hinv (A : Point ≃ᵃⁱ[ℝ] Point) (y : Point) : A⁻¹ (A y) = y := A.symm_apply_apply y
  have key (j : Fin (m + 1)) : F j (p + (φ + markTime t j) • E 0 + s • E 1) = x j ∧
      (F j).linearIsometryEquiv (E 0) = d j ∧ (F j).linearIsometryEquiv (E 1) = n j := by
    induction j using Fin.induction with
    | zero =>
      rw [markTime_zero_eq, add_zero, hF0, frameMotion_base, frameMotion_linear,
        frameMotion_linear]
      exact ⟨rfl, hb0, hb1⟩
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hc : Carries (M j.castSucc) (x j.succ) (d j.succ)
          (x j.castSucc + t j.castSucc • d j.castSucc) (d j.castSucc) := by
        have h4 := h.carries j.castSucc
        rwa [Fin.coeSucc_eq_succ] at h4
      have hnj : (M j.castSucc).linearIsometryEquiv (n j.succ) = n j.castSucc := by
        have h4 := hnM j.castSucc
        rwa [Fin.coeSucc_eq_succ] at h4
      have hN : Carries (M j.castSucc)⁻¹ (x j.castSucc + t j.castSucc • d j.castSucc)
        (n j.castSucc) (x j.succ) (n j.succ) := Carries.symm ⟨hc.1, hnj⟩
      rw [hFs]
      refine ⟨?_, ?_, ?_⟩
      · change (M j.castSucc)⁻¹ (F j.castSucc _) = _
        rw [show p + (φ + markTime t j.succ) • E 0 + s • E 1 =
          (p + (φ + markTime t j.castSucc) • E 0 + s • E 1) + t j.castSucc • E 0 by
            rw [markTime_succ_eq]; module, motion_add, map_smul, h1, h2]
        exact hN.1
      · change (M j.castSucc)⁻¹.linearIsometryEquiv ((F j.castSucc).linearIsometryEquiv _) = _
        rw [h2]
        exact hc.symm.2
      · change (M j.castSucc)⁻¹.linearIsometryEquiv ((F j.castSucc).linearIsometryEquiv _) = _
        rw [h3]
        exact hN.2
  -- the motions in the strip are trivial except the last one, which is the glide
  have hstep (j : Fin m) : (F j.castSucc)⁻¹ * M j.castSucc * F (j.castSucc + 1) = 1 := by
    rw [Fin.coeSucc_eq_succ, hFs]
    group
  set N : Point ≃ᵃⁱ[ℝ] Point := (F (Fin.last m))⁻¹ * M (Fin.last m) * F 0 with hN
  have hNdet : motionDet N = -1 := by
    have h1 := prod_motionDet_conj (fun j => (F j)⁻¹) M
    rw [hdet, Fin.prod_univ_castSucc] at h1
    simp only [inv_inv, hstep, motionDet_one, Finset.prod_const_one, one_mul,
      Fin.last_add_one] at h1
    exact h1
  obtain ⟨h1, h2, h3⟩ := key 0
  obtain ⟨k1, k2, k3⟩ := key (Fin.last m)
  rw [markTime_zero_eq, add_zero] at h1
  have hlast := h.carries (Fin.last m)
  rw [Fin.last_add_one] at hlast
  have hnl := hnM (Fin.last m)
  rw [Fin.last_add_one] at hnl
  have hNG : N = G := by
    have e0 : N.linearIsometryEquiv (E 0) = E 0 := by
      change (F (Fin.last m))⁻¹.linearIsometryEquiv
        ((M (Fin.last m)).linearIsometryEquiv ((F 0).linearIsometryEquiv (E 0))) = _
      rw [h2, hlast.2, ← k2]
      exact (F (Fin.last m)).linearIsometryEquiv.symm_apply_apply _
    have e1 : N.linearIsometryEquiv (E 1) = E 1 := by
      change (F (Fin.last m))⁻¹.linearIsometryEquiv
        ((M (Fin.last m)).linearIsometryEquiv ((F 0).linearIsometryEquiv (E 1))) = _
      rw [h3, hnl, ← k3]
      exact (F (Fin.last m)).linearIsometryEquiv.symm_apply_apply _
    have ep : N (p + φ • E 0 + s • E 1) = G (p + φ • E 0 + s • E 1) := by
      change (F (Fin.last m))⁻¹ (M (Fin.last m) (F 0 _)) = _
      rw [h1, hlast.1, ← k1, ← k2, ← LinearIsometryEquiv.map_smul, ← motion_add, hinv,
        add_assoc p (φ • E 0), motion_add G,
        hG.base, map_add, map_smul, map_smul, hG.along, hG.across, ← hL, ← markTime_last_eq]
      module
    have e2 : N.linearIsometryEquiv (E 2) = E 2 ∨ N.linearIsometryEquiv (E 2) = -E 2 := by
      refine normal_eq_or E ?_ ?_ ?_
      · rw [LinearIsometryEquiv.norm_map, E.norm_eq_one]
      · conv_lhs => rw [← e0]
        rw [LinearIsometryEquiv.inner_map_map, E.inner_eq_ite, if_neg (by decide)]
      · conv_lhs => rw [← e1]
        rw [LinearIsometryEquiv.inner_map_map, E.inner_eq_ite, if_neg (by decide)]
    have e2' : N.linearIsometryEquiv (E 2) = -E 2 := by
      refine e2.resolve_left fun h4 => ?_
      have h5 : N.linearIsometryEquiv.toLinearEquiv.toLinearMap = LinearMap.id := by
        refine E.toBasis.ext fun i => ?_
        fin_cases i
        · simpa using e0
        · simpa using e1
        · simpa using h4
      rw [motionDet, h5, LinearMap.det_id] at hNdet
      norm_num at hNdet
    refine motion_ext_frame E ep fun i => ?_
    fin_cases i
    · exact e0.trans hG.along.symm
    · exact e1.trans hG.across.symm
    · exact e2'.trans hG.normal.symm
  refine ⟨F, key, fun j y => ?_⟩
  induction j using Fin.lastCases with
  | last =>
    rw [closedMotions_last, Fin.last_add_one, ← hNG]
    change _ = F (Fin.last m) ((F (Fin.last m))⁻¹ (M (Fin.last m) (F 0 y)))
    exact ((F (Fin.last m)).apply_symm_apply _).symm
  | cast j =>
    rw [closedMotions_castSucc]
    have h4 := DFunLike.congr_fun (hstep j) y
    have h5 := congrArg (F j.castSucc) h4
    refine Eq.trans ?_ h5
    exact ((F j.castSucc).apply_symm_apply _).symm

end HearingTetrahedra.Wave.RowEvaluation
