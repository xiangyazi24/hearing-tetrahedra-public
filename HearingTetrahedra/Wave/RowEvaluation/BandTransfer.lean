import HearingTetrahedra.Wave.RowEvaluation.BandFolding

/-!
# The transfer motion of a ray

A ray with the image law that passes its contacts is straight after it is moved by the image
motions of the contacts. The product of these motions between two times is the transfer motion. It
belongs to the group of every ball that contains the piece of the ray, so the same motion serves
all covers.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point}

/-- An induction along an interval of times. -/
theorem forward_induction {P : ℝ → Prop} {a : ℝ} (start : P a)
    (after : ∀ b, a ≤ b → P b → ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ Ioo b (b + ε), P c)
    (limit : ∀ b, a < b → ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ Ioo (b - ε) b, a ≤ c → P c → P b) :
    ∀ b, a ≤ b → P b := by
  by_contra! hcon
  obtain ⟨b, hab, hb⟩ := hcon
  set S : Set ℝ := {b | a ≤ b ∧ ¬ P b} with hS
  have hne : S.Nonempty := ⟨b, hab, hb⟩
  have hbdd : BddBelow S := ⟨a, fun x hx => hx.1⟩
  have h1 : a ≤ sInf S := le_csInf hne fun x hx => hx.1
  have h2 (c : ℝ) (hc : a ≤ c) (hcs : c < sInf S) : P c := by
    by_contra h
    exact (not_lt.mpr (csInf_le hbdd ⟨hc, h⟩)) hcs
  by_cases h3 : P (sInf S)
  · obtain ⟨ε, hε, h4⟩ := after _ h1 h3
    obtain ⟨c, hc, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) hε)
    rcases (csInf_le hbdd hc).eq_or_lt with h5 | h5
    · exact hc.2 (h5 ▸ h3)
    · exact hc.2 (h4 c ⟨h5, hlt⟩)
  · have h4 : a < sInf S := h1.lt_of_ne fun h => h3 (h ▸ start)
    obtain ⟨ε, hε, h5⟩ := limit _ h4
    obtain ⟨c, hc1, hc2⟩ := exists_between (max_lt h4 (sub_lt_self (sInf S) hε))
    have h6 := (le_max_left _ _).trans hc1.le
    exact h3 (h5 c ⟨(le_max_right _ _).trans_lt hc1, hc2⟩ h6 (h2 c h6 hc2))

/-- The path moves straight with unit velocity `d` for a short time after the time `t`. -/
def Leaves (y : ℝ → Point) (t : ℝ) (d : Point) : Prop :=
  ‖d‖ = 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Icc 0 ε, y (t + s) = y t + s • d

/-- The velocity after a time is unique. -/
theorem Leaves.unique {y : ℝ → Point} {t : ℝ} {d d' : Point} (h : Leaves y t d)
    (h' : Leaves y t d') : d = d' := by
  obtain ⟨-, ε, hε, h1⟩ := h
  obtain ⟨-, ε', hε', h2⟩ := h'
  have h3 := h1 (min ε ε') ⟨(lt_min hε hε').le, min_le_left _ _⟩
  rw [h2 _ ⟨(lt_min hε hε').le, min_le_right _ _⟩, add_right_inj] at h3
  exact (smul_right_injective Point (lt_min hε hε').ne' h3).symm

/-- A straight velocity persists for a short time. -/
theorem Leaves.persists {y : ℝ → Point} {t : ℝ} {d : Point} (h : Leaves y t d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ Ioo t (t + ε), Leaves y c d ∧ y c = y t + (c - t) • d := by
  obtain ⟨hd, ε, hε, h1⟩ := h
  have h2 (c : ℝ) (hc : c ∈ Icc t (t + ε)) : y c = y t + (c - t) • d := by
    have h3 := h1 (c - t) ⟨by linarith [hc.1], by linarith [hc.2]⟩
    rwa [add_sub_cancel] at h3
  refine ⟨ε, hε, fun c hc => ⟨⟨hd, t + ε - c, by linarith [hc.2], fun s hs => ?_⟩,
    h2 c ⟨hc.1.le, hc.2.le⟩⟩⟩
  rw [h2 (c + s) ⟨by linarith [hc.1, hs.1], by linarith [hs.2]⟩, h2 c ⟨hc.1.le, hc.2.le⟩]
  module

/-- The two sides of a time of a ray with the image law: the ray arrives and leaves straight, and
one motion of the contact group turns the second velocity into the first. -/
theorem exists_turn (hv : AffineIndependent ℝ v) {y : Path} (hlip : LipschitzWith 1 y)
    (hlaw : FollowsImageLaw v y) (t : ℝ) :
    ∃ (d d' : Point) (M : Point ≃ᵃⁱ[ℝ] Point) (ε : ℝ), 0 < ε ∧ ‖d‖ = 1 ∧ Leaves y t d' ∧
      M ∈ contactGroup v (contactFaces v (y t)) ∧ M (y t) = y t ∧
      M.linearIsometryEquiv d' = d ∧ ∀ s ∈ Icc 0 ε, y (t - s) = y t - s • d := by
  obtain ⟨M, hM, δ, hδ, h⟩ := hlaw t
  have hfix : M (y t) = y t := by
    refine Subgroup.closure_induction (p := fun F _ => F (y t) = y t) ?_ rfl ?_ ?_ hM
    · rintro F ⟨k, hk, rfl⟩
      exact faceReflect_of_bary_eq_zero hv k (mem_contactFaces.mp hk)
    · intro F G _ _ hF hG
      change F (G (y t)) = y t
      rw [hG, hF]
    · intro F _ hF
      have h1 : F⁻¹ (F (y t)) = y t := by
        change (F⁻¹ * F) (y t) = y t
        rw [inv_mul_cancel]
        rfl
      rwa [hF] at h1
  set ε := δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hεδ : ε < δ := by linarith
  -- the moved path is a unit speed segment through the contact
  have hle (a b : ℝ) (hab : a ≤ b) : dist (y a) (y b) ≤ b - a := by
    have h1 := hlip.dist_le_mul a b
    rwa [NNReal.coe_one, one_mul, dist_comm a b, Real.dist_eq, abs_of_nonneg (by linarith)] at h1
  have hleR (a b : ℝ) (hab : a ≤ b) : dist (M (y a)) (M (y b)) ≤ b - a := by
    rw [M.dist_map]
    exact hle a b hab
  set A := y (t - ε) with hA
  set C := M (y (t + ε)) with hC
  have hAC : dist A C = 2 * ε := by
    have h1 := h (t - ε) ⟨by linarith, by linarith⟩ (t + ε) ⟨by linarith, by linarith⟩
    rw [hA, hC, h1]
    ring
  let d : Point := (2 * ε)⁻¹ • (C - A)
  have hd : ‖d‖ = 1 := by
    rw [norm_smul, ← dist_eq_norm, dist_comm, hAC, norm_inv, Real.norm_eq_abs,
      abs_of_pos (by positivity), inv_mul_cancel₀ (by positivity)]
  -- a point at the right distances lies on the segment
  have hon (x : Point) (r : ℝ) (h1 : dist A x ≤ r) (h2 : dist x C ≤ 2 * ε - r) :
      x = A + r • d := by
    have h3 := dist_triangle A x C
    have h4 : x = AffineMap.lineMap A C (r / (2 * ε)) := by
      refine eq_lineMap_of_dist_eq_mul_of_dist_eq_mul ?_ ?_
      · rw [hAC, div_mul_cancel₀ _ (by positivity)]
        linarith
      · rw [hAC, sub_mul, div_mul_cancel₀ _ (by positivity)]
        linarith
    rw [h4, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    simp only [d, smul_smul]
    rw [div_eq_mul_inv]
  have hleft (s : ℝ) (hs : s ∈ Icc 0 ε) : y (t - s) = A + (ε - s) • d := by
    refine hon _ _ ?_ ?_
    · have h1 := hle (t - ε) (t - s) (by linarith [hs.2])
      linarith
    · have h1 := hle (t - s) t (by linarith [hs.1])
      have h2 := hleR t (t + ε) (by linarith)
      rw [hfix] at h2
      have h3 := dist_triangle (y (t - s)) (y t) C
      linarith
  have hright (s : ℝ) (hs : s ∈ Icc 0 ε) : M (y (t + s)) = A + (ε + s) • d := by
    refine hon _ _ ?_ ?_
    · have h1 := hle (t - ε) t (by linarith)
      have h2 := hleR t (t + s) (by linarith [hs.1])
      rw [hfix] at h2
      have h3 := dist_triangle A (y t) (M (y (t + s)))
      linarith
    · have h1 := hleR (t + s) (t + ε) (by linarith [hs.2])
      linarith
  have hyt : y t = A + ε • d := by
    have h1 := hleft 0 ⟨le_rfl, hε0.le⟩
    rwa [sub_zero, sub_zero] at h1
  have hinv (x : Point) : M⁻¹ (M x) = x := by
    change (M⁻¹ * M) x = x
    rw [inv_mul_cancel]
    rfl
  let d' : Point := M.linearIsometryEquiv.symm d
  have hdd : M.linearIsometryEquiv d' = d := M.linearIsometryEquiv.apply_symm_apply d
  refine ⟨d, d', M, ε, hε0, hd, ⟨?_, ε, hε0, fun s hs => ?_⟩, hM, hfix, hdd, fun s hs => ?_⟩
  · rw [← hd, ← hdd, M.linearIsometryEquiv.norm_map]
  · apply M.injective
    rw [hright s hs, motion_add, map_smul, hdd, hfix, hyt]
    module
  · rw [hleft s hs, hyt]
    module

/-- The motion `M` straightens the ray between the times `a` and `b`: it moves the position and
the velocity at `b` onto the straight continuation of the ray at `a`, and it is a product of
mirrors of the group of every ball that contains the piece. -/
structure Transfer (v : Fin 4 → Point) (y : ℝ → Point) (a : ℝ) (d : Point) (b : ℝ) (d' : Point)
    (M : Point ≃ᵃⁱ[ℝ] Point) : Prop where
  /-- The velocity at the first time. -/
  start : Leaves y a d
  /-- The velocity at the second time. -/
  stop : Leaves y b d'
  /-- The position. -/
  position : M (y b) = y a + (b - a) • d
  /-- The velocity. -/
  velocity : M.linearIsometryEquiv d' = d
  /-- The motion belongs to the groups of the balls that contain the piece. -/
  mem : ∀ (J : Finset (Fin 4)), (∀ s ∈ Icc a b, contactFaces v (y s) ⊆ J) → M ∈ contactGroup v J

/-- **The transfer motion exists.** -/
theorem exists_transfer (hv : AffineIndependent ℝ v) {y : Path} (hlip : LipschitzWith 1 y)
    (hlaw : FollowsImageLaw v y) {a : ℝ} {d : Point} (hd : Leaves y a d) :
    ∀ b, a ≤ b → ∃ d' M, Transfer v y a d b d' M := by
  refine forward_induction ⟨d, 1, hd, hd, ?_, rfl, fun J _ => one_mem _⟩ (fun b hab hb => ?_)
    fun b hab => ?_
  · rw [sub_self, zero_smul, add_zero]
    rfl
  · obtain ⟨d', M, h⟩ := hb
    obtain ⟨ε, hε, h1⟩ := h.stop.persists
    refine ⟨ε, hε, fun c hc => ⟨d', M, h.start, (h1 c hc).1, ?_, h.velocity, fun J hJ => ?_⟩⟩
    · rw [(h1 c hc).2, motion_add, map_smul, h.velocity, h.position]
      module
    · exact h.mem J fun s hs => hJ s ⟨hs.1, hs.2.trans hc.1.le⟩
  · obtain ⟨e, e', N, ε, hε, he, hleave, hN, hNfix, hNe, hback⟩ := exists_turn hv hlip hlaw b
    refine ⟨ε, hε, fun c hc hac hPc => ?_⟩
    obtain ⟨d', M, h⟩ := hPc
    have hyc : y c = y b - (b - c) • e := by
      have h1 := hback (b - c) ⟨by linarith [hc.2], by linarith [hc.1]⟩
      rwa [sub_sub_cancel] at h1
    have hd' : d' = e := by
      refine h.stop.unique ⟨he, b - c, by linarith [hc.2], fun s hs => ?_⟩
      have h1 := hback (b - c - s) ⟨by linarith [hs.2], by linarith [hc.1, hs.1]⟩
      rw [show b - (b - c - s) = c + s by ring] at h1
      rw [h1, hyc]
      module
    subst hd'
    refine ⟨e', M * N, h.start, hleave, ?_, ?_, fun J hJ => ?_⟩
    · change M (N (y b)) = _
      rw [hNfix, show y b = y c + (b - c) • d' by rw [hyc]; module, motion_add, map_smul,
        h.velocity, h.position]
      module
    · change M.linearIsometryEquiv (N.linearIsometryEquiv e') = d
      rw [hNe, h.velocity]
    · exact mul_mem (h.mem J fun s hs => hJ s ⟨hs.1, hs.2.trans hc.2.le⟩)
        (contactGroup_mono v (hJ b ⟨hab.le, le_rfl⟩) hN)

/-- The faces of a point of the ball pass through the centre. -/
theorem ChartBall.faces_mem {q x : Point} {R : ℝ} (h : ChartBall v q R)
    (hx : x ∈ Metric.ball q R) : contactFaces v x ⊆ contactFaces v q := by
  intro k hk
  by_contra hne
  exact (h.clear k hne x hx).ne' (mem_contactFaces.mp hk)

/-- **Two motions of one group are equal** if they agree at a point that they move into the open
cone. -/
theorem ChartBall.eq_of_apply_eq (hv : AffineIndependent ℝ v) {q : Point} {R : ℝ}
    (h : ChartBall v q R) {M N : Point ≃ᵃⁱ[ℝ] Point}
    (hM : M ∈ contactGroup v (contactFaces v q)) (hN : N ∈ contactGroup v (contactFaces v q))
    {x : Point} (hx : M x = N x) (hpos : ∀ k ∈ contactFaces v q, 0 < bary v k (N x)) :
    M = N := by
  obtain ⟨I, U, e, hc⟩ := h.chart
  have h1 : (M * N⁻¹) (N x) = N x := by
    have h2 : N⁻¹ (N x) = x := by
      change (N⁻¹ * N) x = x
      rw [inv_mul_cancel]
      rfl
    exact (congrArg M h2).trans hx
  have h2 := mem_stabilizer hv hc h.inside (fun k hk => (hpos k hk).le)
    (mul_mem hM (inv_mem hN)) h1
  have h3 : (contactFaces v q).filter (fun k => bary v k (N x) = 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k hk => (hpos k hk).ne'
  rw [h3] at h2
  have h4 : contactGroup v ∅ = ⊥ := by
    rw [contactGroup]
    simp
  rw [h4, Subgroup.mem_bot] at h2
  exact mul_inv_eq_one.mp h2

end HearingTetrahedra.Wave.RowEvaluation
