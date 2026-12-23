import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover
import HearingTetrahedra.Wave.RowEvaluation.BandPieceStrip

/-!
# The developed weight of a piece near a line of the strip

Near a tuple on a line of the strip, the developed weight of a piece, summed over the powers of
the glide, is the weight of the piece in frames along the member of the band that belongs to the
line. The frames do not depend on the piece, except for a reflection of the normal coordinate.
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

/-- Frames along a closed ray `y`, given at the marks. They are carried by the transfer motions,
the first vector is the velocity, and at the first mark the second vector is the derivative of a
family `x` of rays with `x 0 = y`. -/
structure MemberFrames (v : Fin 4 → Point) (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point)
    (S Y : ℝ) (t : Fin (m + 1) → ℝ) (y : Path) (x : ℝ → Path) (d : Fin (m + 1) → Point)
    (M H : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) : Prop where
  /-- The velocities. -/
  leaves : ∀ j, Leaves y (markTime t j) (d j)
  /-- The transfer motions. -/
  transfer : ∀ j, Transfer v y (markTime t j) (d j) (markTime t j + t j) (d (j + 1)) (M j)
  /-- The first point. -/
  point : H 0 (stripPoint E p S Y) = y 0
  /-- The first velocity. -/
  along : (H 0).linearIsometryEquiv (E 0) = d 0
  /-- The first transverse vector. -/
  across : ∃ u ∈ Ioo 0 (t 0), (∀ s ∈ Icc 0 u, y s = y 0 + s • d 0) ∧
    (∀ k, 0 < bary v k (y 0 + u • d 0)) ∧
    ∀ᶠ β in 𝓝[>] (0 : ℝ), x β u = y 0 + u • d 0 + β • (H 0).linearIsometryEquiv (E 1)
  /-- The frames are carried along. -/
  step : ∀ j : Fin m, H j.succ = (M j.castSucc)⁻¹ * H j.castSucc

/-- The frames at all marks. -/
theorem MemberFrames.frame {S Y : ℝ} {t : Fin (m + 1) → ℝ} {y : Path} {x : ℝ → Path}
    {d : Fin (m + 1) → Point} {M H : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}
    (h : MemberFrames v E p S Y t y x d M H) (j : Fin (m + 1)) :
    H j (stripPoint E p (S + markTime t j) Y) = y (markTime t j) ∧
      (H j).linearIsometryEquiv (E 0) = d j := by
  induction j using Fin.induction with
  | zero =>
    rw [markTime_zero_eq, add_zero]
    exact ⟨h.point, h.along⟩
  | succ j ih =>
    have h1 : Carries (M j.castSucc) (y (markTime t j.succ)) (d j.succ)
        (y (markTime t j.castSucc) + t j.castSucc • d j.castSucc) (d j.castSucc) := by
      have h2 := h.transfer j.castSucc
      have h3 := h2.position
      have h4 := h2.velocity
      rw [Fin.coeSucc_eq_succ] at h4
      rw [add_sub_cancel_left, ← markTime_succ_eq] at h3
      exact ⟨h3, h4⟩
    rw [h.step]
    constructor
    · change (M j.castSucc)⁻¹ (H j.castSucc _) = _
      rw [show stripPoint E p (S + markTime t j.succ) Y =
        stripPoint E p (S + markTime t j.castSucc) Y + t j.castSucc • E 0 by
          rw [markTime_succ_eq]; simp only [stripPoint]; module, motion_add, map_smul, ih.1, ih.2]
      exact h1.symm.1
    · change (M j.castSucc)⁻¹.linearIsometryEquiv ((H j.castSucc).linearIsometryEquiv _) = _
      rw [ih.2]
      exact h1.symm.2

/-- **Every member of a band has frames.** -/
theorem DirectedBand.exists_memberFrames (hv : AffineIndependent ℝ v)
    (hz : DirectedBand v L width z) (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (i : ι)
    {Y : ℝ} (hY : Y ∈ Ioo 0 width) (S : ℝ) {t : Fin (m + 1) → ℝ} (hL : ∑ j, t j = L)
    (ht : ∀ j, 0 < t j) :
    ∃ d M H, MemberFrames v E p S Y t (timeShift (z i Y) S) (fun β => timeShift (z i (Y + β)) S)
      d M H := by
  have hY' : Y ∈ Icc 0 width := ⟨hY.1.le, hY.2.le⟩
  have hray := (hz.member i Y hY).timeShift S
  have hper : Function.Periodic (timeShift (z i Y) S) (∑ j, t j) := fun u => by
    rw [timeShift_apply, timeShift_apply, hL, add_right_comm]
    exact PeriodicRay.periodic (hz.rays_mem i Y hY') _
  have hleave (s : ℝ) : ∃ d, Leaves (timeShift (z i Y) S) s d := by
    obtain ⟨-, d, -, -, -, -, h, -⟩ := exists_turn hv hray.lipschitz hray.law s
    exact ⟨d, h⟩
  choose d hd using fun j => hleave (markTime t j)
  have htr (j : Fin (m + 1)) : ∃ M, Transfer v (timeShift (z i Y) S) (markTime t j) (d j)
      (markTime t j + t j) (d (j + 1)) M := by
    obtain ⟨d', M, h⟩ := exists_transfer hv hray.lipschitz hray.law (hd j) (markTime t j + t j)
      (by linarith [ht j])
    have h1 : d' = d (j + 1) := (h.stop.congr (gap_end hper j)).unique (hd (j + 1))
    exact ⟨M, h1 ▸ h⟩
  choose M hM using htr
  -- an interior point right after the first mark
  have hd0 := hd 0
  rw [markTime_zero_eq] at hd0
  obtain ⟨ε, hε, hper'⟩ := hd0.persists
  obtain ⟨u, hu, hin⟩ : ∃ u ∈ Ioo 0 (min ε (t 0)),
      ∀ k, 0 < bary v k (timeShift (z i Y) S 0 + u • d 0) := by
    have h1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 (min ε (t 0)) := Ioo_mem_nhdsGT (lt_min hε (ht 0))
    obtain ⟨u, h2, h3⟩ := ((hray.enters_leaves hd0).and_eventually h1).exists
    exact ⟨u, h3, h2⟩
  obtain ⟨hdu, hyu⟩ := hper' u ⟨hu.1, by linarith [hu.2.trans_le (min_le_left _ _)]⟩
  rw [sub_zero] at hyu
  have hpt : z i Y (S + u) = timeShift (z i Y) S 0 + u • d 0 := by
    rw [← hyu, timeShift_apply, add_comm]
  obtain ⟨n, c, τ, r, hn, hc, hnc, hτ, hr, hstr⟩ := hz.straight i Y hY' (S + u) (by
    rw [hpt]
    exact (ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv _).mpr hin)
  have hcd : c = d 0 := by
    refine Leaves.unique (y := timeShift (z i Y) S) (t := u) ⟨hc, τ, hτ, fun s hs => ?_⟩ hdu
    have h1 := hstr Y hY' (by rw [sub_self, abs_zero]; exact hr.le) (S + u + s)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [sub_self, zero_smul, add_zero, add_sub_cancel_left] at h1
    rw [timeShift_apply, timeShift_apply, show u + s + S = S + u + s by ring, h1, add_comm u S]
  subst hcd
  obtain ⟨b, hb0, hb1⟩ := exists_frame hc hn hnc
  let H : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point := fun j =>
    Fin.induction (motive := fun _ => Point ≃ᵃⁱ[ℝ] Point)
      (frameMotion E b (stripPoint E p S Y) (timeShift (z i Y) S 0))
      (fun i A => (M i.castSucc)⁻¹ * A) j
  have hH0 : H 0 = frameMotion E b (stripPoint E p S Y) (timeShift (z i Y) S 0) := rfl
  refine ⟨d, M, H, hd, hM, ?_, ?_, ⟨u, ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩, fun s hs => ?_,
    hin, ?_⟩, fun _ => rfl⟩
  · rw [hH0, frameMotion_base]
  · rw [hH0, frameMotion_linear, hb0]
  · rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0, zero_smul, add_zero]
    · have h1 := (hper' s ⟨h0, by linarith [hs.2, hu.2.trans_le (min_le_left _ _)]⟩).2
      rwa [sub_zero] at h1
  · have h1 : ∀ᶠ β in 𝓝[>] (0 : ℝ), β ∈ Ioo 0 (min r (width - Y)) :=
      Ioo_mem_nhdsGT (lt_min hr (by linarith [hY.2]))
    filter_upwards [h1] with β hβ
    have h2 := hβ.2.trans_le (min_le_left _ _)
    have h3 := hβ.2.trans_le (min_le_right _ _)
    have h4 := hstr (Y + β) ⟨by linarith [hY.1, hβ.1], by linarith⟩
      (by rw [add_sub_cancel_left, abs_of_pos hβ.1]; exact h2.le) (S + u)
      ⟨by linarith, by linarith⟩
    rw [sub_self, zero_smul, add_zero, add_sub_cancel_left, hpt] at h4
    rw [hH0, frameMotion_linear, hb1, ← h4, timeShift_apply, add_comm u S]

/-- The coordinate along the rays under the powers of the glide. -/
theorem IsGlide.zpow_along (h : IsGlide G E p L) (r : ℤ) (x : Point) :
    ⟪(G ^ r) x - p, E 0⟫ = ⟪x - p, E 0⟫ + r * L := by
  obtain ⟨h1, h2, -⟩ := h.zpow_stripPoint r
  have h3 := h1 0 0
  have h4 : stripPoint E p 0 0 = p := by simp [stripPoint]
  rw [h4] at h3
  conv_lhs => rw [show x = p + (x - p) by abel, motion_add, h3]
  rw [show stripPoint E p (0 + r * L) 0 + (G ^ r).linearIsometryEquiv (x - p) - p =
    ((r : ℝ) * L) • E 0 + (G ^ r).linearIsometryEquiv (x - p) by simp only [stripPoint]; module,
    inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, E.norm_eq_one]
  conv_lhs => rw [← h2]
  rw [LinearIsometryEquiv.inner_map_map]
  ring

variable {P : RemainderPiece v m (bandCore width σ z) Φ η δ d₀} {C : PieceCenter P ρ}
  {ζ : MarkedPoint m} {s φ : ℝ} {d n : Fin (m + 1) → Point}
  {M F : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}

/-- The position of the mark in the interior bounds the coordinate along the rays on the
developed support of a piece. -/
theorem PieceCenter.along_near (C : PieceCenter P ρ) (hG : IsGlide G E p L)
    (F : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (r : ℤ) {ζ : MarkedPoint m}
    (h : ((fun j => F j ((G ^ r) (ζ.1 j)), ζ.2) : MarkedPoint m) ∈ tsupport P.u) :
    |⟪ζ.1 C.a - p, E 0⟫ + r * L -
      ⟪(F C.a).symm (P.base (markTime P.delays C.a)) - p, E 0⟫| ≤ P.κ := by
  set b := (F C.a).symm (P.base (markTime P.delays C.a)) with hb
  have h1 := P.deep_near _ h C.a C.deep
  beta_reduce at h1
  rw [show P.base (markTime P.delays C.a) = F C.a b from ((F C.a).apply_symm_apply _).symm,
    ← dist_eq_norm, (F C.a).dist_map, dist_eq_norm] at h1
  rw [← hG.zpow_along, ← inner_sub_left,
    show (G ^ r) (ζ.1 C.a) - p - (b - p) = (G ^ r) (ζ.1 C.a) - b by abel]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rwa [E.norm_eq_one, mul_one]

/-- The small scale of a piece is small against the length. -/
theorem PieceCenter.scale_lt (C : PieceCenter P ρ) (hB : BandScale v L width z d₀ δ ρ) :
    P.κ ≤ L / 32 := by
  linarith [P.scale_le C.a, P.radius_le C.a, P.scale_pos, hB.fine, hB.short]

/-- Moving the marks by fixed motions is continuous. -/
theorem continuous_moveMarks (A : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) :
    Continuous fun ζ : MarkedPoint m => ((fun j => A j (ζ.1 j), ζ.2) : MarkedPoint m) := by
  refine Continuous.prodMk (continuous_pi fun j => (A j).continuous.comp ?_) continuous_snd
  fun_prop

/-- If no translate of a tuple is in the developed support, then all translates of nearby tuples
have weight zero. -/
theorem PieceCenter.eventually_zero (C : PieceCenter P ρ) (hB : BandScale v L width z d₀ δ ρ)
    (hG : IsGlide G E p L) (F : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) {ζ : MarkedPoint m}
    {A : Set ℤ} (h : ∀ r ∈ A, ((fun j => F j ((G ^ r) (ζ.1 j)), ζ.2) : MarkedPoint m) ∉
      tsupport P.u) :
    ∀ᶠ ζ' in 𝓝 ζ, ∀ r ∈ A, P.u (fun j => F j ((G ^ r) (ζ'.1 j)), ζ'.2) = 0 := by
  have hL : 0 < L := by linarith [hB.pos, hB.short]
  have hκ := C.scale_lt hB
  set b := ⟪(F C.a).symm (P.base (markTime P.delays C.a)) - p, E 0⟫
  have hnear : ∀ᶠ ζ' in 𝓝 ζ, |⟪ζ'.1 C.a - p, E 0⟫ - ⟪ζ.1 C.a - p, E 0⟫| < L / 8 := by
    have hc : Continuous fun ζ' : MarkedPoint m =>
        |⟪ζ'.1 C.a - p, E 0⟫ - ⟪ζ.1 C.a - p, E 0⟫| := by fun_prop
    refine hc.continuousAt.eventually (gt_mem_nhds ?_)
    beta_reduce
    rw [sub_self, abs_zero]
    positivity
  have hone (r : ℤ) (ζ' : MarkedPoint m)
      (h1 : |⟪ζ'.1 C.a - p, E 0⟫ - ⟪ζ.1 C.a - p, E 0⟫| < L / 8)
      (h2 : P.u (fun j => F j ((G ^ r) (ζ'.1 j)), ζ'.2) ≠ 0) :
      |⟪ζ.1 C.a - p, E 0⟫ + r * L - b| ≤ L / 4 := by
    have h3 := abs_le.mp (C.along_near hG F r (subset_tsupport _ h2))
    have h4 := abs_lt.mp h1
    exact abs_le.mpr ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩
  by_cases hex : ∃ r₀ ∈ A, |⟪ζ.1 C.a - p, E 0⟫ + r₀ * L - b| ≤ L / 4
  · obtain ⟨r₀, hr₀, h0⟩ := hex
    have hzero := (continuous_moveMarks fun j => F j * G ^ r₀).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp (h r₀ hr₀))
    filter_upwards [hnear, hzero] with ζ' h1 h2 r hr
    by_contra h3
    have h4 := abs_le.mp (hone r ζ' h1 h3)
    have h5 := abs_le.mp h0
    have h6 : r = r₀ := by
      have h7 : |((r - r₀ : ℤ) : ℝ)| * L < 1 * L := by
        rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
        push_cast
        refine abs_lt.mpr ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩
      have h8 := lt_of_mul_lt_mul_right h7 hL.le
      have h9 : |r - r₀| < 1 := by exact_mod_cast h8
      rw [Int.abs_lt_one_iff] at h9
      omega
    subst h6
    exact h3 h2
  · push Not at hex
    filter_upwards [hnear] with ζ' h1 r hr
    by_contra h3
    exact absurd (hone r ζ' h1 h3) (not_le.mpr (hex r hr))

/-- The point of the strip or its image under the reflection of the normal coordinate. -/
def flipPoint (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (b : Bool) (x : Point) : Point :=
  if b then bandMirror E p 2 x else x

/-- A power of the glide occurs in all large blocks. -/
theorem eventually_mem_translateBlock (k : ℤ) : ∀ᶠ N : ℕ in atTop, k ∈ translateBlock N := by
  filter_upwards [eventually_gt_atTop k.natAbs] with N hN
  rw [mem_translateBlock]
  omega

/-- **A member that visits a piece.** If a tuple on a member of the band is in the support of a
piece, then the member belongs to the directed family of the piece, and its frames are carried by
the physical chain. -/
theorem MemberFrames.exists_pieceRay (hv : AffineIndependent ℝ v) (hσ : 0 < σ)
    (hz : DirectedBand v L width z) (hB : BandScale v L width z d₀ δ ρ) (hη : 0 < η)
    (hΦ : SeesBand v L δ (bandCore width σ z) (tsupport P.u)) (C : PieceCenter P ρ) {i : ι}
    {S Y : ℝ} (hY : Y ∈ Icc 0 width) {t : Fin (m + 1) → ℝ} (hL : ∑ j, t j = L)
    {d' : Fin (m + 1) → Point} {M' H : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}
    (hH : MemberFrames v E p S Y t (timeShift (z i Y) S)
      (fun β => timeShift (z i (Y + β)) S) d' M' H)
    (hvis : ((fun j => timeShift (z i Y) S (markTime t j), t) : MarkedPoint m) ∈ tsupport P.u) :
    C.i = i ∧ ∃ k : ℤ, PieceRay C L
      ((fun j => timeShift (z i Y) S (markTime t j), t) : MarkedPoint m) Y (S + k * L) d' M' := by
  have hray : PeriodicRay v (∑ j, t j) (timeShift (z i Y) S) := by
    rw [hL]
    exact periodicRay_shiftPath (hz.rays_mem i Y hY) S
  obtain ⟨s₁, φ₁, d₁, M₁, heq, h1⟩ := C.exists_pieceRay hv hσ hz hB hη hΦ hvis hray fun j => rfl
  obtain ⟨hi, hs, k, hk⟩ := hz.injective i C.i Y hY s₁
    ⟨hσ.le.trans h1.s_mem.1, by linarith [h1.s_mem.2]⟩ (S - φ₁) fun u => by
      have h2 := DFunLike.congr_fun heq (u - φ₁)
      rw [timeShift_apply, timeShift_apply, sub_add_cancel] at h2
      rw [← h2]
      congr 1
      ring
  subst hs hi
  have hφ : φ₁ = S + ((-k : ℤ) : ℝ) * L := by
    push_cast
    linarith
  rw [hφ] at h1
  have hsame := hz.timeShift_add_period hY S (-k) (i := C.i)
  -- the chains agree
  have hdd : d₁ = d' := funext fun j => by
    have h2 := h1.leaves j
    rw [hsame] at h2
    exact h2.unique (hH.leaves j)
  subst hdd
  have hMM : M₁ = M' := funext fun j => by
    have hq := (P.tupleBalls hη).gap j
    have h2 := hH.transfer j
    have h3 : M' j ∈ contactGroup v (contactFaces v (P.q j)) := h2.mem _ fun u hu => by
      have h4 := h1.ball j (u - markTime t j) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [hsame] at h4
      have h5 : markTime t j + (u - markTime t j) = u := by ring
      change timeShift (z C.i Y) S (markTime t j + (u - markTime t j)) ∈ _ at h4
      rw [h5] at h4
      exact hq.faces_mem h4
    have h4 : Carries (M' j) (timeShift (z C.i Y) S (markTime t (j + 1))) (d₁ (j + 1))
        (timeShift (z C.i Y) S (markTime t j) + t j • d₁ j) (d₁ j) := by
      refine ⟨?_, h2.velocity⟩
      have h5 := h2.position
      have h6 := gap_end (PeriodicRay.periodic hray) j 0
      rw [add_zero, add_zero] at h6
      rwa [h6, add_sub_cancel_left] at h5
    have h5 := (h1.chain.carries j).symm
    have h6 := h1.ray.enters_leaves (h1.leaves (j + 1))
    rw [hsame] at h6
    exact inv_injective (hq.eq_of_carries hv (inv_mem (h1.chain.mem j)) (inv_mem h3) h5 h4.symm
      h6)
  subst hMM
  exact ⟨rfl, -k, h1⟩

/-- **The developed weight of a piece near a line of the strip.** -/
theorem Develops.exists_germ (hv : AffineIndependent ℝ v) (hσ : 0 < σ)
    (hz : DirectedBand v L width z) (hB : BandScale v L width z d₀ δ ρ) (hη : 0 < η)
    (hΦ : SeesBand v L δ (bandCore width σ z) (tsupport P.u)) (hG : IsGlide G E p L)
    (h : PieceRay C L ζ s φ d M) (hF : Develops E p G C ζ s φ d n M F) {S Y : ℝ}
    (hY : Y ∈ Ioo 0 width) {t : Fin (m + 1) → ℝ} (hL : ∑ j, t j = L)
    {d' : Fin (m + 1) → Point} {M' H : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}
    (hH : MemberFrames v E p S Y t (timeShift (z C.i Y) S)
      (fun β => timeShift (z C.i (Y + β)) S) d' M' H) :
    ∃ b : Bool, ∀ᶠ ζ' in 𝓝 ((fun j => stripPoint E p (S + markTime t j) Y, t) : MarkedPoint m),
      ∀ᶠ N : ℕ in atTop, ∑ r ∈ translateBlock N, P.u (fun j => F j ((G ^ r) (ζ'.1 j)), ζ'.2) =
        P.u (fun j => H j (flipPoint E p b (ζ'.1 j)), ζ'.2) := by
  have hY' : Y ∈ Icc 0 width := ⟨hY.1.le, hY.2.le⟩
  by_cases hvis : ((fun j => timeShift (z C.i Y) S (markTime t j), t) : MarkedPoint m) ∈
      tsupport P.u
  · -- the member visits the piece
    obtain ⟨-, k, h1⟩ := hH.exists_pieceRay hv hσ hz hB hη hΦ C hY' hL hvis
    obtain ⟨u, hu', -, hin, hN⟩ := hH.across
    have hu := Ioo_subset_Icc_self hu'
    obtain ⟨g, hg, hgH⟩ := hF.exists_frames hv hσ hz hB hη hG h k h1 (H := H)
      (by rw [hH.point]; exact congrArg _ (markTime_zero_eq t).symm) hH.along rfl hH.step hu
      (by
        have h2 : timeShift (z C.i Y) S (markTime t 0) = timeShift (z C.i Y) S 0 := by
          rw [markTime_zero_eq]
        change ∀ k, 0 < bary v k (timeShift (z C.i Y) S (markTime t 0) + u • d' 0)
        rw [h2]
        exact hin) (by
        have h2 : timeShift (z C.i Y) S (markTime t 0) = timeShift (z C.i Y) S 0 := by
          rw [markTime_zero_eq]
        change ∀ᶠ β in 𝓝[>] (0 : ℝ), timeShift (z C.i (Y + β)) S u =
          timeShift (z C.i Y) S (markTime t 0) + u • d' 0 + β • _
        rw [h2]
        exact hN)
    -- the other translates are away from the support
    have hka : ((fun j => F j ((G ^ k) (stripPoint E p (S + markTime t j) Y)), t) :
        MarkedPoint m) ∈ tsupport P.u := by
      have h2 (j) : g j (F j ((G ^ k) (stripPoint E p (S + markTime t j) Y))) =
          timeShift (z C.i Y) S (markTime t j) := by
        have h3 := (hH.frame j).1
        rcases hgH with h4 | h4
        · rw [h4, h3]
        · rw [h4]
          have h5 : bandMirror E p 2 (stripPoint E p (S + markTime t j) Y) =
              stripPoint E p (S + markTime t j) Y := by
            rw [bandMirror, stripPoint, add_assoc, add_sub_cancel_left, inner_add_left,
              real_inner_smul_left, real_inner_smul_left, E.inner_eq_ite, E.inner_eq_ite,
              if_neg (by decide), if_neg (by decide)]
            simp
          rw [h5, h3]
      have h3 := P.motion_mem_tsupport (g := fun j => (g j)⁻¹) (fun j => inv_mem (hg j)) hvis
      have h4 : (fun l => (g l)⁻¹ (timeShift (z C.i Y) S (markTime t l))) =
          fun j => F j ((G ^ k) (stripPoint E p (S + markTime t j) Y)) := by
        funext j
        rw [← h2 j]
        exact (g j).symm_apply_apply _
      rw [← h4]
      exact h3
    have hothers : ∀ r ∈ ({k}ᶜ : Set ℤ),
        ((fun j => F j ((G ^ r) (stripPoint E p (S + markTime t j) Y)), t) :
          MarkedPoint m) ∉ tsupport P.u := by
      intro r hr hmem
      have hL0 : 0 < L := by linarith [hB.pos, hB.short]
      have h2 := abs_le.mp (C.along_near hG F r
        (ζ := (fun j => stripPoint E p (S + markTime t j) Y, t)) hmem)
      have h3 := abs_le.mp (C.along_near hG F k
        (ζ := (fun j => stripPoint E p (S + markTime t j) Y, t)) hka)
      have hκ := C.scale_lt hB
      have h7 : |((r - k : ℤ) : ℝ)| * L < 1 * L := by
        rw [← abs_of_pos hL0, ← abs_mul, abs_of_pos hL0]
        push_cast at h3 ⊢
        refine abs_lt.mpr ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
      have h8 := lt_of_mul_lt_mul_right h7 hL0.le
      have h9 : |r - k| < 1 := by exact_mod_cast h8
      rw [Int.abs_lt_one_iff] at h9
      exact hr (by rw [mem_singleton_iff]; omega)
    have hzero := C.eventually_zero hB hG F
      (ζ := (fun j => stripPoint E p (S + markTime t j) Y, t)) hothers
    have hmain : ∃ b : Bool, ∀ ζ' : MarkedPoint m,
        P.u (fun j => F j ((G ^ k) (ζ'.1 j)), ζ'.2) =
          P.u (fun j => H j (flipPoint E p b (ζ'.1 j)), ζ'.2) := by
      rcases hgH with h2 | h2
      · refine ⟨false, fun ζ' => ?_⟩
        rw [← P.weight_motion hg]
        simp only [h2, flipPoint, Bool.false_eq_true, if_false]
      · refine ⟨true, fun ζ' => ?_⟩
        rw [← P.weight_motion hg]
        simp only [h2, flipPoint, if_true]
    obtain ⟨b, hb⟩ := hmain
    refine ⟨b, ?_⟩
    filter_upwards [hzero] with ζ' h2
    filter_upwards [eventually_mem_translateBlock k] with N hNk
    rw [← hb, Finset.sum_eq_single_of_mem k hNk fun r _ hr => h2 r hr]
  · -- the member does not visit the piece
    refine ⟨false, ?_⟩
    have h1 := C.eventually_zero hB hG F (A := univ)
      (ζ := (fun j => stripPoint E p (S + markTime t j) Y, t)) fun r _ hmem =>
        hvis (hF.exists_visit hv hσ hz hB hη hΦ hG h hL r hmem).2
    have h2 : ∀ᶠ ζ' in 𝓝 ((fun j => stripPoint E p (S + markTime t j) Y, t) : MarkedPoint m),
        P.u (fun j => H j (ζ'.1 j), ζ'.2) = 0 := by
      refine (continuous_moveMarks H).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp ?_)
      have h3 : (fun j => H j (stripPoint E p (S + markTime t j) Y)) =
          fun j => timeShift (z C.i Y) S (markTime t j) := funext fun j => (hH.frame j).1
      beta_reduce
      rw [h3]
      exact hvis
    filter_upwards [h1, h2] with ζ' h3 h4
    refine Eventually.of_forall fun N => ?_
    simp only [flipPoint, Bool.false_eq_true, if_false]
    rw [h4]
    exact Finset.sum_eq_zero fun r _ => h3 r (mem_univ r)

end HearingTetrahedra.Wave.RowEvaluation
