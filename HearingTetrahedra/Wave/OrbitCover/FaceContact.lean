import HearingTetrahedra.Wave.PeriodicTrace.Carriers
import HearingTetrahedra.Wave.OrbitCover.Observable
import Mathlib.Topology.CompactOpen

/-!
# Unit speed and contact with a face

A compressed ray moves with speed at most one. While it can touch only certain faces, its motion
in a direction parallel to these faces is uniform. So a ray that is close to a path with a
corner touches a face whenever the corner cannot be produced by the other faces.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace
open scoped Topology RealInnerProductSpace ContDiff

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {Γ : ℝ → Phase v}

private theorem fderiv_position (w : Point) (z : Ambient) :
    fderiv ℝ (fun z : Ambient => ⟪z.1.1, w⟫) z (flow z) = ⟪z.2.1, w⟫ := by
  let ℓ : Ambient →L[ℝ] ℝ := ((innerSL ℝ w).comp (ContinuousLinearMap.fst ℝ Point ℝ)).comp
    (ContinuousLinearMap.fst ℝ (Point × ℝ) (Point × ℝ))
  have h1 : (fun z : Ambient => ⟪z.1.1, w⟫) = ℓ := by
    funext z
    exact real_inner_comm w z.1.1
  rw [h1, ℓ.fderiv]
  exact real_inner_comm z.2.1 w

private theorem obs_position (W : Set Point) (w : Point) :
    LocalObservable v W fun z => ⟪z.1.1, w⟫ where
  smooth _ _ _ _ :=
    ((contDiff_fst.comp contDiff_fst).inner ℝ contDiff_const).contDiffAt
  invariant z z' _ _ _ _ h := by rw [h.1]

private theorem along_position (w : Point) (u : ℝ) :
    along (fun z => ⟪z.1.1, w⟫) Γ u = ⟪space (Γ u), w⟫ := by
  rw [along, lift_space]

/-- A continuous function whose derivative is negative off a countable set does not
increase. -/
theorem le_of_deriv_neg_off_countable {f f' : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable)
    (hf : Continuous f) (hd : ∀ u ∉ S, HasDerivAt f (f' u) u) (hn : ∀ u ∉ S, f' u < 0)
    {a b : ℝ} (hab : a ≤ b) : f b ≤ f a := by
  by_contra hcon
  push Not at hcon
  have key : ∀ c ∈ Ioo (f a) (f b), ∃ s ∈ S, f s = c := by
    intro c hc
    let A : Set ℝ := Icc a b ∩ f ⁻¹' Iic c
    have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_Iic.preimage hf)
    have hA : A.Nonempty := ⟨a, left_mem_Icc.mpr hab, hc.1.le⟩
    obtain ⟨hs1, hs2⟩ := hAc.sSup_mem hA
    set s := sSup A
    have hsb : s < b := lt_of_le_of_ne hs1.2 fun h => by
      have h1 : f s ≤ c := hs2
      rw [h] at h1
      exact absurd hc.2 (not_lt.mpr h1)
    have habove (u : ℝ) (hu : u ∈ Ioc s b) : c < f u := by
      by_contra h
      push Not at h
      have h1 : u ∈ A := ⟨⟨hs1.1.trans hu.1.le, hu.2⟩, h⟩
      exact absurd (le_csSup hAc.bddAbove h1) (not_le.mpr hu.1)
    have hfs : f s = c := by
      refine le_antisymm hs2 (ge_of_tendsto (x := 𝓝[>] s)
        ((hf.tendsto s).mono_left nhdsWithin_le_nhds) ?_)
      filter_upwards [Ioc_mem_nhdsGT hsb] with u hu
      exact (habove u hu).le
    refine ⟨s, ?_, hfs⟩
    by_contra hsS
    have h3 : (0 : ℝ) ≤ f' s := by
      refine ge_of_tendsto (x := 𝓝[>] s) ((hasDerivAt_iff_tendsto_slope.mp (hd s hsS)).mono_left
        (nhdsWithin_mono _ fun x hx => ne_of_gt hx)) ?_
      filter_upwards [Ioc_mem_nhdsGT hsb] with u hu
      rw [slope_def_field, hfs]
      exact div_nonneg (sub_nonneg.mpr (habove u hu).le) (sub_nonneg.mpr hu.1.le)
    exact absurd (hn s hsS) (not_lt.mpr h3)
  have h1 : Ioo (f a) (f b) ⊆ f '' S := fun c hc => by
    obtain ⟨s, hs, h⟩ := key c hc
    exact ⟨s, hs, h⟩
  exact (Cardinal.Real.Ioo_countable_iff.mp ((hS.image f).mono h1)).not_gt hcon

/-- A compressed ray moves with speed at most one. -/
theorem norm_sub_le (hΓ : Normalized v Γ) {a b : ℝ} (hab : a ≤ b) :
    ‖space (Γ b) - space (Γ a)‖ ≤ b - a := by
  set w := space (Γ b) - space (Γ a)
  have h1 (ε : ℝ) (hε : 0 < ε) : ⟪space (Γ b), w⟫ - (‖w‖ + ε) * b ≤
      ⟪space (Γ a), w⟫ - (‖w‖ + ε) * a := by
    refine le_of_deriv_neg_off_countable (countable_hyperbolic hΓ)
      (f := fun t => ⟪space (Γ t), w⟫ - (‖w‖ + ε) * t)
      (f' := fun t => ⟪(lift (Γ t)).val.2.1, w⟫ - (‖w‖ + ε)) ?_ (fun u hu => ?_)
      (fun u _ => ?_) hab
    · exact ((continuous_space.comp (continuous_ray hΓ)).inner continuous_const).sub
        (continuous_const.mul continuous_id)
    · have h2 := (obs_position (v := v) univ w).hasDerivAt_of_glancing isOpen_univ hΓ
        (mem_univ (space (Γ u))) ((glancing_or_hyperbolic _).resolve_right hu)
      rw [fderiv_position] at h2
      have h3 : along (fun z => ⟪z.1.1, w⟫) Γ = fun t => ⟪space (Γ t), w⟫ :=
        funext fun t => along_position w t
      rw [h3] at h2
      exact (h2.fun_sub ((hasDerivAt_id u).const_mul (‖w‖ + ε))).congr_deriv (by simp)
    · have h2 : ‖(lift (Γ u)).val.2.1‖ = 1 := by
        have h3 := (lift (Γ u)).property.2.2
        rw [lift_freq, (hΓ.1 u).2] at h3
        nlinarith [norm_nonneg (lift (Γ u)).val.2.1]
      have h3 := real_inner_le_norm (lift (Γ u)).val.2.1 w
      rw [h2, one_mul] at h3
      linarith
  have h2 : ‖w‖ ^ 2 ≤ ‖w‖ * (b - a) := by
    apply le_of_forall_pos_le_add
    intro η hη
    have h3 := h1 (η / (b - a + 1)) (div_pos hη (by linarith))
    have h4 : ⟪space (Γ b), w⟫ - ⟪space (Γ a), w⟫ = ‖w‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    have h5 : η / (b - a + 1) * (b - a) ≤ η := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith
  by_contra h3
  push Not at h3
  nlinarith [norm_nonneg w]

/-- The path of a periodic ray is `1`-Lipschitz. -/
theorem lipschitz_of_periodicRay {L : ℝ} {y : Path} (hy : PeriodicRay v L y) :
    LipschitzWith 1 y := by
  obtain ⟨Γ, hΓ, _, hs⟩ := hy
  have h1 (a b : ℝ) (hab : a ≤ b) : dist (y b) (y a) ≤ b - a := by
    rw [dist_eq_norm, ← hs, ← hs]
    exact norm_sub_le hΓ hab
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total a b with h | h
  · rw [dist_comm, abs_sub_comm]
    exact (h1 a b h).trans (le_abs_self _)
  · exact (h1 b a h).trans (le_abs_self _)

/-- The positions that are off all faces except those in `I`. -/
def offFaces (v : Tet) (I : Set Face) : Set Point := {x | ∀ k ∉ I, 0 < bary v k x}

/-- The barycentric coordinates are continuous. -/
theorem continuous_bary (k : Face) : Continuous (bary v k) := by
  unfold bary
  fun_prop

/-- The set of positions off certain faces is open. -/
theorem isOpen_offFaces (I : Set Face) : IsOpen (offFaces v I) := by
  simp only [offFaces, ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (continuous_bary k)

/-- While only the faces in `I` can be active, the motion parallel to these faces is
uniform. -/
theorem uniform_motion (hΓ : Normalized v Γ) {I : Set Face} {w : Point}
    (hw : ∀ k ∈ I, ⟪grad v k, w⟫ = 0) {δ : ℝ} (hδ : 0 < δ)
    (hW : ∀ t ∈ Icc (-δ) δ, space (Γ t) ∈ offFaces v I) :
    ⟪space (Γ δ) + space (Γ (-δ)) - (2 : ℝ) • space (Γ 0), w⟫ = 0 := by
  have hle : -δ ≤ δ := by linarith
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have o1 : LocalObservable v (offFaces v I) fun z => ⟪z.2.1, w⟫ :=
    { smooth := fun _ _ _ _ =>
        ((contDiff_fst.comp contDiff_snd).inner ℝ contDiff_const).contDiffAt
      invariant := fun z z' _ hz _ _ h => by
        have h1 : w ∈ tangent v z.1.1 := fun k hk => hw k (by
          by_contra h2
          exact (hz k h2).ne' (mem_faces.mp hk))
        rw [real_inner_comm, h.2.2.2 w h1, real_inner_comm] }
  have o2 : LocalObservable v (offFaces v I) fun _ => (0 : ℝ) :=
    ⟨fun _ _ _ _ => contDiffAt_const, fun _ _ _ _ _ _ _ => rfl⟩
  have d1 (u : ℝ) (hu : u ∈ Icc (-δ) δ) : HasDerivAt (along (fun z => ⟪z.2.1, w⟫) Γ) 0 u := by
    refine o1.hasDerivAt_along o2 (isOpen_offFaces I) (fun z _ => ?_) hΓ (hW u hu)
    let ℓ : Ambient →L[ℝ] ℝ := ((innerSL ℝ w).comp (ContinuousLinearMap.fst ℝ Point ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Point × ℝ) (Point × ℝ))
    have h1 : (fun z : Ambient => ⟪z.2.1, w⟫) = ℓ := by
      funext z
      exact real_inner_comm w z.2.1
    rw [h1, ℓ.fderiv]
    simp [ℓ, flow]
  have c1 := constant_of_has_deriv_right_zero
    (fun u hu => (d1 u hu).continuousAt.continuousWithinAt)
    (fun u hu => (d1 u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
  set m := along (fun z => ⟪z.2.1, w⟫) Γ (-δ)
  have d2 (u : ℝ) (hu : u ∈ Icc (-δ) δ) :
      HasDerivAt (fun t => ⟪space (Γ t), w⟫ - m * t) 0 u := by
    have h1 := (obs_position (offFaces v I) w).hasDerivAt_along o1 (isOpen_offFaces I)
      (fun z _ => fderiv_position w z.val) hΓ (hW u hu)
    rw [c1 u hu] at h1
    have h3 : along (fun z => ⟪z.1.1, w⟫) Γ = fun t => ⟪space (Γ t), w⟫ :=
      funext fun t => along_position w t
    rw [h3] at h1
    exact (h1.fun_sub ((hasDerivAt_id u).const_mul m)).congr_deriv (by simp)
  have c2 := constant_of_has_deriv_right_zero
    (fun u hu => (d2 u hu).continuousAt.continuousWithinAt)
    (fun u hu => (d2 u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
  have e1 := c2 δ (right_mem_Icc.mpr hle)
  have e2 := c2 0 h0
  rw [inner_sub_left, inner_add_left, real_inner_smul_left]
  linarith

/-- Rays close to a path with a corner touch a face outside `I`, if the corner has a
component parallel to all faces in `I`. -/
theorem eventually_touches (y : Path) {I : Set Face} {w : Point}
    (hw : ∀ k ∈ I, ⟪grad v k, w⟫ = 0) {δ : ℝ} (hδ : 0 < δ)
    (hy : ⟪y δ + y (-δ) - (2 : ℝ) • y 0, w⟫ ≠ 0) :
    ∀ᶠ z : Path in 𝓝 y, ∀ Γ : ℝ → Phase v, Normalized v Γ → (∀ u, space (Γ u) = z u) →
      ¬ ∀ t ∈ Icc (-δ) δ, z t ∈ offFaces v I := by
  have h1 : Continuous fun z : Path => ⟪z δ + z (-δ) - (2 : ℝ) • z 0, w⟫ := by
    have h2 (t : ℝ) : Continuous fun z : Path => z t := continuous_eval_const t
    exact (((h2 δ).add (h2 (-δ))).sub ((h2 0).const_smul (2 : ℝ))).inner continuous_const
  filter_upwards [h1.continuousAt.eventually_ne hy] with z hz Γ hΓ hs hW
  apply hz
  simp only [← hs] at hW ⊢
  exact uniform_motion hΓ hw hδ hW

end HearingTetrahedra.Wave.OrbitCover
