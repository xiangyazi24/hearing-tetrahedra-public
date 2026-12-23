import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedTopology
import HearingTetrahedra.Wave.ImageEvaluation.RayMotion
import HearingTetrahedra.Wave.OrbitCover.FaceContact

/-!
# Two laws of motion of a periodic ray

While a compressed ray can touch only the faces of a given set, its position along a direction
parallel to these faces is affine in the time, and its squared distance to a point common to
their planes is a quadratic polynomial with leading coefficient one. Both laws hold through
every contact with these faces, their edges and their common vertices. They are kept, with the
period, the unit speed and the contact with every face, under similarities and relabelings of
the tetrahedron.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped Topology RealInnerProductSpace ContDiff

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {Γ : ℝ → Phase v}

/-- A continuous function whose second derivative is constant on an open interval is a quadratic
polynomial on the closed interval. -/
theorem exists_quadratic {F M : ℝ → ℝ} {κ a b : ℝ} (hab : a < b) (hF : Continuous F)
    (h1 : ∀ t ∈ Ioo a b, HasDerivAt F (M t) t) (h2 : ∀ t ∈ Ioo a b, HasDerivAt M (2 * κ) t) :
    ∃ c m : ℝ, ∀ t ∈ Icc a b, F t = c + m * t + κ * t ^ 2 := by
  have h3 (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (fun t => M t - 2 * κ * t) 0 t :=
    ((h2 t ht).fun_sub ((hasDerivAt_id t).const_mul (2 * κ))).congr_deriv (by simp)
  obtain ⟨m, hm⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (h3 t ht).differentiableAt.differentiableWithinAt) fun t ht => (h3 t ht).deriv
  have h4 (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun t => F t - (m * t + κ * t ^ 2)) 0 t := by
    refine ((h1 t ht).fun_sub (((hasDerivAt_id t).const_mul m).fun_add
      ((hasDerivAt_pow 2 t).const_mul κ))).congr_deriv ?_
    have h5 := hm t ht
    norm_num
    linarith
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (h4 t ht).differentiableAt.differentiableWithinAt) fun t ht => (h4 t ht).deriv
  have h6 : IsClosed {t | F t - (m * t + κ * t ^ 2) = c} :=
    isClosed_eq (hF.sub (by fun_prop)) continuous_const
  have h7 : Icc a b ⊆ {t | F t - (m * t + κ * t ^ 2) = c} := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal (fun t ht => hc t ht) h6
  refine ⟨c, m, fun t ht => ?_⟩
  have h8 : F t - (m * t + κ * t ^ 2) = c := h7 ht
  linarith

/-- The position is a smooth observable. -/
private theorem smooth_position : ContDiff ℝ ∞ fun z : Ambient => z.1.1 :=
  contDiff_fst.comp contDiff_fst

/-- The momentum is a smooth observable. -/
private theorem smooth_momentum : ContDiff ℝ ∞ fun z : Ambient => z.2.1 :=
  contDiff_fst.comp contDiff_snd

/-- The derivative along a line. -/
private theorem fderiv_of_line {Φ : Ambient → ℝ} {z : Ambient} {d : ℝ} (hs : ContDiff ℝ ∞ Φ)
    (h : HasDerivAt (fun t : ℝ => Φ (z + t • flow z)) d 0) : fderiv ℝ Φ z (flow z) = d := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • flow z) (flow z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (flow z)).const_add z
  have h2 : HasFDerivAt Φ (fderiv ℝ Φ z) (z + (0 : ℝ) • flow z) := by
    rw [zero_smul, add_zero]
    exact (hs.differentiable (by simp) z).hasFDerivAt
  exact (h2.comp_hasDerivAt 0 h1).unique h

/-- The position along a line of the flow. -/
private theorem position_line (z : Ambient) (o : Point) :
    HasDerivAt (fun t : ℝ => (z + t • flow z).1.1 - o) z.2.1 0 := by
  have h : (fun t : ℝ => (z + t • flow z).1.1 - o) = fun t => (z.1.1 - o) + t • z.2.1 := by
    funext t
    change z.1.1 + t • z.2.1 - o = _
    abel
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z.2.1).const_add (z.1.1 - o)

/-- The momentum is constant along the flow. -/
private theorem momentum_line (z : Ambient) (t : ℝ) : (z + t • flow z).2 = z.2 := by
  simp [flow]

/-- Constant observables are local. -/
private theorem obs_const (W : Set Point) (c : ℝ) : LocalObservable v W fun _ => c :=
  ⟨fun _ _ _ _ => contDiffAt_const, fun _ _ _ _ _ _ _ => rfl⟩

/-- A vector orthogonal to the normals of the possible faces is tangent. -/
private theorem mem_tangent {I : Set Face} {x w : Point} (hx : x ∈ offFaces v I)
    (hw : ∀ k ∈ I, bary v k x = 0 → ⟪grad v k, w⟫ = 0) : w ∈ tangent v x := fun k hk => by
  by_cases h : k ∈ I
  · exact hw k h (mem_faces.mp hk)
  · exact absurd (mem_faces.mp hk) (hx k h).ne'

/-- The affine law along a direction parallel to the faces that can be touched. -/
theorem affine_motion (hΓ : Normalized v Γ) {I : Set Face} {e : Point}
    (he : ∀ k ∈ I, ⟪grad v k, e⟫ = 0) {a b : ℝ} (hab : a < b)
    (hW : ∀ t ∈ Ioo a b, space (Γ t) ∈ offFaces v I) :
    ∃ c m : ℝ, ∀ t ∈ Icc a b, ⟪space (Γ t), e⟫ = c + m * t := by
  have s1 : ContDiff ℝ ∞ fun z : Ambient => ⟪z.1.1, e⟫ := smooth_position.inner ℝ contDiff_const
  have s2 : ContDiff ℝ ∞ fun z : Ambient => ⟪z.2.1, e⟫ := smooth_momentum.inner ℝ contDiff_const
  have o1 : LocalObservable v (offFaces v I) fun z => ⟪z.1.1, e⟫ :=
    ⟨fun _ _ _ _ => s1.contDiffAt, fun _ _ _ _ _ _ h => by rw [h.1]⟩
  have o2 : LocalObservable v (offFaces v I) fun z => ⟪z.2.1, e⟫ :=
    ⟨fun _ _ _ _ => s2.contDiffAt, fun z z' _ hz _ _ h => by
      rw [real_inner_comm, h.2.2.2 e (mem_tangent hz fun k hk _ => he k hk), real_inner_comm]⟩
  have hpos : along (fun z => ⟪z.1.1, e⟫) Γ = fun t => ⟪space (Γ t), e⟫ := by
    funext t
    rw [along, lift_space]
  have d1 (t : ℝ) (ht : t ∈ Ioo a b) := o1.hasDerivAt_along o2 (isOpen_offFaces I)
    (fun z _ => fderiv_of_line s1 (by
      have h := (position_line z.val 0).inner ℝ (hasDerivAt_const (0 : ℝ) e)
      simpa using h)) hΓ (hW t ht)
  have d2 (t : ℝ) (ht : t ∈ Ioo a b) := o2.hasDerivAt_along (obs_const _ (2 * 0))
    (isOpen_offFaces I) (fun z _ => fderiv_of_line s2 (by
      simp only [momentum_line, mul_zero]
      exact hasDerivAt_const _ _)) hΓ (hW t ht)
  rw [hpos] at d1
  have hc : Continuous fun t => ⟪space (Γ t), e⟫ :=
    (continuous_space.comp (continuous_ray hΓ)).inner continuous_const
  obtain ⟨c, m, h⟩ := exists_quadratic hab hc d1 d2
  exact ⟨c, m, fun t ht => by rw [h t ht]; ring⟩

/-- The quadratic law for the squared distance to a point common to the planes of the faces that
can be touched. -/
theorem radial_motion (hΓ : Normalized v Γ) {I : Set Face} {o : Point}
    (ho : ∀ k ∈ I, bary v k o = 0) {a b : ℝ} (hab : a < b)
    (hW : ∀ t ∈ Ioo a b, space (Γ t) ∈ offFaces v I) :
    ∃ c m : ℝ, ∀ t ∈ Icc a b, ‖space (Γ t) - o‖ ^ 2 = c + m * t + t ^ 2 := by
  have s1 : ContDiff ℝ ∞ fun z : Ambient => ‖z.1.1 - o‖ ^ 2 :=
    (smooth_position.sub contDiff_const).norm_sq ℝ
  have s2 : ContDiff ℝ ∞ fun z : Ambient => 2 * ⟪z.1.1 - o, z.2.1⟫ :=
    contDiff_const.mul ((smooth_position.sub contDiff_const).inner ℝ smooth_momentum)
  have s3 : ContDiff ℝ ∞ fun z : Ambient => 2 * z.2.2 ^ 2 :=
    contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow 2)
  have o1 : LocalObservable v (offFaces v I) fun z => ‖z.1.1 - o‖ ^ 2 :=
    ⟨fun _ _ _ _ => s1.contDiffAt, fun _ _ _ _ _ _ h => by rw [h.1]⟩
  have o2 : LocalObservable v (offFaces v I) fun z => 2 * ⟪z.1.1 - o, z.2.1⟫ :=
    ⟨fun _ _ _ _ => s2.contDiffAt, fun z z' _ hz _ _ h => by
      rw [← h.1, h.2.2.2 _ (mem_tangent hz fun k hk hkz => by
        rw [← bary_sub, hkz, ho k hk, sub_zero])]⟩
  have o3 : LocalObservable v (offFaces v I) fun z => 2 * z.2.2 ^ 2 :=
    ⟨fun _ _ _ _ => s3.contDiffAt, fun _ _ _ _ _ _ h => by rw [h.2.2.1]⟩
  have hpos : along (fun z => ‖z.1.1 - o‖ ^ 2) Γ = fun t => ‖space (Γ t) - o‖ ^ 2 := by
    funext t
    rw [along, lift_space]
  have d1 (t : ℝ) (ht : t ∈ Ioo a b) := o1.hasDerivAt_along o2 (isOpen_offFaces I)
    (fun z _ => fderiv_of_line s1 (by
      refine (position_line z.val o).norm_sq.congr_deriv ?_
      rw [zero_smul, add_zero])) hΓ (hW t ht)
  have d2 (t : ℝ) (ht : t ∈ Ioo a b) := o2.hasDerivAt_along o3 (isOpen_offFaces I)
    (fun z _ => fderiv_of_line s2 (by
      simp only [momentum_line]
      refine (((position_line z.val o).inner ℝ
        (hasDerivAt_const (0 : ℝ) z.val.2.1)).const_mul 2).congr_deriv ?_
      rw [inner_zero_right, zero_add, real_inner_self_eq_norm_sq, z.property.2.2]))
    hΓ (hW t ht)
  rw [hpos] at d1
  have hfreq (t : ℝ) : along (fun z : Ambient => 2 * z.2.2 ^ 2) Γ t = 2 * 1 := by
    norm_num [along, lift_freq, (hΓ.1 t).2]
  have hc : Continuous fun t => ‖space (Γ t) - o‖ ^ 2 :=
    ((continuous_space.comp (continuous_ray hΓ)).sub continuous_const).norm.pow 2
  obtain ⟨c, m, h⟩ := exists_quadratic hab hc d1 fun t ht => (d2 t ht).congr_deriv (hfreq t)
  exact ⟨c, m, fun t ht => by rw [h t ht, one_mul]⟩

/-- The properties of periodic rays that determine the rays near a product altitude. -/
structure RayLaws (v : Tet) (L : ℝ) (y : Path) : Prop where
  /-- The path stays in the tetrahedron. -/
  inside : ∀ t m, 0 ≤ bary v m (y t)
  /-- The path is periodic. -/
  periodic : Function.Periodic y L
  /-- The speed is at most one. -/
  speed : ∀ a b, ‖y a - y b‖ ≤ |a - b|
  /-- The affine law. -/
  affine : ∀ (I : Set Face) (e : Point), (∀ k ∈ I, ⟪grad v k, e⟫ = 0) → ∀ a b : ℝ, a < b →
    (∀ t ∈ Ioo a b, y t ∈ offFaces v I) → ∃ c m : ℝ, ∀ t ∈ Icc a b, ⟪y t, e⟫ = c + m * t
  /-- The quadratic law. -/
  radial : ∀ (I : Set Face) (o : Point), (∀ k ∈ I, bary v k o = 0) → ∀ a b : ℝ, a < b →
    (∀ t ∈ Ioo a b, y t ∈ offFaces v I) →
      ∃ c m : ℝ, ∀ t ∈ Icc a b, ‖y t - o‖ ^ 2 = c + m * t + t ^ 2
  /-- Every face is touched. -/
  touches : ∀ m, ∃ t, bary v m (y t) = 0

/-- Periodic rays satisfy the two laws. -/
theorem rayLaws_of_periodicRay (hv : AffineIndependent ℝ v) {L : ℝ} (hL : 0 < L) {y : Path}
    (hy : PeriodicRay v L y) : RayLaws v L y where
  inside := PeriodicRay.inside hy
  periodic := PeriodicRay.periodic hy
  speed a b := by
    have h := (lipschitz_of_periodicRay hy).dist_le_mul a b
    rwa [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq] at h
  affine I e he a b hab hW := by
    obtain ⟨Γ, hΓ, -, hs⟩ := hy
    simp only [← hs] at hW ⊢
    exact affine_motion hΓ he hab hW
  radial I o ho a b hab hW := by
    obtain ⟨Γ, hΓ, -, hs⟩ := hy
    simp only [← hs] at hW ⊢
    exact radial_motion hΓ ho hab hW
  touches m := by
    obtain ⟨t, ht⟩ := exists_mem_faces_of_periodicRay hv hL hy m
    exact ⟨t, mem_faces.mp ht⟩

/-- The path in the units of a chart that multiplies lengths by `c`. -/
def scalePath (c : ℝ) (y : Path) : Path :=
  ⟨fun t => c • y (t / c), (y.continuous.comp (continuous_id.div_const c)).const_smul c⟩

/-- The value of a scaled path. -/
theorem scalePath_apply (c : ℝ) (y : Path) (t : ℝ) : scalePath c y t = c • y (t / c) := rfl

/-- The value of a shifted path. -/
theorem shiftPath_apply (y : Path) (c t : ℝ) : shiftPath y c t = y (t + c) := rfl

/-- The time shift of a path that satisfies the two laws. -/
theorem RayLaws.shift {L : ℝ} {y : Path} (h : RayLaws v L y) (s : ℝ) :
    RayLaws v L (shiftPath y s) where
  inside t m := h.inside _ m
  periodic t := by
    rw [shiftPath_apply, shiftPath_apply, add_right_comm]
    exact h.periodic _
  speed a b := by
    have h1 := h.speed (a + s) (b + s)
    rwa [add_sub_add_right_eq_sub] at h1
  affine I e he a b hab hW := by
    obtain ⟨c, m, h1⟩ := h.affine I e he (a + s) (b + s) (by linarith) fun t ht => by
      have h2 := hW (t - s) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rwa [shiftPath_apply, sub_add_cancel] at h2
    refine ⟨c + m * s, m, fun t ht => ?_⟩
    rw [shiftPath_apply, h1 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    ring
  radial I o ho a b hab hW := by
    obtain ⟨c, m, h1⟩ := h.radial I o ho (a + s) (b + s) (by linarith) fun t ht => by
      have h2 := hW (t - s) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rwa [shiftPath_apply, sub_add_cancel] at h2
    refine ⟨c + m * s + s ^ 2, m + 2 * s, fun t ht => ?_⟩
    rw [shiftPath_apply, h1 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    ring
  touches m := by
    obtain ⟨t, ht⟩ := h.touches m
    exact ⟨t - s, by rw [shiftPath_apply, sub_add_cancel]; exact ht⟩

/-- The two laws under a similarity and a relabeling of the faces. -/
theorem RayLaws.chart {L : ℝ} {y : Path} (h : RayLaws v L y) {v' : Tet} (σ : Equiv.Perm Face)
    {c : ℝ} (hc : 0 < c) (hb : ∀ m x, bary v' m (c • x) = bary v (σ m) x)
    (hg : ∀ m, grad v' m = c⁻¹ • grad v (σ m)) : RayLaws v' (c * L) (scalePath c y) := by
  have hoff {I : Set Face} {a b : ℝ} (hW : ∀ t ∈ Ioo a b, scalePath c y t ∈ offFaces v' I) :
      ∀ t ∈ Ioo (a / c) (b / c), y t ∈ offFaces v (σ.symm ⁻¹' I) := by
    intro t ht k hk
    have h1 := hW (c * t) ⟨by rw [mul_comm]; exact (div_lt_iff₀ hc).mp ht.1,
      by rw [mul_comm]; exact (lt_div_iff₀ hc).mp ht.2⟩ (σ.symm k) hk
    rwa [scalePath_apply, hb, mul_div_cancel_left₀ _ hc.ne', Equiv.apply_symm_apply] at h1
  have hIcc {a b t : ℝ} (ht : t ∈ Icc a b) : t / c ∈ Icc (a / c) (b / c) :=
    ⟨div_le_div_of_nonneg_right ht.1 hc.le, div_le_div_of_nonneg_right ht.2 hc.le⟩
  refine ⟨fun t m => ?_, fun t => ?_, fun a b => ?_, fun I e he a b hab hW => ?_,
    fun I o ho a b hab hW => ?_, fun m => ?_⟩
  · rw [scalePath_apply, hb]
    exact h.inside _ _
  · rw [scalePath_apply, scalePath_apply, add_div, mul_div_cancel_left₀ _ hc.ne', h.periodic]
  · have h1 := h.speed (a / c) (b / c)
    rw [← sub_div, abs_div, abs_of_pos hc, le_div_iff₀ hc] at h1
    rw [scalePath_apply, scalePath_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le,
      mul_comm]
    exact h1
  · obtain ⟨d, m, h1⟩ := h.affine (σ.symm ⁻¹' I) e (fun k hk => by
      have h2 := he _ hk
      rw [hg, real_inner_smul_left, Equiv.apply_symm_apply] at h2
      exact (mul_eq_zero.mp h2).resolve_left (inv_ne_zero hc.ne')) (a / c) (b / c)
      (div_lt_div_of_pos_right hab hc) (hoff hW)
    refine ⟨c * d, m, fun t ht => ?_⟩
    rw [scalePath_apply, real_inner_smul_left, h1 _ (hIcc ht)]
    field_simp
  · have hco : c • (c⁻¹ • o) = o := smul_inv_smul₀ hc.ne' o
    obtain ⟨d, m, h1⟩ := h.radial (σ.symm ⁻¹' I) (c⁻¹ • o) (fun k hk => by
      have h2 := ho _ hk
      rwa [← hco, hb, Equiv.apply_symm_apply] at h2) (a / c) (b / c)
      (div_lt_div_of_pos_right hab hc) (hoff hW)
    refine ⟨c ^ 2 * d, c * m, fun t ht => ?_⟩
    have h3 : scalePath c y t - o = c • (y (t / c) - c⁻¹ • o) := by
      rw [scalePath_apply, smul_sub, hco]
    rw [h3, norm_smul, mul_pow, h1 _ (hIcc ht), Real.norm_eq_abs, sq_abs]
    field_simp
  · obtain ⟨t, ht⟩ := h.touches (σ m)
    exact ⟨c * t, by rw [scalePath_apply, mul_div_cancel_left₀ _ hc.ne', hb]; exact ht⟩

end HearingTetrahedra.Wave.OrbitCover
