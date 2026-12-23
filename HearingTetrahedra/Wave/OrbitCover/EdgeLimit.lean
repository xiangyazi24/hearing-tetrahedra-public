import HearingTetrahedra.Wave.OrbitCover.EdgePassage
import Mathlib.Topology.CompactOpen

/-!
# Rays near a path through an edge

Let a path pass through an edge at time zero, and let the azimuths before and after the passage
be such that no unfolded straight line joins them. Then every compressed ray that is close to
the path meets the edge. In the limit of rays that miss the edge the unfolded turn is a half
turn, and the law of cosines for the azimuths becomes the optical condition.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open scoped Topology RealInnerProductSpace ContDiff

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {W : Set Point} (D : EdgeWedge v W)

namespace EdgeWedge

/-- The square of the distance to the edge is continuous. -/
theorem continuous_distSq : Continuous D.distSq := by
  unfold distSq
  fun_prop

/-- The azimuth is continuous off the edge. -/
theorem continuousAt_azimuth {x : Point} (hx : Inside v x) (hW : x ∈ W) :
    ContinuousAt (fun x => (D.pos x).arg) x := by
  have h1 : Continuous D.pos := by
    have h2 : D.pos = fun x =>
        ((⟪x - D.foot, D.a⟫ : ℝ) : ℂ) + ((⟪x - D.foot, D.b⟫ : ℝ) : ℂ) * Complex.I := by
      funext x
      apply Complex.ext <;> simp [pos]
    rw [h2]
    fun_prop
  exact ContinuousAt.comp (g := Complex.arg) (f := D.pos)
    (Complex.continuousAt_arg (D.slit x hx hW)) h1.continuousAt

/-- The cosine of the scaled azimuth is continuous off the edge. -/
theorem continuousAt_cosine {x : Point} (hx : Inside v x) (hW : x ∈ W) :
    ContinuousAt D.cosine x :=
  ContinuousAt.comp (g := Real.cos) (f := fun x => D.ν * (D.pos x).arg)
    Real.continuous_cos.continuousAt (continuousAt_const.mul (D.continuousAt_azimuth hx hW))

/-- The square of the distance to the edge is positive in the region. -/
theorem distSq_pos' {x : Point} (hx : Inside v x) (hW : x ∈ W) : 0 < D.distSq x := by
  have h1 := Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (D.slit x hx hW))
  rw [Complex.normSq_apply] at h1
  rw [distSq]
  linarith

/-- The coefficient of the square of the time in the squared distance to the edge. -/
def curvature (δ : ℝ) (z : C(ℝ, Point)) : ℝ :=
  (D.distSq (z δ) + D.distSq (z (-δ)) - 2 * D.distSq (z 0)) / (2 * δ ^ 2)

/-- Half of the coefficient of the time in the squared distance to the edge. -/
def slope (δ : ℝ) (z : C(ℝ, Point)) : ℝ := (D.distSq (z δ) - D.distSq (z (-δ))) / (4 * δ)

/-- The square of the angular momentum in terms of the squared distances. -/
def momentumSq (δ : ℝ) (z : C(ℝ, Point)) : ℝ :=
  D.distSq (z 0) * D.curvature δ z - D.slope δ z ^ 2

/-- The angle of the turn about the edge. -/
def turn (δ : ℝ) (z : C(ℝ, Point)) : ℝ :=
  Real.arctan ((D.slope δ z + D.curvature δ z * δ) / √(D.momentumSq δ z)) -
    Real.arctan ((D.slope δ z - D.curvature δ z * δ) / √(D.momentumSq δ z))

/-- The passage of a ray in terms of the squared distances at three times. -/
theorem passage_path {z : C(ℝ, Point)} {Γ : ℝ → Phase v} (hΓ : Normalized v Γ)
    (hs : ∀ u, space (Γ u) = z u) {δ : ℝ} (hδ : 0 < δ) (hW : ∀ t ∈ Icc (-δ) δ, z t ∈ W) :
    (∀ t ∈ Icc (-δ) δ,
        D.distSq (z t) = D.distSq (z 0) + 2 * D.slope δ z * t + D.curvature δ z * t ^ 2 ∧
        along D.radial Γ t = D.slope δ z + D.curvature δ z * t ∧
        ⟪(lift (Γ t)).val.2.1, D.e⟫ = ⟪(lift (Γ 0)).val.2.1, D.e⟫ ∧
        ⟪z t - D.foot, D.e⟫ = ⟪z 0 - D.foot, D.e⟫ + ⟪(lift (Γ 0)).val.2.1, D.e⟫ * t ∧
        along D.ang Γ t ^ 2 = D.momentumSq δ z) ∧
      0 ≤ D.momentumSq δ z ∧
      (0 < D.momentumSq δ z →
        D.cosine (z (-δ)) ^ 2 + D.cosine (z δ) ^ 2 -
            2 * D.cosine (z (-δ)) * D.cosine (z δ) * Real.cos (D.ν * D.turn δ z) =
          Real.sin (D.ν * D.turn δ z) ^ 2 ∧
        D.cosine (z (-δ)) * D.cosine (z δ) +
            Real.sin (D.ν * (D.pos (z (-δ))).arg) * Real.sin (D.ν * (D.pos (z δ)).arg) *
              (along D.ang Γ (-δ) * along D.ang Γ δ / D.momentumSq δ z) =
          Real.cos (D.ν * D.turn δ z)) := by
  obtain ⟨m, n, f1, f2, f3⟩ := D.passage hΓ hδ fun t ht => by rw [hs]; exact hW t ht
  simp only [hs] at f1 f2 f3
  have hle : -δ ≤ δ := by linarith
  have g1 := (f1 δ (right_mem_Icc.mpr hle)).1
  have g2 := (f1 (-δ) (left_mem_Icc.mpr hle)).1
  have en : n = D.curvature δ z := by
    rw [curvature, g1, g2]
    field_simp
    ring
  have em : m = D.slope δ z := by
    rw [slope, g1, g2]
    field_simp
    ring
  rw [en, em] at f1 f2 f3
  exact ⟨f1, f2, f3⟩

/-- For rays that stay off the edge and converge to a path through the edge the angular momentum
is not zero and the turn converges to a half turn. -/
theorem tendsto_turn (y : C(ℝ, Point)) {δ q : ℝ} (hδ : 0 < δ) (hq : 0 < q)
    (h0 : D.distSq (y 0) = 0) (h1 : D.distSq (y (-δ)) = q) (h2 : D.distSq (y δ) = q)
    {l : Filter C(ℝ, Point)} (hl : l ≤ 𝓝 y)
    (hS : ∀ᶠ z in l, ∃ Γ : ℝ → Phase v, Normalized v Γ ∧ (∀ u, space (Γ u) = z u) ∧
      ∀ t ∈ Icc (-δ) δ, z t ∈ W) :
    (∀ᶠ z in l, 0 < D.momentumSq δ z) ∧ Tendsto (D.turn δ) l (𝓝 Real.pi) := by
  have hev (t : ℝ) : Tendsto (fun z : C(ℝ, Point) => z t) l (𝓝 (y t)) :=
    ((continuous_eval_const t).tendsto y).mono_left hl
  have hR (t : ℝ) : Tendsto (fun z : C(ℝ, Point) => D.distSq (z t)) l (𝓝 (D.distSq (y t))) :=
    (D.continuous_distSq.tendsto _).comp (hev t)
  have hn : Tendsto (D.curvature δ) l (𝓝 (q / δ ^ 2)) := by
    have h3 := (((hR δ).add (hR (-δ))).sub ((hR 0).const_mul 2)).div_const (2 * δ ^ 2)
    rw [h0, h1, h2] at h3
    have h4 : (q + q - 2 * 0) / (2 * δ ^ 2) = q / δ ^ 2 := by
      field_simp
      ring
    rw [h4] at h3
    exact h3
  have hm : Tendsto (D.slope δ) l (𝓝 0) := by
    have h3 := ((hR δ).sub (hR (-δ))).div_const (4 * δ)
    rw [h1, h2, sub_self, zero_div] at h3
    exact h3
  have hK : Tendsto (D.momentumSq δ) l (𝓝 0) := by
    have h3 := ((hR 0).mul hn).sub (hm.pow 2)
    rw [h0, zero_mul, zero_pow two_ne_zero, sub_zero] at h3
    exact h3
  have hp : Tendsto (fun z => D.slope δ z + D.curvature δ z * δ) l (𝓝 (q / δ)) := by
    have h3 := hm.add (hn.mul_const δ)
    convert h3 using 2
    field_simp
    ring
  have hp' : Tendsto (fun z => D.slope δ z - D.curvature δ z * δ) l (𝓝 (-(q / δ))) := by
    have h3 := hm.sub (hn.mul_const δ)
    convert h3 using 2
    field_simp
    ring
  have hqδ : 0 < q / δ := div_pos hq hδ
  have hpos : ∀ᶠ z in l, 0 < D.momentumSq δ z := by
    have hqδ2 : 0 < q / δ ^ 2 := by positivity
    filter_upwards [hS, hn.eventually (lt_mem_nhds hqδ2),
      hp.eventually (lt_mem_nhds hqδ), hp'.eventually (gt_mem_nhds (neg_neg_of_pos hqδ))]
      with z ⟨Γ, hΓ, hs, hW⟩ e1 e2 e3
    obtain ⟨f1, f2, -⟩ := D.passage_path hΓ hs hδ hW
    refine lt_of_le_of_ne f2 fun hK0 => ?_
    have ht : -(D.slope δ z / D.curvature δ z) ∈ Icc (-δ) δ := by
      have h3 : D.slope δ z / D.curvature δ z * D.curvature δ z = D.slope δ z :=
        div_mul_cancel₀ _ e1.ne'
      constructor <;> by_contra h4 <;> push Not at h4 <;> nlinarith
    have h4 := (f1 _ ht).1
    have h5 : 0 < D.distSq (z (-(D.slope δ z / D.curvature δ z))) := by
      apply D.distSq_pos' _ (hW _ ht)
      rw [← hs, ← lift_space]
      exact (lift (Γ _)).property.1
    have h6 : D.distSq (z (-(D.slope δ z / D.curvature δ z))) * D.curvature δ z =
        D.momentumSq δ z := by
      rw [h4, momentumSq]
      field_simp
      ring
    rw [← hK0] at h6
    exact (mul_pos h5 e1).ne' h6
  refine ⟨hpos, ?_⟩
  have hinv : Tendsto (fun z => (√(D.momentumSq δ z))⁻¹) l atTop := by
    apply tendsto_inv_nhdsGT_zero.comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hpos.mono fun z hz => Real.sqrt_pos.mpr hz⟩
    have h3 := (Real.continuous_sqrt.tendsto 0).comp hK
    rw [Real.sqrt_zero] at h3
    exact h3
  have a1 : Tendsto (fun z => Real.arctan
      ((D.slope δ z + D.curvature δ z * δ) / √(D.momentumSq δ z))) l (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (hp.pos_mul_atTop hqδ hinv)
  have a2 : Tendsto (fun z => Real.arctan
      ((D.slope δ z - D.curvature δ z * δ) / √(D.momentumSq δ z))) l (𝓝 (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (hp'.neg_mul_atTop (neg_neg_of_pos hqδ) hinv)
  have h3 := a1.sub a2
  rwa [sub_neg_eq_add, add_halves] at h3

/-- Compressed rays close to a path through the edge do not stay off the edge, unless the
azimuths of the path before and after the passage satisfy the optical condition. -/
theorem eventually_meets (y : C(ℝ, Point)) {δ q : ℝ} (hδ : 0 < δ) (hq : 0 < q)
    (h0 : D.distSq (y 0) = 0) (h1 : D.distSq (y (-δ)) = q) (h2 : D.distSq (y δ) = q)
    (i1 : Inside v (y (-δ))) (i2 : Inside v (y δ)) (w1 : y (-δ) ∈ W) (w2 : y δ ∈ W)
    (hopt : D.cosine (y (-δ)) ^ 2 + D.cosine (y δ) ^ 2 -
      2 * D.cosine (y (-δ)) * D.cosine (y δ) * Real.cos (D.ν * Real.pi) ≠
        Real.sin (D.ν * Real.pi) ^ 2) :
    ∀ᶠ z : C(ℝ, Point) in 𝓝 y, ∀ Γ : ℝ → Phase v, Normalized v Γ →
      (∀ u, space (Γ u) = z u) → ¬ ∀ t ∈ Icc (-δ) δ, z t ∈ W := by
  let S : Set C(ℝ, Point) := {z | ∃ Γ : ℝ → Phase v, Normalized v Γ ∧
      (∀ u, space (Γ u) = z u) ∧ ∀ t ∈ Icc (-δ) δ, z t ∈ W}
  by_contra hcon
  have hfreq : ∃ᶠ z : C(ℝ, Point) in 𝓝 y, z ∈ S :=
    fun h => hcon (h.mono fun z hz Γ hΓ hs hW => hz ⟨Γ, hΓ, hs, hW⟩)
  let l : Filter C(ℝ, Point) := 𝓝 y ⊓ 𝓟 S
  have : l.NeBot := frequently_mem_iff_neBot.mp hfreq
  have hS : ∀ᶠ z in l, z ∈ S := mem_inf_of_right (mem_principal_self S)
  obtain ⟨hpos, hturn⟩ := D.tendsto_turn y hδ hq h0 h1 h2 (l := l) inf_le_left hS
  have hev (t : ℝ) : Tendsto (fun z : C(ℝ, Point) => z t) l (𝓝 (y t)) :=
    ((continuous_eval_const t).tendsto y).mono_left inf_le_left
  have a3 := hturn.const_mul D.ν
  have c1 := (D.continuousAt_cosine i1 w1).tendsto.comp (hev (-δ))
  have c2 := (D.continuousAt_cosine i2 w2).tendsto.comp (hev δ)
  have hl := ((c1.pow 2).add (c2.pow 2)).sub
    (((c1.const_mul 2).mul c2).mul ((Real.continuous_cos.tendsto _).comp a3))
  have hr := ((Real.continuous_sin.tendsto _).comp a3).pow 2
  refine hopt (tendsto_nhds_unique (hl.congr' ?_) hr)
  filter_upwards [hS, hpos] with z ⟨Γ, hΓ, hs, hW⟩ hz
  exact ((D.passage_path hΓ hs hδ hW).2.2 hz).1

/-- Compressed rays close to a path through the edge that stay off the edge keep the sense in
which they turn about the edge, unless the bisector of the two azimuths of the path satisfies the
optical condition. -/
theorem eventually_same_sense (y : C(ℝ, Point)) {δ q : ℝ} (hδ : 0 < δ) (hq : 0 < q)
    (h0 : D.distSq (y 0) = 0) (h1 : D.distSq (y (-δ)) = q) (h2 : D.distSq (y δ) = q)
    (i1 : Inside v (y (-δ))) (i2 : Inside v (y δ)) (w1 : y (-δ) ∈ W) (w2 : y δ ∈ W)
    (hopt : Real.cos (D.ν * ((D.pos (y (-δ))).arg + (D.pos (y δ)).arg)) ≠
      Real.cos (D.ν * Real.pi)) :
    ∀ᶠ z : C(ℝ, Point) in 𝓝 y, ∀ Γ : ℝ → Phase v, Normalized v Γ →
      (∀ u, space (Γ u) = z u) → (∀ t ∈ Icc (-δ) δ, z t ∈ W) →
        along D.ang Γ δ = along D.ang Γ (-δ) ∧ along D.ang Γ (-δ) ≠ 0 := by
  let S : Set C(ℝ, Point) := {z | ∃ Γ : ℝ → Phase v, Normalized v Γ ∧
      (∀ u, space (Γ u) = z u) ∧ (∀ t ∈ Icc (-δ) δ, z t ∈ W) ∧
        ¬(along D.ang Γ δ = along D.ang Γ (-δ) ∧ along D.ang Γ (-δ) ≠ 0)}
  by_contra hcon
  have hfreq : ∃ᶠ z : C(ℝ, Point) in 𝓝 y, z ∈ S :=
    fun h => hcon (h.mono fun z hz Γ hΓ hs hW => by
      by_contra h3
      exact hz ⟨Γ, hΓ, hs, hW, h3⟩)
  let l : Filter C(ℝ, Point) := 𝓝 y ⊓ 𝓟 S
  have : l.NeBot := frequently_mem_iff_neBot.mp hfreq
  have hS : ∀ᶠ z in l, z ∈ S := mem_inf_of_right (mem_principal_self S)
  obtain ⟨hpos, hturn⟩ := D.tendsto_turn y hδ hq h0 h1 h2 (l := l) inf_le_left
    (hS.mono fun z ⟨Γ, hΓ, hs, hW, _⟩ => ⟨Γ, hΓ, hs, hW⟩)
  have hev (t : ℝ) : Tendsto (fun z : C(ℝ, Point) => z t) l (𝓝 (y t)) :=
    ((continuous_eval_const t).tendsto y).mono_left inf_le_left
  have a1 := (D.continuousAt_azimuth i1 w1).tendsto.comp (hev (-δ))
  have a2 := (D.continuousAt_azimuth i2 w2).tendsto.comp (hev δ)
  have hl := (Real.continuous_cos.tendsto _).comp ((a1.add a2).const_mul D.ν)
  have hr := (Real.continuous_cos.tendsto _).comp (hturn.const_mul D.ν)
  refine hopt (tendsto_nhds_unique (hl.congr' ?_) hr)
  filter_upwards [hS, hpos] with z ⟨Γ, hΓ, hs, hW, hne⟩ hz
  obtain ⟨f1, -, f3⟩ := D.passage_path hΓ hs hδ hW
  have hle : -δ ≤ δ := by linarith
  have g1 := (f1 δ (right_mem_Icc.mpr hle)).2.2.2.2
  have g2 := (f1 (-δ) (left_mem_Icc.mpr hle)).2.2.2.2
  have g3 : along D.ang Γ (-δ) ≠ 0 := by
    intro h3
    rw [h3] at g2
    norm_num at g2
    exact hz.ne g2
  have g4 : along D.ang Γ δ = -along D.ang Γ (-δ) :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (g1.trans g2.symm)).resolve_left fun h3 => hne ⟨h3, g3⟩
  have g5 := (f3 hz).2
  have g6 : along D.ang Γ (-δ) * along D.ang Γ δ / D.momentumSq δ z = -1 := by
    rw [g4, ← g2]
    field_simp
  rw [g6] at g5
  change Real.cos (D.ν * ((D.pos (z (-δ))).arg + (D.pos (z δ)).arg)) = Real.cos (D.ν * D.turn δ z)
  rw [← g5, mul_add, Real.cos_add]
  simp only [cosine]
  ring

end EdgeWedge

end HearingTetrahedra.Wave.OrbitCover
