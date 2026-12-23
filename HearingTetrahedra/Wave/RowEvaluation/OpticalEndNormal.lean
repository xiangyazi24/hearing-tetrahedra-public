import HearingTetrahedra.Wave.OrbitCover.OpticalEndNear
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkGeometry

/-!
# The normal of the band at the ray of an optical row

Let periodic rays converge to the ray of an optical two-mirror row, displaced before the active
edge along a fixed unit vector orthogonal to the ray. This vector is determined up to its sign:
it is the unit vector orthogonal to the ray whose component along the edge is preserved by the
motion of the closed path.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {i j k l : Face} {A B P Q : Point} {κ L : ℝ} {y : Path}

/-- The reflections of velocities agree. -/
theorem faceTurn_eq_reflectDir (m : Face) (w : Point) :
    faceTurn v m w = reflectDir v m w := faceTurn_apply v m w

/-- A ray that starts at the foot of the least triangle is at the foot only at the multiples of the
length. -/
theorem foot_times {p q : Point} {d c : ℝ} (R : EndRay v i j k l A p q L d c y) (hL : 0 < L)
    (hA : bary v i A = 0) {u : ℝ} (hu : y u = A) : ∃ m : ℤ, u = m * L := by
  have hper := PeriodicRay.periodic R.ray
  have hmem := toIcoMod_mem_Ico hL 0 u
  rw [zero_add] at hmem
  have h1 : y (toIcoMod hL 0 u) = A := by rw [toIcoMod, hper.sub_zsmul_eq, hu]
  have h0 : toIcoMod hL 0 u = 0 := by
    rcases hmem.1.eq_or_lt with h | h
    · exact h.symm
    exfalso
    rcases lt_or_ge (toIcoMod hL 0 u) c with h2 | h2
    · have h3 := (R.first _ ⟨h, h2⟩).1
      rw [h1, hA] at h3
      exact h3.false
    · have h3 := (R.second _ ⟨R.d_lt.trans_le h2, hmem.2⟩).1
      rw [h1, hA] at h3
      exact h3.false
  refine ⟨toIcoDiv hL 0 u, ?_⟩
  rw [toIcoMod, sub_eq_zero, zsmul_eq_mul] at h0
  exact h0

/-- **The normal of the band.** Periodic rays `z s` converge to the ray `y` of an optical row, and
at every small time before the edge they are displaced by `s n`. Then `n` is up to its sign the unit
vector `w` orthogonal to the ray whose component along the edge is preserved by the motion. -/
theorem band_normal (T : MirrorTriangle v i j k l A B P Q κ L) (hopt : OpticalAngle v i j A B)
    (hy : y ∈ rays v L) (hvis : OrderedVisits y L (A, P, Q)) {t₀ ξ₀ : ℝ} {e n w : Point}
    (ht₀ : y t₀ = A) (hξ₀ : 0 < ξ₀)
    (line : ∀ t ∈ Icc (t₀ - ξ₀) t₀, y t = A + (t - t₀) • e) (hn : ‖n‖ = 1) (hne : ⟪n, e⟫ = 0)
    {z : ℝ → Path} (hz : Tendsto z (𝓝[>] 0) (𝓝 y)) (hzr : ∀ᶠ s in 𝓝[>] 0, z s ∈ rays v L)
    (hzn : ∀ ξ ∈ Ioc 0 ξ₀, ∀ᶠ s in 𝓝[>] 0, z s (t₀ - ξ) = y (t₀ - ξ) + s • n)
    (hw : ‖w‖ = 1) (hwe : ⟪w, e⟫ = 0)
    (haxis : ∀ u, ⟪grad v i, u⟫ = 0 → ⟪grad v j, u⟫ = 0 →
      ⟪faceTurn v k (faceTurn v l w), u⟫ = ⟪w, u⟫) : n = w ∨ n = -w := by
  obtain ⟨D, hf, hν, hgi, hgj, ni, nj, hα, haa, hbb, hab, hae, hbe, hee⟩ :=
    exists_edgeWedge T.independent T.ne_ij T.A_i T.A_j
  subst hf
  obtain ⟨g, g', ψ, φ, χ, ρ, h, h', σ, m, F⟩ :=
    T.exists_endFrame hopt D rfl hν hgi hgj ni nj hα haa hbb hab hae hbe hee
  have hop : Real.pi / D.ν = dihedral v i j := by rw [hν, div_div_cancel₀ Real.pi_ne_zero]
  have H : D.Walls i j :=
    { aa := haa
      bb := hbb
      ab := hab
      ae := hae
      be := hbe
      ee := hee
      opening := by rw [hop]; exact hα
      normal_i := hgi
      normal_j := by rw [hop]; exact hgj
      pos_i := ni
      pos_j := nj
      foot_i := T.A_i
      foot_j := T.A_j }
  obtain ⟨a, ha, x₀, x₁, x₂⟩ := T.exists_start hy hvis
  have R := T.endRay ha x₀ x₁ x₂
  have hvis' : OrderedVisits (timeShift y a) L (D.foot, P, Q) := by
    refine ⟨0, dist D.foot P, dist D.foot P + dist P Q, dist_nonneg,
      le_add_of_nonneg_right dist_nonneg, ?_, x₀, x₁, x₂⟩
    linarith [T.perimeter, dist_nonneg (x := Q) (y := D.foot)]
  obtain ⟨δ, η, b, S, cf, E, hb, hd, hc, hoff⟩ := F.exists_endBand H T.independent T.cover R
  set p : Point := (dist D.foot Q)⁻¹ • (D.foot - Q)
  have hL := T.pos
  have hδ := E.δ_pos
  -- the times are counted from the edge
  have hshift : timeShift y a = timeShift y t₀ := by
    obtain ⟨q, hq⟩ := foot_times R hL T.A_i (u := t₀ - a)
      (by rw [timeShift_apply, sub_add_cancel, ht₀])
    refine ContinuousMap.ext fun u => ?_
    have h1 := (PeriodicRay.periodic ha).sub_zsmul_eq (x := u + (t₀ - a)) q
    rw [zsmul_eq_mul, ← hq, add_sub_cancel_right, timeShift_apply, timeShift_apply] at h1
    rw [timeShift_apply, timeShift_apply, h1]
    congr 1
    ring
  rw [hshift] at R hvis' E x₀ hoff
  set Y : Path := timeShift y t₀
  have hYt (u : ℝ) : Y u = y (t₀ + u) := by rw [timeShift_apply, add_comm]
  obtain ⟨ε, hε, before, -⟩ := F.exists_cone
  -- the time before the edge
  obtain ⟨ξ, hξ, h1, h2, h3⟩ : ∃ ξ, 0 < ξ ∧ ξ ≤ ξ₀ ∧ ξ ≤ δ ∧ ξ < L / 2 :=
    ⟨min (min ξ₀ δ) (L / 4), lt_min (lt_min hξ₀ hδ) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans_lt (by linarith)⟩
  have hYξ : Y (-ξ) = D.foot + (-ξ) • e := by
    rw [hYt, line _ ⟨by linarith, by linarith⟩]
    congr 2
    ring
  have hep : e = p := by
    have h4 := R.arrive (-ξ) ⟨by linarith, by linarith⟩
    rw [hYξ, add_right_inj] at h4
    exact smul_right_injective Point (neg_ne_zero.mpr hξ.ne') h4
  rw [hep] at hne hwe hYξ
  -- the other times of a period are off the foot
  let K : Set ℝ := Icc (-(L / 2)) (L / 2) ∩ {r | ξ / 2 ≤ |r|}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  obtain ⟨μ, hμ, far⟩ : ∃ μ, 0 < μ ∧ ∀ r ∈ K, μ ≤ dist (Y r) D.foot := by
    have h4 : D.foot ∈ (Y '' K)ᶜ := by
      rintro ⟨r, ⟨hr, hr'⟩, hr₂⟩
      obtain ⟨q, hq⟩ := foot_times R hL T.A_i hr₂
      have h5 : ξ / 2 ≤ |r| := hr'
      have h6 : |(q : ℝ)| * L ≤ L / 2 := by
        rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL, ← hq]
        exact abs_le.mpr hr
      have h7 : |(q : ℝ)| < 1 := by
        by_contra! h8
        linarith [mul_le_mul_of_nonneg_right h8 hL.le]
      have h8 : q = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast h7)
      rw [hq, h8, Int.cast_zero, zero_mul, abs_zero] at h5
      linarith
    obtain ⟨μ, hμ, h5⟩ := Metric.isOpen_iff.mp (hK.image Y.continuous).isClosed.isOpen_compl _ h4
    refine ⟨μ, hμ, fun r hr => ?_⟩
    by_contra! h6
    exact h5 h6 ⟨r, hr, rfl⟩
  have hU : IsOpen {x : Point | μ / 2 < dist x D.foot} := isOpen_lt continuous_const (by fun_prop)
  have ev₁ := ContinuousMap.eventually_mapsTo (f := Y) hK hU
    fun r hr => (half_lt_self hμ).trans_le (far r hr)
  obtain ⟨S₀, hS₀, near⟩ : ∃ S₀, 0 < S₀ ∧ ∀ s ∈ Ico 0 S, s < S₀ →
      MapsTo (cf s) K {x : Point | μ / 2 < dist x D.foot} := by
    have h4 := (E.continuousOn F 0 ⟨le_rfl, E.S_pos⟩).tendsto
    rw [E.zero] at h4
    obtain ⟨S₀, hS₀, h5⟩ := Metric.mem_nhdsWithin_iff.mp (h4.eventually ev₁)
    refine ⟨S₀, hS₀, fun s hs h6 => h5 ⟨?_, hs⟩⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact h6
  obtain ⟨S₁, hS₁, s1, s2, s3⟩ : ∃ S₁, 0 < S₁ ∧ S₁ ≤ S ∧ S₁ ≤ S₀ ∧ S₁ ≤ ε * (ξ / 2) :=
    ⟨min (min S S₀) (ε * (ξ / 2)), lt_min (lt_min E.S_pos hS₀) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have ev₂ := E.eventually_member F H T (fun n => by rw [hν]; exact T.active n) R hvis' hb hd hc
    hoff S₁ ⟨hS₁, s1⟩
  have ev₃ : ∀ᶠ x : Path in 𝓝 Y, dist (x 0) D.foot < μ / 2 := by
    have h4 : Continuous fun x : Path => dist (x 0) D.foot :=
      (continuous_eval_const (F := Path) (0 : ℝ)).dist continuous_const
    refine h4.continuousAt.eventually_lt continuousAt_const ?_
    rw [x₀, dist_self]
    exact half_pos hμ
  have hZ : Tendsto (fun s => timeShift (z s) t₀) (𝓝[>] 0) (𝓝 Y) := by
    have h4 : Continuous fun x : Path => timeShift x t₀ :=
      ContinuousMap.continuous_precomp ⟨fun u : ℝ => u + t₀, by fun_prop⟩
    exact (h4.tendsto y).comp hz
  obtain ⟨s, k₁, k₂, k₃, k₄, k₅⟩ := ((hZ.eventually ev₂).and ((hZ.eventually ev₃).and
    (hzr.and ((hzn ξ ⟨hξ, h1⟩).and self_mem_nhdsWithin)))).exists
  have hs0 : 0 < s := k₅
  obtain ⟨s', ⟨hs1, hs2⟩, r₀, hr₀⟩ := k₁ (periodicRay_shiftPath k₃ t₀)
  have hmemS : s' ∈ Ico 0 S := ⟨hs1, hs2.trans_le s1⟩
  -- the shift is small
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Icc (-(L / 2)) (L / 2), timeShift (cf s') r = timeShift (z s) t₀ := by
    have h4 := toIcoMod_mem_Ico hL (-(L / 2)) r₀
    refine ⟨_, ⟨h4.1, by linarith [h4.2]⟩, ?_⟩
    rw [← hr₀]
    refine ContinuousMap.ext fun u => ?_
    rw [timeShift_apply, timeShift_apply, toIcoMod, ← add_sub_assoc,
      (PeriodicRay.periodic (E.ray s' hmemS)).sub_zsmul_eq]
  have hzu (u : ℝ) : z s (u + t₀) = cf s' (u + r) := by
    rw [← timeShift_apply, ← timeShift_apply, hr']
  have hr₁ : |r| < ξ / 2 := by
    by_contra! h4
    have h5 := near s' hmemS (hs2.trans_le s2) ⟨hr, h4⟩
    have h6 := hzu 0
    rw [zero_add, zero_add] at h6
    change μ / 2 < dist (cf s' r) D.foot at h5
    rw [← h6] at h5
    rw [timeShift_apply, zero_add] at k₂
    linarith
  obtain ⟨r1, r2⟩ := abs_lt.mp hr₁
  have key : s • n = s' • g + r • p := by
    have h4 := hzu (-ξ)
    have h5 : -ξ + t₀ = t₀ - ξ := by ring
    have h6 : ε * (ξ / 2) ≤ ε * -(-ξ + r) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    rw [h5, k₄, sub_eq_add_neg, ← hYt, hYξ, E.at_edge s' hmemS _ ⟨by linarith, by linarith⟩,
      H.edgePiece_before (Ioo_subset_Icc_self (before _ _ (by linarith) (by
        rw [abs_of_nonneg hs1]
        exact (hs2.trans_le s3).trans_le h6)))] at h4
    have h7 : D.foot + -ξ • p + s • n = D.foot + -ξ • p + (s' • g + r • p) := by
      rw [h4]
      module
    exact add_left_cancel h7
  have hgn : ‖g‖ = 1 := by
    have h4 := F.norm_g
    rw [real_inner_self_eq_norm_sq] at h4
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h4
  have hr0 : r = 0 := by
    have h4 := congrArg (fun x => ⟪x, p⟫) key
    simp only [inner_add_left, real_inner_smul_left, hne, F.norm_p,
      real_inner_comm p g, F.orth] at h4
    linarith
  rw [hr0, zero_smul, add_zero] at key
  have hss : s = s' := by
    have h4 := congrArg norm key
    rwa [norm_smul, norm_smul, hn, hgn, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs0,
      abs_of_nonneg hs1, mul_one, mul_one] at h4
  have hng : n = g := by
    rw [← hss] at key
    exact smul_right_injective Point hs0.ne' key
  -- the given vector spans the same line
  have hk := OrbitCover.grad_ne_zero T.independent k
  have hl := OrbitCover.grad_ne_zero T.independent l
  have hspan := F.span w (by
    have h4 := haxis D.e (by rw [hgi, real_inner_smul_left, hbe, mul_zero]) (by
      rw [hgj, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        hae, hbe]
      ring)
    rw [faceTurn_eq_reflectDir, faceTurn_eq_reflectDir] at h4
    rw [← h4, ← inner_reflectDir hl w, reflectDir_reflectDir hl, ← inner_reflectDir hk,
      reflectDir_reflectDir hk])
  rw [hwe, zero_smul, zero_add] at hspan
  have h4 := congrArg norm hspan
  rw [norm_smul, hw, hgn, mul_one, Real.norm_eq_abs] at h4
  rcases abs_eq_abs.mp (h4.symm.trans abs_one.symm) with h5 | h5
  · left
    rw [hspan, h5, one_smul, hng]
  · right
    rw [hspan, h5, neg_one_smul, neg_neg, hng]

end HearingTetrahedra.Wave.RowEvaluation
