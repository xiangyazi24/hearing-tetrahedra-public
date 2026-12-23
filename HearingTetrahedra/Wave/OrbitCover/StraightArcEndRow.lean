import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover
import HearingTetrahedra.Wave.OrbitCover.OpticalEndRow

/-!
# The straight family at the ray of an optical row

The glide band which ends at the ray of an optical two-mirror row has a window at the first
mirror on which its members are parallel translates, and at every interior time of the end ray
the members with small displacement are parallel translates of it.
-/

noncomputable section

open Set Filter Metric
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.ForbiddenTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ}

/-- A reflected direction keeps its length. -/
private theorem norm_reflected {m : Face} (hg : grad v m ≠ 0) (x : Point) :
    ‖reflectDir v m x‖ = ‖x‖ := by
  have h := inner_reflectDir hg x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- A folded point in the interior is, nearby, a plane motion: the identity or a reflection. -/
theorem planeFold_germ (hv : AffineIndependent ℝ v) (m : Face) {a u w : Point}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (horth : ⟪w, u⟫ = 0)
    (inside : planeFold v m a ∈ tetrahedronInterior v) :
    ∃ N D : Point, ‖N‖ = 1 ∧ ‖D‖ = 1 ∧ ⟪N, D⟫ = 0 ∧ ∃ η > 0, ∀ h k : ℝ, |h| < η → |k| < η →
      planeFold v m (a + h • w + k • u) = planeFold v m a + k • D + h • N ∧
        planeFold v m (a + h • w + k • u) ∈ tetrahedronInterior v := by
  have pos := (mem_tetrahedronInterior_iff_bary hv _).mp inside
  have hg := grad_ne_zero hv m
  have ne : bary v m a ≠ 0 := fun h0 => by
    have := pos m
    rw [planeFold_of_nonneg h0.ge, h0] at this
    exact lt_irrefl _ this
  have near (s : Set Point) (hs : IsOpen s) (ha : a ∈ s) :
      ∃ η > 0, ∀ h k : ℝ, |h| < η → |k| < η → a + h • w + k • u ∈ s := by
    obtain ⟨ρ, hρ, ball⟩ := Metric.isOpen_iff.mp hs a ha
    refine ⟨ρ / 2, half_pos hρ, fun h k hh hk => ball ?_⟩
    rw [mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, hu, hw, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have op : IsOpen (planeFold v m ⁻¹' (tetrahedronInterior v : Set Point)) :=
    (tetrahedronInterior v).isOpen.preimage (continuous_planeFold m)
  obtain ⟨η₁, h₁, k₁⟩ := near _ op inside
  have cont : Continuous fun x : Point => bary v m x := continuous_bary m
  rcases ne.lt_or_gt with neg | pos'
  · obtain ⟨η₂, h₂, k₂⟩ := near {x | bary v m x < 0} (isOpen_lt cont continuous_const) neg
    refine ⟨reflectDir v m w, reflectDir v m u, by rw [norm_reflected hg, hw],
      by rw [norm_reflected hg, hu], by rw [inner_reflectDir hg, horth], min η₁ η₂,
      lt_min h₁ h₂, fun h k hh hk => ⟨?_, ?_⟩⟩
    · rw [planeFold_of_nonpos neg.le,
        planeFold_of_nonpos (k₂ h k (hh.trans_le (min_le_right _ _))
          (hk.trans_le (min_le_right _ _))).le,
        add_assoc, reflectFace_add, reflectDir_add, reflectDir_smul, reflectDir_smul]
      module
    · exact k₁ h k (hh.trans_le (min_le_left _ _)) (hk.trans_le (min_le_left _ _))
  · obtain ⟨η₂, h₂, k₂⟩ := near {x | 0 < bary v m x} (isOpen_lt continuous_const cont) pos'
    refine ⟨w, u, hw, hu, horth, min η₁ η₂, lt_min h₁ h₂, fun h k hh hk => ⟨?_, ?_⟩⟩
    · rw [planeFold_of_nonneg pos'.le,
        planeFold_of_nonneg (k₂ h k (hh.trans_le (min_le_right _ _))
          (hk.trans_le (min_le_right _ _))).le]
      module
    · exact k₁ h k (hh.trans_le (min_le_left _ _)) (hk.trans_le (min_le_left _ _))

/-- The straight family at the end of a glide band. -/
structure EndStraight (v : Fin 4 → Point) (L : ℝ) (y : Path) (cf : ℝ → Path) (S : ℝ)
    (m e : Point) (t₁ t₂ : ℝ) : Prop where
  /-- The family has positive length. -/
  length : 0 < S
  /-- The window is not empty. -/
  window : t₁ < t₂
  /-- The direction of the ray on the window. -/
  norm_dir : ‖e‖ = 1
  /-- The transverse direction. -/
  norm_band : ‖m‖ = 1
  /-- The two are orthogonal. -/
  orth : ⟪m, e⟫ = 0
  /-- The family is continuous. -/
  cont : ContinuousOn cf (Ico 0 S)
  /-- The family starts at the given ray. -/
  zero : cf 0 = y
  /-- The members are rays. -/
  ray : ∀ s ∈ Ico 0 S, cf s ∈ rays v L
  /-- The end ray is a line on the window. -/
  line : ∀ t ∈ Icc t₁ t₂, y t = y t₁ + (t - t₁) • e
  /-- The members are translates on the window. -/
  translate : ∀ s ∈ Ico 0 S, ∀ t ∈ Icc t₁ t₂,
    cf s t = y t + s • m ∧ cf s t ∈ tetrahedronInterior v
  /-- At every interior time of the end ray the near members are translates. -/
  everywhere : ∀ t₀ : ℝ, y t₀ ∈ tetrahedronInterior v →
    ∃ (N D : Point) (τ δ : ℝ), ‖N‖ = 1 ∧ ‖D‖ = 1 ∧ ⟪N, D⟫ = 0 ∧ 0 < τ ∧ 0 < δ ∧
      (∀ t ∈ Icc (t₀ - τ) (t₀ + τ), y t = y t₀ + (t - t₀) • D) ∧
      ∀ s ∈ Ico 0 S, s ≤ δ → ∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
        cf s t = y t + s • N ∧ cf s t ∈ tetrahedronInterior v
  /-- At time zero the end ray is on an edge. -/
  edge : ∃ i j : Fin 4, i ≠ j ∧ bary v i (y 0) = 0 ∧ bary v j (y 0) = 0
  /-- Near the edge the end ray is made of two segments, and on each of them the near members are
  translates of it, in a transverse direction of that segment. -/
  corner : ∃ (p g : Point) (r ε : ℝ), ‖p‖ = 1 ∧ ‖g‖ = 1 ∧ ⟪g, p⟫ = 0 ∧ 0 < r ∧ 0 < ε ∧
    (∀ u, |u| ≤ r → u ≠ 0 → y u ∈ tetrahedronInterior v) ∧
    (∀ u ∈ Icc (-r) 0, y u = y 0 + u • p) ∧ (∀ u ∈ Icc 0 r, y u = y 0 + u • e) ∧
    (∀ s ∈ Ico 0 S, ∀ u ∈ Ico (-r) 0, s < ε * -u → cf s u = y u + s • g) ∧
    (∀ s ∈ Ico 0 S, ∀ u ∈ Ioc 0 r, s < ε * u → cf s u = y u + s • m)
  /-- All near rays are members. -/
  fill : ∀ S₁ ∈ Ioc 0 S, ∀ᶠ z in 𝓝 y, z ∈ rays v L →
    ∃ s ∈ Ico 0 S₁, z ∈ range (timeShift (cf s))

/-- **The straight family at the ray of an optical row.** -/
theorem MirrorTriangle.exists_endStraight {i j k l : Face} {A B P Q : Point} {κ : ℝ} {y : Path}
    (T : MirrorTriangle v i j k l A B P Q κ L) (hopt : OpticalAngle v i j A B)
    (hy : y ∈ rays v L) (hvis : OrderedVisits y L (A, P, Q)) :
    ∃ (a S : ℝ) (cf : ℝ → Path) (m e : Point) (t₁ t₂ : ℝ),
      EndStraight v L (timeShift y a) cf S m e t₁ t₂ := by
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
  set z := timeShift y a with hz
  set p := (dist D.foot Q)⁻¹ • (D.foot - Q) with hp
  set q := (dist D.foot P)⁻¹ • (P - D.foot) with hq
  set d := dist D.foot P with hdd
  have hv := T.independent
  have hk := grad_ne_zero hv k
  have hl := grad_ne_zero hv l
  have unit (x : Point) (h : ⟪x, x⟫ = 1) : ‖x‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have np : ‖p‖ = 1 := unit p F.norm_p
  have nq : ‖q‖ = 1 := unit q F.norm_q
  have ng : ‖g‖ = 1 := unit g F.norm_g
  have inner2 (x x' : Point) : ⟪reflectDir v l (reflectDir v k x), reflectDir v l
      (reflectDir v k x')⟫ = ⟪x, x'⟫ := by rw [inner_reflectDir hl, inner_reflectDir hk]
  have ng' : ‖g'‖ = 1 := by
    refine unit g' ?_
    rw [← inner2, F.return_g, F.norm_g]
  have gp : ⟪g, p⟫ = 0 := by rw [real_inner_comm, F.orth]
  have gq : ⟪g', q⟫ = 0 := by rw [← inner2, F.return_g, F.return_q, real_inner_comm, F.orth]
  have δ0 := E.δ_pos
  have d0 : 0 < d := R.d_pos
  have zero0 : (0 : ℝ) ∈ Ico 0 S := ⟨le_rfl, E.S_pos⟩
  have zper := PeriodicRay.periodic R.ray
  -- the window at the first mirror
  set t₀ := (δ / 2 + d) / 2 with ht₀
  have t0a : δ / 2 < t₀ := by linarith
  have t0d : t₀ < d := by linarith
  have line0 (t : ℝ) (ht : t ∈ Icc 0 d) : z t = D.foot + t • q := R.depart t ht
  have int0 : z t₀ ∈ tetrahedronInterior v := by
    have tI : t₀ ∈ Ioo 0 (dist D.foot P + dist P Q) :=
      ⟨by linarith, t0d.trans R.d_lt⟩
    obtain ⟨g₁, g₂, g₃⟩ := R.first t₀ tI
    have gk : 0 < bary v k (z t₀) := by
      rw [line0 t₀ ⟨by linarith, t0d.le⟩, bary_along]
      have h1 := R.hit_k
      rw [bary_along] at h1
      have h3 := R.foot_k
      change bary v k D.foot + d * ⟪grad v k, q⟫ = 0 at h1
      have h4 : ⟪grad v k, q⟫ < 0 := by
        by_contra! h5
        linarith [mul_nonneg d0.le h5]
      have h5 : (d - t₀) * ⟪grad v k, q⟫ < 0 := mul_neg_of_pos_of_neg (by linarith) h4
      linarith
    refine (mem_tetrahedronInterior_iff_bary hv _).mpr fun n => ?_
    rcases T.cover n with rfl | rfl | rfl | rfl
    exacts [g₁, g₂, gk, g₃]
  obtain ⟨ρ₀, ρ0, ball⟩ := Metric.isOpen_iff.mp (tetrahedronInterior v).isOpen _ int0
  set w := min (min (ρ₀ / 3) (t₀ - δ / 2)) (min (d - t₀) (ρ₀ / 3)) / 2 with hw
  have w0 : 0 < w := half_pos (lt_min (lt_min (by positivity) (by linarith))
    (lt_min (by linarith) (by positivity)))
  have w1 : w < ρ₀ / 3 := by
    have := (min_le_left (min (ρ₀ / 3) (t₀ - δ / 2)) (min (d - t₀) (ρ₀ / 3))).trans
      (min_le_left _ _)
    linarith
  have w2 : w < t₀ - δ / 2 := by
    have := (min_le_left (min (ρ₀ / 3) (t₀ - δ / 2)) (min (d - t₀) (ρ₀ / 3))).trans
      (min_le_right _ _)
    linarith
  have w3 : w < d - t₀ := by
    have := (min_le_right (min (ρ₀ / 3) (t₀ - δ / 2)) (min (d - t₀) (ρ₀ / 3))).trans
      (min_le_left _ _)
    linarith
  set S' := min S w with hS'
  have S0 : 0 < S' := lt_min E.S_pos w0
  have sub : Ico 0 S' ⊆ Ico 0 S := Ico_subset_Ico_right (min_le_left _ _)
  have window (s : ℝ) (hs : s ∈ Ico 0 S') (t : ℝ) (ht : t ∈ Icc (t₀ - w) (t₀ + w)) :
      cf s t = z t + s • g' ∧ cf s t ∈ tetrahedronInterior v := by
    have zt : z t = D.foot + t • q := line0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have z0 : z t₀ = D.foot + t₀ • q := line0 t₀ ⟨by linarith, t0d.le⟩
    have close : z t + s • g' ∈ Metric.ball (z t₀) ρ₀ := by
      rw [mem_ball, dist_eq_norm, zt, z0,
        show D.foot + t • q + s • g' - (D.foot + t₀ • q) = (t - t₀) • q + s • g' by module]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul (t - t₀) q, norm_smul s g', nq, ng', mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hs.1]
      have h1 : |t - t₀| ≤ w := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 := hs.2.le.trans (min_le_right S w)
      linarith
    have int := ball close
    have pos := (mem_tetrahedronInterior_iff_bary hv _).mp int
    have value : cf s t = z t + s • g' := by
      have h1 := E.at_first s (sub hs) t ⟨by linarith [ht.1], by
        linarith [ht.2, hb.1, E.η_pos]⟩
      have e : D.foot + s • g' + t • q = z t + s • g' := by rw [zt]; module
      rw [h1, mirrorPiece, e, planeFold_of_nonneg (pos k).le]
    exact ⟨value, value ▸ int⟩
  have everywhere (t : ℝ) (int : z t ∈ tetrahedronInterior v) :
      ∃ (N D' : Point) (τ δ' : ℝ), ‖N‖ = 1 ∧ ‖D'‖ = 1 ∧ ⟪N, D'⟫ = 0 ∧ 0 < τ ∧ 0 < δ' ∧
        (∀ u ∈ Icc (t - τ) (t + τ), z u = z t + (u - t) • D') ∧
        ∀ s ∈ Ico 0 S', s ≤ δ' → ∀ u ∈ Icc (t - τ) (t + τ),
          cf s u = z u + s • N ∧ cf s u ∈ tetrahedronInterior v := by
    -- it suffices to find the germ in the two variables
    suffices germ : ∃ (N D' : Point), ‖N‖ = 1 ∧ ‖D'‖ = 1 ∧ ⟪N, D'⟫ = 0 ∧ ∃ η' > 0,
        ∀ s ∈ Ico 0 S', s < η' → ∀ u, |u - t| < η' →
          cf s u = z t + (u - t) • D' + s • N ∧ cf s u ∈ tetrahedronInterior v by
      obtain ⟨N, D', hN, hD, hND, η', η0, key⟩ := germ
      have at0 (u : ℝ) (hu : |u - t| < η') : z u = z t + (u - t) • D' := by
        have h1 := (key 0 ⟨le_rfl, S0⟩ η0 u hu).1
        rwa [E.zero, zero_smul, add_zero] at h1
      have inI (u : ℝ) (hu : u ∈ Icc (t - η' / 2) (t + η' / 2)) : |u - t| < η' := by
        rw [abs_lt]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      refine ⟨N, D', η' / 2, η' / 2, hN, hD, hND, half_pos η0, half_pos η0,
        fun u hu => at0 u (inI u hu), fun s hs hsle u hu => ?_⟩
      have h1 := key s hs (hsle.trans_lt (half_lt_self η0)) u (inI u hu)
      exact ⟨by rw [h1.1, at0 u (inI u hu)], h1.2⟩
    obtain ⟨n, hn⟩ := exists_window E.δ_pos E.η_pos E.left E.right t
    set r := t - n • L with hr
    have zr : z t = z r := (zper.sub_zsmul_eq n).symm
    have cfr (s : ℝ) (hs : s ∈ Ico 0 S') (u : ℝ) : cf s u = cf s (u - n • L) :=
      ((PeriodicRay.periodic (E.ray s (sub hs))).sub_zsmul_eq n).symm
    have shift (u : ℝ) : u - n • L - r = u - t := by rw [hr]; ring
    have zcf : z r = cf 0 r := by rw [E.zero]
    have mirror (face : Face) (I : Set ℝ) (hI : IsOpen I) (hrI : r ∈ I) (base u' w' : Point)
        (hu' : ‖u'‖ = 1) (hw' : ‖w'‖ = 1) (ho : ⟪w', u'⟫ = 0)
        (formula : ∀ s ∈ Ico 0 S', ∀ u ∈ I, cf s u = planeFold v face (base + s • w' + u • u')) :
        ∃ (N D' : Point), ‖N‖ = 1 ∧ ‖D'‖ = 1 ∧ ⟪N, D'⟫ = 0 ∧ ∃ η' > 0,
          ∀ s ∈ Ico 0 S', s < η' → ∀ u, |u - t| < η' →
            cf s u = z t + (u - t) • D' + s • N ∧ cf s u ∈ tetrahedronInterior v := by
      have value : z r = planeFold v face (base + r • u') := by
        rw [zcf, formula 0 ⟨le_rfl, S0⟩ r hrI, zero_smul, add_zero]
      obtain ⟨N, D', hN, hD, hND, η₁, η1, germ⟩ := planeFold_germ hv face (a := base + r • u')
        hu' hw' ho (by rw [← value, ← zr]; exact int)
      obtain ⟨η₂, η2, hsub⟩ := Metric.isOpen_iff.mp hI r hrI
      refine ⟨N, D', hN, hD, hND, min η₁ η₂, lt_min η1 η2, fun s hs hsη u hu => ?_⟩
      have uI : u - n • L ∈ I := hsub (by
        rw [mem_ball, Real.dist_eq, shift]
        exact hu.trans_le (min_le_right _ _))
      have h1 := germ s (u - t) (by
          rw [abs_of_nonneg hs.1]
          exact hsη.trans_le (min_le_left _ _)) (hu.trans_le (min_le_left _ _))
      have e : base + r • u' + s • w' + (u - t) • u' = base + s • w' + (u - n • L) • u' := by
        rw [← shift u]
        module
      rw [e, ← formula s hs _ uI, ← cfr s hs, ← value, ← zr] at h1
      exact h1
    rcases hn with hn | hn | hn
    · -- the passage around the edge
      have r0 : r ≠ 0 := fun h0 => by
        have h1 := (mem_tetrahedronInterior_iff_bary hv _).mp int i
        have h2 : z 0 = D.foot := by
          rw [line0 0 ⟨le_rfl, d0.le⟩, zero_smul, add_zero]
        rw [zr, h0, h2, T.A_i] at h1
        exact lt_irrefl _ h1
      obtain ⟨ε, ε0, before, after⟩ := F.exists_cone
      have side (base u' w' : Point) (hu' : ‖u'‖ = 1) (hw' : ‖w'‖ = 1) (ho : ⟪w', u'⟫ = 0)
          (formula : ∀ s ∈ Ico 0 S', ∀ u, |u - r| < |r| / 2 → s < ε * (|r| / 2) →
            u ∈ Ioo (-(2 * δ)) (2 * δ) → cf s u = base + s • w' + u • u') :
          ∃ (N D' : Point), ‖N‖ = 1 ∧ ‖D'‖ = 1 ∧ ⟪N, D'⟫ = 0 ∧ ∃ η' > 0,
            ∀ s ∈ Ico 0 S', s < η' → ∀ u, |u - t| < η' →
              cf s u = z t + (u - t) • D' + s • N ∧ cf s u ∈ tetrahedronInterior v := by
        have r2 : 0 < |r| / 2 := half_pos (abs_pos.mpr r0)
        obtain ⟨η₂, η2, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo r hn
        have value : z r = base + r • u' := by
          rw [zcf, formula 0 ⟨le_rfl, S0⟩ r (by rwa [sub_self, abs_zero])
            (mul_pos ε0 r2) hn, zero_smul, add_zero]
        obtain ⟨η₃, η3, inside⟩ := Metric.isOpen_iff.mp (tetrahedronInterior v).isOpen
          (z r) (zr ▸ int)
        set η' := min (min (|r| / 2) (ε * (|r| / 2))) (min η₂ (η₃ / 3)) with hη'
        have η0 : 0 < η' := lt_min (lt_min r2 (mul_pos ε0 r2)) (lt_min η2 (by positivity))
        refine ⟨w', u', hw', hu', ho, η', η0, fun s hs hsη u hu => ?_⟩
        have le1 : η' ≤ |r| / 2 := (min_le_left _ _).trans (min_le_left _ _)
        have le2 : η' ≤ ε * (|r| / 2) := (min_le_left _ _).trans (min_le_right _ _)
        have le3 : η' ≤ η₂ := (min_le_right _ _).trans (min_le_left _ _)
        have le4 : η' ≤ η₃ / 3 := (min_le_right _ _).trans (min_le_right _ _)
        have near : |u - n • L - r| < η' := by rwa [shift]
        have val : cf s u = z t + (u - t) • u' + s • w' := by
          rw [cfr s hs, formula s hs _ (near.trans_le le1) (hsη.trans_le le2)
            (hsub (by rw [mem_ball, Real.dist_eq]; exact near.trans_le le3)), zr, value,
            ← shift u]
          module
        refine ⟨val, inside ?_⟩
        rw [mem_ball, val, dist_eq_norm, ← zr, add_assoc, add_sub_cancel_left]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_smul, norm_smul, hu', hw', mul_one, mul_one, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hs.1]
        linarith
      rcases r0.lt_or_gt with neg | pos
      · refine side D.foot p g np ng gp fun s hs u hu hsε huI => ?_
        have ur : u < -(|r| / 2) := by
          rw [abs_of_neg neg] at hu ⊢
          have := (abs_lt.mp hu).2
          linarith
        have u0 : u < 0 := by
          have := abs_nonneg r
          linarith
        rw [E.at_edge s (sub hs) u huI]
        refine H.edgePiece_before (Ioo_subset_Icc_self (before s u u0 ?_))
        rw [abs_of_nonneg hs.1]
        exact hsε.trans_le (mul_le_mul_of_nonneg_left (by linarith) ε0.le)
      · refine side D.foot q g' nq ng' gq fun s hs u hu hsε huI => ?_
        have ur : |r| / 2 < u := by
          rw [abs_of_pos pos] at hu ⊢
          have := (abs_lt.mp hu).1
          linarith
        have u0 : 0 < u := by
          have := abs_nonneg r
          linarith
        rw [E.at_edge s (sub hs) u huI]
        refine F.edgePiece_after H (Ioo_subset_Icc_self (after s u u0 ?_))
        rw [abs_of_nonneg hs.1]
        exact hsε.trans_le (mul_le_mul_of_nonneg_left ur.le ε0.le)
    · exact mirror k _ isOpen_Ioo hn D.foot q g' nq ng' gq fun s hs u hu =>
        E.at_first s (sub hs) u hu
    · refine mirror l _ isOpen_Ioo hn (D.foot - L • p) p g np ng gp fun s hs u hu => ?_
      rw [E.at_second s (sub hs) u hu, mirrorPiece]
      congr 1
      module
  have foot : z 0 = D.foot := by rw [line0 0 ⟨le_rfl, d0.le⟩, zero_smul, add_zero]
  have corner : ∃ (p' g₀ : Point) (r ε : ℝ), ‖p'‖ = 1 ∧ ‖g₀‖ = 1 ∧ ⟪g₀, p'⟫ = 0 ∧ 0 < r ∧
      0 < ε ∧ (∀ u, |u| ≤ r → u ≠ 0 → z u ∈ tetrahedronInterior v) ∧
      (∀ u ∈ Icc (-r) 0, z u = z 0 + u • p') ∧ (∀ u ∈ Icc 0 r, z u = z 0 + u • q) ∧
      (∀ s ∈ Ico 0 S', ∀ u ∈ Ico (-r) 0, s < ε * -u → cf s u = z u + s • g₀) ∧
      (∀ s ∈ Ico 0 S', ∀ u ∈ Ioc 0 r, s < ε * u → cf s u = z u + s • g') := by
    obtain ⟨ε, ε0, before, after⟩ := F.exists_cone
    have cl := R.c_lt
    have dc := R.d_lt
    set r := min (min (d / 2) ((L - (d + dist P Q)) / 2)) δ with hr
    have r0 : 0 < r := lt_min (lt_min (half_pos d0) (half_pos (by linarith))) δ0
    have rd : r ≤ d / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have rc : r ≤ (L - (d + dist P Q)) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have rδ : r ≤ δ := min_le_right _ _
    have arrive (u : ℝ) (hu : u ∈ Icc (-r) 0) : z u = D.foot + u • p :=
      R.arrive u ⟨by linarith [hu.1], hu.2⟩
    have depart (u : ℝ) (hu : u ∈ Icc 0 r) : z u = D.foot + u • q :=
      line0 u ⟨hu.1, by linarith [hu.2]⟩
    have inner (u : ℝ) (hu : |u| ≤ r) (u0 : u ≠ 0) : z u ∈ tetrahedronInterior v := by
      have hu' := abs_le.mp hu
      refine (mem_tetrahedronInterior_iff_bary hv _).mpr fun n => ?_
      rcases u0.lt_or_gt with neg | pos
      · have gl : 0 < bary v l (z u) := by
          rw [arrive u ⟨hu'.1, neg.le⟩, bary_along]
          have h1 := R.hit_l
          rw [bary_along] at h1
          have h3 := R.foot_l
          change bary v l D.foot + (d + dist P Q - L) * ⟪grad v l, p⟫ = 0 at h1
          have h4 : 0 < ⟪grad v l, p⟫ := by
            by_contra! h5
            have h6 : 0 ≤ (d + dist P Q - L) * ⟪grad v l, p⟫ :=
              mul_nonneg_of_nonpos_of_nonpos (by linarith) h5
            linarith
          have h5 : 0 < (u - (d + dist P Q - L)) * ⟪grad v l, p⟫ :=
            mul_pos (by linarith) h4
          linarith
        have tI : u + L ∈ Ioo d L := ⟨by linarith, by linarith⟩
        obtain ⟨g₁, g₂, g₃⟩ := R.second _ tI
        rw [zper u] at g₁ g₂ g₃
        rcases T.cover n with rfl | rfl | rfl | rfl
        exacts [g₁, g₂, g₃, gl]
      · have gk : 0 < bary v k (z u) := by
          rw [depart u ⟨pos.le, hu'.2⟩, bary_along]
          have h1 := R.hit_k
          rw [bary_along] at h1
          have h3 := R.foot_k
          change bary v k D.foot + d * ⟪grad v k, q⟫ = 0 at h1
          have h4 : ⟪grad v k, q⟫ < 0 := by
            by_contra! h5
            linarith [mul_nonneg d0.le h5]
          have h5 : (d - u) * ⟪grad v k, q⟫ < 0 := mul_neg_of_pos_of_neg (by linarith) h4
          linarith
        have tI : u ∈ Ioo 0 (d + dist P Q) := ⟨pos, by linarith⟩
        obtain ⟨g₁, g₂, g₃⟩ := R.first u tI
        rcases T.cover n with rfl | rfl | rfl | rfl
        exacts [g₁, g₂, gk, g₃]
    refine ⟨p, g, r, ε, np, ng, gp, r0, ε0, inner, fun u hu => by rw [foot, arrive u hu],
      fun u hu => by rw [foot, depart u hu], fun s hs u hu hsε => ?_, fun s hs u hu hsε => ?_⟩
    · have uI : u ∈ Ioo (-(2 * δ)) (2 * δ) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [E.at_edge s (sub hs) u uI, arrive u ⟨hu.1, hu.2.le⟩,
        H.edgePiece_before (Ioo_subset_Icc_self (before s u hu.2 (by
          rw [abs_of_nonneg hs.1]
          exact hsε)))]
      module
    · have uI : u ∈ Ioo (-(2 * δ)) (2 * δ) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [E.at_edge s (sub hs) u uI, depart u ⟨hu.1.le, hu.2⟩,
        F.edgePiece_after H (Ioo_subset_Icc_self (after s u hu.1 (by
          rw [abs_of_nonneg hs.1]
          exact hsε)))]
      module
  refine ⟨a, S', cf, g', q, t₀ - w, t₀ + w,
    { length := S0
      window := by linarith
      norm_dir := nq
      norm_band := ng'
      orth := gq
      cont := (E.continuousOn F).mono sub
      zero := E.zero
      ray := fun s hs => E.ray s (sub hs)
      line := fun t ht => ?_
      translate := window
      everywhere := everywhere
      edge := ⟨i, j, T.ne_ij, by rw [foot]; exact T.A_i, by rw [foot]; exact T.A_j⟩
      corner := corner
      fill := fun S₁ hS₁ => E.eventually_member F H T (fun n => by rw [hν]; exact T.active n)
        R hvis' hb hd hc hoff S₁ ⟨hS₁.1, hS₁.2.trans (min_le_left _ _)⟩ }⟩
  rw [← hz, line0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    line0 (t₀ - w) ⟨by linarith, by linarith⟩]
  module

end HearingTetrahedra.Wave.OrbitCover
