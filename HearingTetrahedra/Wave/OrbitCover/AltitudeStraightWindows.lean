import HearingTetrahedra.Wave.OrbitCover.AltitudeStraightBand
import HearingTetrahedra.Wave.OrbitCover.AltitudeCensus
import HearingTetrahedra.Wave.RowEvaluation.OpticalRowStatements
import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover

/-!
# The straight windows before the ends of an altitude band

Altitude band. At a tied end the end member runs into the edge through the foot of the altitude,
and at the apex end into the vertex, both at the folded time of the altitude. Shortly before
this time the members near the end are translates of the end member along the normal of the band
and lie in the interior. This is the form `IncomingWindow` of the straight windows.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive
open ProductEndpoint
open HearingTetrahedra.Wave.RowEvaluation
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

open ProductChart

variable {v : Fin 4 → Point} {A : MinimumAltitudeChart v} {G : ProductGeometry A.vertices}

/-- The straight windows at an end with parameter `p₀`, from the description of the members near
`p₀` shortly before the folded time of the altitude. Here `c` is the displacement of a member per
unit of the parameter, `f` the velocity of the end member and `σ` the side of the band. -/
theorem incomingWindow_altitude (hv : AffineIndependent ℝ v) {lo width p₀ σ : ℝ} {b : Bool}
    (hw : 0 ≤ width) (hσ : |σ| = 1)
    (hpar : ∀ s ∈ Icc 0 width, lo + s * A.scale / ‖drift G‖ =
      p₀ + σ * (|s - endParam width b| * A.scale / ‖drift G‖))
    {c f : Point} (hc : ‖c‖ = ‖drift G‖) (hf : ‖f‖ = 1) (hcf : ⟪c, f⟫ = 0)
    (line : ∀ u ∈ Icc (3 / 4 : ℝ) 1, path G p₀ u = path G p₀ 1 + (u - 1) • f)
    (near : ∀ η r u : ℝ, 0 < η → η ≤ 1 / 8 → 0 ≤ σ * (r - p₀) → σ * (r - p₀) ≤ η / 2 →
      u ∈ Icc (1 - 2 * η) (1 - η) →
        path G r u = path G p₀ u + (r - p₀) • c ∧ ∀ m, 0 < bary A.vertices m (path G r u))
    (edge : ∃ i j : Fin 4, i ≠ j ∧ bary A.vertices i (path G p₀ 1) = 0 ∧
      bary A.vertices j (path G p₀ 1) = 0) :
    ∃ (n : Point) (tA ξ₀ : ℝ), IncomingWindow v
      (fun s => altitudePath A G (lo + s * A.scale / ‖drift G‖)) width b 0 n tA ξ₀ := by
  have hcs := A.scale_pos
  have hW : 0 < ‖drift G‖ := norm_pos_iff.mpr (drift_ne_zero G)
  have hE : endParam width b ∈ Icc 0 width := by
    cases b
    exacts [⟨le_rfl, hw⟩, ⟨hw, le_rfl⟩]
  have hp₀ : lo + endParam width b * A.scale / ‖drift G‖ = p₀ := by
    rw [hpar _ hE, sub_self, abs_zero, zero_mul, zero_div, mul_zero, add_zero]
  have val (p t : ℝ) : altitudePath A G p t = A.scale⁻¹ • path G p (A.scale * t) :=
    altitudePath_apply A G p t
  have fam (s t : ℝ) :
      directedFamily (fun s => altitudePath A G (lo + s * A.scale / ‖drift G‖)) 0 s t =
        A.scale⁻¹ • path G (lo + s * A.scale / ‖drift G‖) (A.scale * t) := val _ t
  have htA : A.scale * A.scale⁻¹ = 1 := mul_inv_cancel₀ hcs.ne'
  have bar (m : Fin 4) (y : Point) (h : y = A.scale⁻¹ • path G p₀ 1) :
      bary v m y = bary A.vertices (A.perm.symm m) (path G p₀ 1) := by
    have h3 := chart_bary A hv (A.perm.symm m) y
    rw [Equiv.apply_symm_apply] at h3
    rw [← h3, h, smul_smul, htA, one_smul]
  refine ⟨(σ / ‖drift G‖) • c, A.scale⁻¹, A.scale⁻¹ / 4,
    { pos := by positivity
      unit := ?_
      edge := ?_
      line := ⟨f, hf, by rw [real_inner_smul_left, hcf, mul_zero], fun t ht => ?_⟩
      window := fun ξ hξ => ?_ }⟩
  · rw [norm_smul, norm_div, Real.norm_eq_abs, hσ, Real.norm_of_nonneg hW.le, hc,
      one_div_mul_cancel hW.ne']
  · obtain ⟨i, j, hij, hi, hj⟩ := edge
    have hy : directedFamily (fun s => altitudePath A G (lo + s * A.scale / ‖drift G‖)) 0
        (endParam width b) A.scale⁻¹ = A.scale⁻¹ • path G p₀ 1 := by
      rw [fam, hp₀, htA]
    refine ⟨A.perm i, A.perm j, A.perm.injective.ne hij, ?_, ?_⟩
    · rw [bar _ _ hy, A.perm.symm_apply_apply, hi]
    · rw [bar _ _ hy, A.perm.symm_apply_apply, hj]
  · have h1 := mul_le_mul_of_nonneg_left ht.1 hcs.le
    have h2 := mul_le_mul_of_nonneg_left ht.2 hcs.le
    rw [mul_sub, ← mul_div_assoc, htA] at h1
    rw [htA] at h2
    have hu : A.scale * t ∈ Icc (3 / 4 : ℝ) 1 := ⟨by linarith, h2⟩
    have hcoef : A.scale⁻¹ * (A.scale * t - 1) = t - A.scale⁻¹ := by
      rw [mul_sub, inv_mul_cancel_left₀ hcs.ne', mul_one]
    rw [fam, fam, hp₀, htA, line _ hu, smul_add, smul_smul, hcoef]
  · have hη : A.scale * ξ ≤ 1 / 4 := by
      have h := mul_le_mul_of_nonneg_left hξ.2 hcs.le
      rwa [← mul_div_assoc, htA] at h
    have hη0 : 0 < A.scale * ξ := mul_pos hcs hξ.1
    refine ⟨ξ / 2, ‖drift G‖ * ξ / 4, half_pos hξ.1, by have := hξ.1; positivity,
      fun s hs hd t ht => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left ht.1 hcs.le
    have h2 := mul_le_mul_of_nonneg_left ht.2 hcs.le
    rw [mul_sub, htA] at h1
    rw [mul_add, mul_sub, htA, ← mul_div_assoc] at h2
    have hu : A.scale * t ∈ Icc (1 - 2 * (A.scale * ξ / 2)) (1 - A.scale * ξ / 2) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨d, hdd⟩ : ∃ d, d = |s - endParam width b| := ⟨_, rfl⟩
    rw [← hdd] at hd ⊢
    have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, mul_one]
    have hr : σ * (lo + s * A.scale / ‖drift G‖ - p₀) = d * A.scale / ‖drift G‖ := by
      rw [hpar s hs, ← hdd, add_sub_cancel_left, ← mul_assoc, hσσ, one_mul]
    have hd0 : 0 ≤ d := hdd ▸ abs_nonneg _
    have hsmall : d * A.scale / ‖drift G‖ ≤ A.scale * ξ / 2 / 2 := by
      refine (div_le_iff₀ hW).mpr ?_
      refine (mul_le_mul_of_nonneg_right hd hcs.le).trans_eq ?_
      ring
    obtain ⟨heq, hin⟩ := near (A.scale * ξ / 2) _ _ (half_pos hη0) (by linarith)
      (hr ▸ div_nonneg (mul_nonneg hd0 hcs.le) hW.le) (hr ▸ hsmall) hu
    have hdiff : lo + s * A.scale / ‖drift G‖ - p₀ = σ * (d * A.scale / ‖drift G‖) := by
      rw [hpar s hs, ← hdd, add_sub_cancel_left]
    have hcoef : A.scale⁻¹ * (σ * (d * A.scale / ‖drift G‖)) = d * (σ / ‖drift G‖) := by
      field_simp
    refine ⟨?_, (ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv _).mpr fun m => ?_⟩
    · rw [fam, fam, hp₀, heq, smul_add, hdiff, smul_smul, hcoef, mul_smul]
    · have h3 := chart_bary A hv (A.perm.symm m)
        (directedFamily (fun s => altitudePath A G (lo + s * A.scale / ‖drift G‖)) 0 s t)
      rw [Equiv.apply_symm_apply] at h3
      rw [← h3, fam, smul_smul, htA, one_smul]
      exact hin _

/-- A side coordinate is the planar height over the corresponding side. -/
private theorem bary_succ {w : Fin 4 → Point} (l : Fin 3) (p : Point) :
    bary w l.succ (w 0 + p) = ⟪p, altitudeNormals w l⟫ := by
  rw [bary, if_neg (Fin.succ_ne_zero l), zero_add, add_sub_cancel_left, real_inner_comm]
  rfl

/-- **The straight windows before the vertex** at the apex end of an altitude band. -/
theorem incomingWindow_apex (hv : AffineIndependent ℝ v) {lo width : ℝ} {b : Bool}
    (hw : 0 ≤ width)
    (hpar : ∀ s ∈ Icc 0 width, lo + s * A.scale / ‖drift G‖ =
      0 + 1 * (|s - endParam width b| * A.scale / ‖drift G‖)) :
    ∃ (n : Point) (tA ξ₀ : ℝ), IncomingWindow v
      (fun s => altitudePath A G (lo + s * A.scale / ‖drift G‖)) width b 0 n tA ξ₀ := by
  have hn : ‖altitudeBaseNormal A.vertices‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, inner_base_base G, Real.sqrt_one]
  have first (r u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hr : |r| ≤ 1 - u) := path_first G hu hr
  have at0 (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      path G 0 u = A.vertices 0 + (1 - u) • altitudeBaseNormal A.vertices := by
    rw [first 0 u hu (by rw [abs_zero]; linarith [hu.2])]
    module
  have at1 : path G 0 1 = A.vertices 0 := by
    rw [at0 1 ⟨zero_le_one, le_rfl⟩, sub_self, zero_smul, add_zero]
  refine incomingWindow_altitude hv hw abs_one hpar (c := drift G)
    (f := -altitudeBaseNormal A.vertices) rfl (by rw [norm_neg, hn])
    (by rw [inner_neg_right, inner_drift_base, neg_zero]) (fun u hu => ?_)
    (fun η r u h0 h8 hr0 hr1 hu => ?_) ?_
  · rw [at1, at0 u ⟨by linarith [hu.1], hu.2⟩]
    module
  · rw [one_mul, sub_zero] at hr0 hr1
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hr : |r| < 1 - u := by
      rw [abs_of_nonneg hr0]
      linarith [hu.2]
    refine ⟨?_, first_inside G (by linarith [hu.1]) (by linarith [hu.2]) hr⟩
    rw [first r u hu' hr.le, at0 u hu', sub_zero]
    module
  · have h (l : Fin 3) : bary A.vertices l.succ (path G 0 1) = 0 := by
      rw [at1, ← add_zero (A.vertices 0), bary_succ, inner_zero_left]
    exact ⟨(0 : Fin 3).succ, (1 : Fin 3).succ, by decide, h 0, h 1⟩

/-- **The straight windows before the edge** at an end where the second planar normal is tied. -/
theorem incomingWindow_tie_pos (hv : AffineIndependent ℝ v) (hk : sqK G = 2 * pairing G)
    {lo width : ℝ} {b : Bool} (hw : 0 ≤ width)
    (hpar : ∀ s ∈ Icc 0 width, lo + s * A.scale / ‖drift G‖ =
      1 + -1 * (|s - endParam width b| * A.scale / ‖drift G‖)) :
    ∃ (n : Point) (tA ξ₀ : ℝ), IncomingWindow v
      (fun s => altitudePath A G (lo + s * A.scale / ‖drift G‖)) width b 0 n tA ξ₀ := by
  have hkk : ⟪altitudeNormals A.vertices G.k, altitudeNormals A.vertices G.k⟫ = sqK G := inner_kk G
  have hkn : ⟪altitudeNormals A.vertices G.k, altitudeBaseNormal A.vertices⟫ =
      sqK G - pairing G := by rw [real_inner_comm, inner_nk]
  have hf : ‖altitudeBaseNormal A.vertices - altitudeNormals A.vertices G.k‖ = 1 := by
    have h : ⟪altitudeBaseNormal A.vertices - altitudeNormals A.vertices G.k,
        altitudeBaseNormal A.vertices - altitudeNormals A.vertices G.k⟫ = 1 := by
      simp only [inner_sub_left, inner_sub_right, inner_base_base G, inner_nk, hkn, hkk, hk]
      ring
    rw [norm_eq_sqrt_real_inner, h, Real.sqrt_one]
  have form (r u : ℝ) (hu : u ∈ Icc (3 / 4 : ℝ) 1) (hr : 3 / 4 ≤ r) :=
    path_second_pos G (r := r) (u := u) ⟨by linarith [hu.1], hu.2⟩ (by linarith)
      (by linarith [hu.1])
  have at1 : path G 1 1 = A.vertices 0 + (drift G + altitudeNormals A.vertices G.k) := by
    rw [form 1 1 ⟨by norm_num, le_rfl⟩ (by norm_num), sub_self, zero_smul, zero_add, one_smul]
  refine incomingWindow_altitude hv hw (by rw [abs_neg, abs_one]) hpar
    (c := drift G + altitudeNormals A.vertices G.k)
    (f := -(altitudeBaseNormal A.vertices - altitudeNormals A.vertices G.k))
    (norm_drift_add G hk) (by rw [norm_neg, hf]) ?_ (fun u hu => ?_)
    (fun η r u h0 h8 hr0 hr1 hu => ?_) ?_
  · simp only [inner_neg_right, inner_add_left, inner_sub_right, inner_drift_base, inner_drift_k,
      hkn, hkk]
    ring
  · rw [at1, form 1 u hu (by norm_num)]
    module
  · have hu' : u ∈ Icc (3 / 4 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hr : r ∈ Icc (3 / 4 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨?_, second_inside_pos G hk hu'.1 (by linarith [hu.2])
      ⟨by linarith [hr.1], hr.2⟩⟩
    rw [form r u hu' hr.1, form 1 u hu' (by norm_num)]
    module
  · refine ⟨G.i.succ, G.j.succ, fun h => G.hij (Fin.succ_injective _ h), ?_, ?_⟩
    · have ha : ⟪altitudeNormals A.vertices G.k, G.axis⟫ = 0 := by
        rw [real_inner_comm, G.orthogonal_k]
      rw [at1, bary_succ, G.axial_normal, real_inner_smul_right, inner_add_left, inner_drift_a,
        ha, add_zero, mul_zero]
    · rw [at1, bary_succ, inner_add_left, inner_drift_j, inner_kj]
      ring

/-- **The straight windows before the edge** at an end where the first planar normal is tied. -/
theorem incomingWindow_tie_neg (hv : AffineIndependent ℝ v) (hj : sqJ G = 2 * pairing G)
    {lo width : ℝ} {b : Bool} (hw : 0 ≤ width)
    (hpar : ∀ s ∈ Icc 0 width, lo + s * A.scale / ‖drift G‖ =
      -1 + 1 * (|s - endParam width b| * A.scale / ‖drift G‖)) :
    ∃ (n : Point) (tA ξ₀ : ℝ), IncomingWindow v
      (fun s => altitudePath A G (lo + s * A.scale / ‖drift G‖)) width b 0 n tA ξ₀ := by
  have hjj : ⟪altitudeNormals A.vertices G.j, altitudeNormals A.vertices G.j⟫ = sqJ G := inner_jj G
  have hjn : ⟪altitudeNormals A.vertices G.j, altitudeBaseNormal A.vertices⟫ =
      sqJ G - pairing G := by rw [real_inner_comm, inner_nj]
  have hf : ‖altitudeBaseNormal A.vertices - altitudeNormals A.vertices G.j‖ = 1 := by
    have h : ⟪altitudeBaseNormal A.vertices - altitudeNormals A.vertices G.j,
        altitudeBaseNormal A.vertices - altitudeNormals A.vertices G.j⟫ = 1 := by
      simp only [inner_sub_left, inner_sub_right, inner_base_base G, inner_nj, hjn, hjj, hj]
      ring
    rw [norm_eq_sqrt_real_inner, h, Real.sqrt_one]
  have form (r u : ℝ) (hu : u ∈ Icc (3 / 4 : ℝ) 1) (hr : r ≤ -(3 / 4)) :=
    path_second_neg G (r := r) (u := u) ⟨by linarith [hu.1], hu.2⟩ (by linarith)
      (by linarith [hu.1])
  have at1 : path G (-1) 1 = A.vertices 0 + -(drift G - altitudeNormals A.vertices G.j) := by
    rw [form (-1) 1 ⟨by norm_num, le_rfl⟩ (by norm_num), sub_self, zero_smul, zero_add,
      neg_one_smul]
  refine incomingWindow_altitude hv hw abs_one hpar
    (c := drift G - altitudeNormals A.vertices G.j)
    (f := -(altitudeBaseNormal A.vertices - altitudeNormals A.vertices G.j))
    (norm_drift_sub G hj) (by rw [norm_neg, hf]) ?_ (fun u hu => ?_)
    (fun η r u h0 h8 hr0 hr1 hu => ?_) ?_
  · simp only [inner_neg_right, inner_sub_left, inner_sub_right, inner_drift_base, inner_drift_j,
      hjn, hjj]
    ring
  · rw [at1, form (-1) u hu (by norm_num)]
    module
  · rw [one_mul] at hr0 hr1
    have hu' : u ∈ Icc (3 / 4 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hr : r ∈ Icc (-1 : ℝ) (-(3 / 4)) := ⟨by linarith, by linarith⟩
    refine ⟨?_, second_inside_neg G hj hu'.1 (by linarith [hu.2])
      ⟨hr.1, by linarith [hr.2]⟩⟩
    rw [form r u hu' hr.2, form (-1) u hu' (by norm_num)]
    module
  · refine ⟨G.i.succ, G.k.succ, fun h => G.hik (Fin.succ_injective _ h), ?_, ?_⟩
    · have ha : ⟪altitudeNormals A.vertices G.j, G.axis⟫ = 0 := by
        rw [real_inner_comm, G.orthogonal_j]
      rw [at1, bary_succ, G.axial_normal, real_inner_smul_right, inner_neg_left, inner_sub_left,
        inner_drift_a, ha, sub_zero, neg_zero, mul_zero]
    · rw [at1, bary_succ, inner_neg_left, inner_sub_left, inner_drift_k, inner_jk]
      ring

end HearingTetrahedra.Wave.OrbitCover
