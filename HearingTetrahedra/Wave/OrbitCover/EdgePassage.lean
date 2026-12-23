import HearingTetrahedra.Wave.OrbitCover.Observable
import HearingTetrahedra.Wave.OrbitCover.Passage
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Passage of a compressed ray near an edge that it does not meet

Near an open edge of opening `π / ν` a compressed ray that misses the edge has three constants
of motion: the momentum along the edge, the transverse energy and the square of the angular
momentum about the edge. The cosine of `ν` times the azimuth and its derivative rotate with the
angle by which the unfolded ray turns about the edge. No reflections are counted.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays
open scoped Topology RealInnerProductSpace ContDiff

namespace HearingTetrahedra.Wave.OrbitCover

/-- Orthonormal coordinates at an edge, on an open set of positions that does not meet the
edge and on which only the two faces through the edge are active. -/
structure EdgeWedge (v : Tet) (W : Set Point) where
  /-- A point on the edge. -/
  foot : Point
  /-- The first transverse direction, along one face. -/
  a : Point
  /-- The second transverse direction. -/
  b : Point
  /-- The direction of the edge. -/
  e : Point
  /-- The reciprocal opening. -/
  ν : ℝ
  /-- The opening is positive. -/
  ν_pos : 0 < ν
  /-- The set of positions is open. -/
  isOpen : IsOpen W
  /-- The three directions are orthonormal coordinates. -/
  norm_sq : ∀ ξ : Point, ‖ξ‖ ^ 2 = ⟪ξ, a⟫ ^ 2 + ⟪ξ, b⟫ ^ 2 + ⟪ξ, e⟫ ^ 2
  /-- The edge is parallel to the active faces. -/
  edge_tangent : ∀ x, Inside v x → x ∈ W → e ∈ tangent v x
  /-- The transverse position is parallel to the active faces. -/
  radial_tangent : ∀ x, Inside v x → x ∈ W → ⟪x - foot, a⟫ • a + ⟪x - foot, b⟫ • b ∈ tangent v x
  /-- The transverse position is not on the negative axis. -/
  slit : ∀ x, Inside v x → x ∈ W → (⟨⟪x - foot, a⟫, ⟪x - foot, b⟫⟩ : ℂ) ∈ Complex.slitPlane
  /-- On the active faces the azimuth is a multiple of the opening. -/
  wall : ∀ x, Inside v x → x ∈ W → (faces v x).Nonempty →
    Real.sin (ν * Complex.arg ⟨⟪x - foot, a⟫, ⟪x - foot, b⟫⟩) = 0

variable {v : Tet} {W : Set Point} {Γ : ℝ → Phase v} (D : EdgeWedge v W)

namespace EdgeWedge

/-- The transverse position. -/
def pos (x : Point) : ℂ := ⟨⟪x - D.foot, D.a⟫, ⟪x - D.foot, D.b⟫⟩

/-- The square of the distance to the edge. -/
def distSq (x : Point) : ℝ := ⟪x - D.foot, D.a⟫ ^ 2 + ⟪x - D.foot, D.b⟫ ^ 2

/-- The cosine of the scaled azimuth. -/
def cosine (x : Point) : ℝ := Real.cos (D.ν * (D.pos x).arg)

/-- The square of the distance to the edge as a function on phase space. -/
def fR (z : Ambient) : ℝ := D.distSq z.1.1

/-- The radial momentum times the distance. -/
def radial (z : Ambient) : ℝ :=
  ⟪z.1.1 - D.foot, D.a⟫ * ⟪z.2.1, D.a⟫ + ⟪z.1.1 - D.foot, D.b⟫ * ⟪z.2.1, D.b⟫

/-- The transverse energy. -/
def fN (z : Ambient) : ℝ := z.2.2 ^ 2 - ⟪z.2.1, D.e⟫ ^ 2

/-- The angular momentum about the edge. -/
def ang (z : Ambient) : ℝ :=
  ⟪z.1.1 - D.foot, D.a⟫ * ⟪z.2.1, D.b⟫ - ⟪z.1.1 - D.foot, D.b⟫ * ⟪z.2.1, D.a⟫

/-- The cosine of the scaled azimuth as a function on phase space. -/
def fC (z : Ambient) : ℝ := D.cosine z.1.1

/-- The sine of the scaled azimuth times the angular momentum. -/
def fS (z : Ambient) : ℝ := -(D.ν * Real.sin (D.ν * (D.pos z.1.1).arg) * D.ang z)

/-- The derivative of the cosine. -/
def fC' (z : Ambient) : ℝ := D.fS z / D.fR z

/-- The derivative of the sine term. -/
def fS' (z : Ambient) : ℝ :=
  -(D.ν ^ 2 * D.fC z * (D.fR z * D.fN z - D.radial z ^ 2) / D.fR z)

private theorem distSq_eq (x : Point) : D.distSq x = Complex.normSq (D.pos x) := by
  rw [Complex.normSq_apply, distSq, pos]
  ring

private theorem pos_ne_zero {x : Point} (hx : Inside v x) (hW : x ∈ W) : D.pos x ≠ 0 :=
  Complex.slitPlane_ne_zero (D.slit x hx hW)

private theorem distSq_pos {x : Point} (hx : Inside v x) (hW : x ∈ W) : 0 < D.distSq x := by
  rw [distSq_eq]
  exact Complex.normSq_pos.mpr (D.pos_ne_zero hx hW)

private theorem contDiff_pos : ContDiff ℝ ∞ D.pos := by
  have h1 : D.pos = fun x => (⟪x - D.foot, D.a⟫ : ℂ) + (⟪x - D.foot, D.b⟫ : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp [pos]
  rw [h1]
  have h2 (c : Point) : ContDiff ℝ ∞ fun x : Point => ((⟪x - D.foot, c⟫ : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)
  exact (h2 _).add ((h2 _).mul contDiff_const)

private theorem contDiff_first : ContDiff ℝ ∞ fun z : Ambient => z.1.1 :=
  contDiff_fst.comp contDiff_fst

private theorem contDiff_mom (c : Point) : ContDiff ℝ ∞ fun z : Ambient => ⟪z.2.1, c⟫ :=
  (contDiff_fst.comp contDiff_snd).inner ℝ contDiff_const

private theorem contDiff_coord (c : Point) :
    ContDiff ℝ ∞ fun z : Ambient => ⟪z.1.1 - D.foot, c⟫ :=
  (contDiff_first.sub contDiff_const).inner ℝ contDiff_const

private theorem contDiffAt_arg {z : Ambient} (hz : Inside v z.1.1) (hW : z.1.1 ∈ W) :
    ContDiffAt ℝ ∞ (fun z : Ambient => D.ν * (D.pos z.1.1).arg) z := by
  have h1 : ContDiffAt ℝ ∞ Complex.log (D.pos z.1.1) :=
    (Complex.contDiffAt_log (n := ∞) (D.slit _ hz hW)).restrict_scalars ℝ
  have h3 : ContDiffAt ℝ ∞ (fun z : Ambient => Complex.log (D.pos z.1.1)) z :=
    ContDiffAt.comp (f := fun z : Ambient => D.pos z.1.1) z h1
      (D.contDiff_pos.comp contDiff_first).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun z : Ambient => (Complex.log (D.pos z.1.1)).im) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z h3
  simp only [Complex.log_im] at h2
  exact contDiffAt_const.mul h2

/-- Compression determines the momentum in tangential directions. -/
private theorem same_mom {z w : Ambient} (h : Same v z w) {c : Point}
    (hc : c ∈ tangent v z.1.1) : ⟪z.2.1, c⟫ = ⟪w.2.1, c⟫ := by
  rw [real_inner_comm, h.2.2.2 c hc, real_inner_comm]

private theorem obs_dist : LocalObservable v W D.fR where
  smooth z _ _ _ := by
    unfold fR distSq
    exact (((D.contDiff_coord _).pow 2).add ((D.contDiff_coord _).pow 2)).contDiffAt
  invariant z w _ _ _ _ h := by rw [fR, fR, h.1]

private theorem obs_M : LocalObservable v W D.radial where
  smooth z _ _ _ := by
    unfold radial
    exact (((D.contDiff_coord _).mul (contDiff_mom _)).add
      ((D.contDiff_coord _).mul (contDiff_mom _))).contDiffAt
  invariant z w hz hW _ _ h := by
    have h1 := same_mom h (D.radial_tangent _ hz hW)
    simp only [inner_add_right, real_inner_smul_right] at h1
    rw [radial, radial, ← h.1]
    exact h1

private theorem obs_N : LocalObservable v W D.fN where
  smooth z _ _ _ := by
    unfold fN
    exact (((contDiff_snd.comp contDiff_snd).pow 2).sub ((contDiff_mom _).pow 2)).contDiffAt
  invariant z w hz hW _ _ h := by
    rw [fN, fN, same_mom h (D.edge_tangent _ hz hW), h.2.2.1]

private theorem obs_edge : LocalObservable v W fun z => ⟪z.2.1, D.e⟫ where
  smooth _ _ _ _ := (contDiff_mom _).contDiffAt
  invariant _ _ hz hW _ _ h := same_mom h (D.edge_tangent _ hz hW)

private theorem obs_height : LocalObservable v W fun z => ⟪z.1.1 - D.foot, D.e⟫ where
  smooth _ _ _ _ := (D.contDiff_coord _).contDiffAt
  invariant _ _ _ _ _ _ h := by rw [h.1]

theorem obs_C : LocalObservable v W D.fC where
  smooth z hz hW _ := (D.contDiffAt_arg hz hW).cos
  invariant z w _ _ _ _ h := by rw [fC, fC, h.1]

theorem obs_S : LocalObservable v W D.fS where
  smooth z hz hW _ := by
    unfold fS ang
    exact ((contDiffAt_const.mul (D.contDiffAt_arg hz hW).sin).mul
      (((D.contDiff_coord _).mul (contDiff_mom _)).sub
        ((D.contDiff_coord _).mul (contDiff_mom _))).contDiffAt).neg
  invariant z w hz hW _ _ h := by
    by_cases hf : (faces v z.1.1).Nonempty
    · have h1 : Real.sin (D.ν * (D.pos z.1.1).arg) = 0 := D.wall _ hz hW hf
      rw [fS, fS, ← h.1, h1]
      ring
    · have h1 (c : Point) : c ∈ tangent v z.1.1 := fun i hi => (hf ⟨i, hi⟩).elim
      rw [fS, fS, ang, ang, ← h.1, same_mom h (h1 D.a), same_mom h (h1 D.b)]

theorem obs_C' : LocalObservable v W D.fC' where
  smooth z hz hW hp := (D.obs_S.smooth z hz hW hp).div (D.obs_dist.smooth z hz hW hp)
    (D.distSq_pos hz hW).ne'
  invariant z w hz hW hp hq h := by
    rw [fC', fC', D.obs_S.invariant z w hz hW hp hq h, D.obs_dist.invariant z w hz hW hp hq h]

theorem obs_S' : LocalObservable v W D.fS' where
  smooth z hz hW hp := (((contDiffAt_const.mul (D.obs_C.smooth z hz hW hp)).mul
    (((D.obs_dist.smooth z hz hW hp).mul (D.obs_N.smooth z hz hW hp)).sub
      ((D.obs_M.smooth z hz hW hp).pow 2))).div (D.obs_dist.smooth z hz hW hp)
    (D.distSq_pos hz hW).ne').neg
  invariant z w hz hW hp hq h := by
    rw [fS', fS', D.obs_C.invariant z w hz hW hp hq h, D.obs_dist.invariant z w hz hW hp hq h,
      D.obs_N.invariant z w hz hW hp hq h, D.obs_M.invariant z w hz hW hp hq h]

private theorem fderiv_flow {Φ : Ambient → ℝ} {z : Ambient} {d : ℝ} (hs : ContDiffAt ℝ ∞ Φ z)
    (h : HasDerivAt (fun h : ℝ => Φ (z + h • flow z)) d 0) : fderiv ℝ Φ z (flow z) = d := by
  have h1 : HasDerivAt (fun h : ℝ => z + h • flow z) (flow z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (flow z)).const_add z
  have h2 : HasFDerivAt Φ (fderiv ℝ Φ z) (z + (0 : ℝ) • flow z) := by
    rw [zero_smul, add_zero]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  exact (h2.comp_hasDerivAt 0 h1).unique h

private theorem coord_line (z : Ambient) (c : Point) :
    HasDerivAt (fun h : ℝ => ⟪(z + h • flow z).1.1 - D.foot, c⟫) ⟪z.2.1, c⟫ 0 := by
  have h1 : (fun h : ℝ => ⟪(z + h • flow z).1.1 - D.foot, c⟫) =
      fun h => ⟪z.1.1 - D.foot, c⟫ + h * ⟪z.2.1, c⟫ := by
    funext h
    change ⟪z.1.1 + h • z.2.1 - D.foot, c⟫ = _
    rw [add_sub_right_comm, inner_add_left, real_inner_smul_left]
  rw [h1]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪z.2.1, c⟫).const_add ⟪z.1.1 - D.foot, c⟫

private theorem mom_line (z : Ambient) (h : ℝ) : (z + h • flow z).2 = z.2 := by
  simp [flow]

private theorem line_zero (z : Ambient) : z + (0 : ℝ) • flow z = z := by
  rw [zero_smul, add_zero]

private theorem arg_line {z : Ambient} (hz : Inside v z.1.1) (hW : z.1.1 ∈ W) :
    HasDerivAt (fun h : ℝ => D.ν * (D.pos (z + h • flow z).1.1).arg)
      (D.ν * (D.ang z / D.fR z)) 0 := by
  have h1 : HasDerivAt (fun h : ℝ => D.pos (z + h • flow z).1.1)
      ((⟪z.2.1, D.a⟫ : ℂ) + (⟪z.2.1, D.b⟫ : ℂ) * Complex.I) 0 := by
    have h2 : (fun h : ℝ => D.pos (z + h • flow z).1.1) = fun h : ℝ =>
        ((⟪(z + h • flow z).1.1 - D.foot, D.a⟫ : ℝ) : ℂ) +
          ((⟪(z + h • flow z).1.1 - D.foot, D.b⟫ : ℝ) : ℂ) * Complex.I := by
      funext h
      apply Complex.ext <;> simp [pos]
    rw [h2]
    exact (D.coord_line z D.a).ofReal_comp.add ((D.coord_line z D.b).ofReal_comp.mul_const _)
  have h3 := h1.clog_real (by rw [line_zero]; exact D.slit _ hz hW)
  have h4 : HasDerivAt (fun h : ℝ => D.ν * (Complex.log (D.pos (z + h • flow z).1.1)).im) _ 0 :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3).const_mul D.ν
  simp only [Complex.log_im] at h4
  refine h4.congr_deriv ?_
  rw [line_zero]
  congr 1
  change (_ / D.pos z.1.1).im = _
  rw [Complex.div_im, ← D.distSq_eq]
  simp only [pos, ang, fR, Complex.add_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private theorem shell_energy (z : Shell v) :
    ⟪z.val.2.1, D.a⟫ ^ 2 + ⟪z.val.2.1, D.b⟫ ^ 2 = D.fN z.val := by
  have h1 := D.norm_sq z.val.2.1
  rw [z.property.2.2] at h1
  rw [fN, h1]
  ring

theorem shell_ang (z : Shell v) :
    D.ang z.val ^ 2 = D.fR z.val * D.fN z.val - D.radial z.val ^ 2 := by
  rw [← shell_energy, ang, fR, distSq, radial]
  ring

private theorem flow_dist (z : Shell v) (hW : z.val.1.1 ∈ W) :
    fderiv ℝ D.fR z.val (flow z.val) = 2 * D.radial z.val := by
  apply fderiv_flow (D.obs_dist.smooth _ z.property.1 hW (punctured_shell z))
  refine (((D.coord_line z.val D.a).pow 2).add ((D.coord_line z.val D.b).pow 2)).congr_deriv ?_
  simp only [line_zero, radial]
  norm_num
  ring

private theorem flow_M (z : Shell v) (hW : z.val.1.1 ∈ W) :
    fderiv ℝ D.radial z.val (flow z.val) = D.fN z.val := by
  apply fderiv_flow (D.obs_M.smooth _ z.property.1 hW (punctured_shell z))
  simp only [radial, mom_line]
  refine (((D.coord_line z.val D.a).mul_const _).add
    ((D.coord_line z.val D.b).mul_const _)).congr_deriv ?_
  rw [← shell_energy]
  ring

private theorem flow_N (z : Shell v) (hW : z.val.1.1 ∈ W) :
    fderiv ℝ D.fN z.val (flow z.val) = 0 := by
  apply fderiv_flow (D.obs_N.smooth _ z.property.1 hW (punctured_shell z))
  simp only [fN, mom_line]
  exact hasDerivAt_const _ _

private theorem flow_edge (z : Shell v) (hW : z.val.1.1 ∈ W) :
    fderiv ℝ (fun z : Ambient => ⟪z.2.1, D.e⟫) z.val (flow z.val) = 0 := by
  apply fderiv_flow (D.obs_edge.smooth _ z.property.1 hW (punctured_shell z))
  simp only [mom_line]
  exact hasDerivAt_const _ _

private theorem flow_height (z : Shell v) (hW : z.val.1.1 ∈ W) :
    fderiv ℝ (fun z : Ambient => ⟪z.1.1 - D.foot, D.e⟫) z.val (flow z.val) = ⟪z.val.2.1, D.e⟫ :=
  fderiv_flow (D.obs_height.smooth _ z.property.1 hW (punctured_shell z)) (D.coord_line z.val D.e)

theorem flow_C (z : Shell v) (hW : z.val.1.1 ∈ W) :
    fderiv ℝ D.fC z.val (flow z.val) = D.fC' z.val := by
  apply fderiv_flow (D.obs_C.smooth _ z.property.1 hW (punctured_shell z))
  refine (D.arg_line z.property.1 hW).cos.congr_deriv ?_
  rw [line_zero, fC', fS]
  ring

theorem flow_S (z : Shell v) (hW : z.val.1.1 ∈ W) :
    fderiv ℝ D.fS z.val (flow z.val) = D.fS' z.val := by
  apply fderiv_flow (D.obs_S.smooth _ z.property.1 hW (punctured_shell z))
  have h1 : HasDerivAt (fun h : ℝ => D.ang (z.val + h • flow z.val)) 0 0 := by
    simp only [ang, mom_line]
    refine (((D.coord_line z.val D.a).mul_const _).sub
      ((D.coord_line z.val D.b).mul_const _)).congr_deriv ?_
    ring
  refine ((((D.arg_line z.property.1 hW).sin).const_mul D.ν).mul h1).neg.congr_deriv ?_
  rw [line_zero, fS', ← shell_ang, fC, cosine]
  ring

/-- Passage near an edge. While a normalized ray stays in the region, the square of its
distance to the edge is a quadratic polynomial of the time, the motion along the edge is
uniform, and the square of the angular momentum is constant. If the angular momentum is not
zero, then the cosines at the two ends satisfy the law of cosines with the total turn, and the
scalar product of the end values is the cosine of the turn. -/
theorem passage (hΓ : Normalized v Γ) {δ : ℝ} (hδ : 0 < δ)
    (hW : ∀ t ∈ Icc (-δ) δ, space (Γ t) ∈ W) :
    ∃ m n : ℝ, (∀ t ∈ Icc (-δ) δ,
        D.distSq (space (Γ t)) = D.distSq (space (Γ 0)) + 2 * m * t + n * t ^ 2 ∧
        along D.radial Γ t = m + n * t ∧
        ⟪(lift (Γ t)).val.2.1, D.e⟫ = ⟪(lift (Γ 0)).val.2.1, D.e⟫ ∧
        ⟪space (Γ t) - D.foot, D.e⟫ =
          ⟪space (Γ 0) - D.foot, D.e⟫ + ⟪(lift (Γ 0)).val.2.1, D.e⟫ * t ∧
        along D.ang Γ t ^ 2 = D.distSq (space (Γ 0)) * n - m ^ 2) ∧
      0 ≤ D.distSq (space (Γ 0)) * n - m ^ 2 ∧
      (0 < D.distSq (space (Γ 0)) * n - m ^ 2 →
        D.cosine (space (Γ (-δ))) ^ 2 + D.cosine (space (Γ δ)) ^ 2 -
            2 * D.cosine (space (Γ (-δ))) * D.cosine (space (Γ δ)) *
              Real.cos (D.ν *
                (Real.arctan ((m + n * δ) / √(D.distSq (space (Γ 0)) * n - m ^ 2)) -
                  Real.arctan ((m - n * δ) / √(D.distSq (space (Γ 0)) * n - m ^ 2)))) =
          Real.sin (D.ν *
            (Real.arctan ((m + n * δ) / √(D.distSq (space (Γ 0)) * n - m ^ 2)) -
              Real.arctan ((m - n * δ) / √(D.distSq (space (Γ 0)) * n - m ^ 2)))) ^ 2 ∧
        D.cosine (space (Γ (-δ))) * D.cosine (space (Γ δ)) +
            Real.sin (D.ν * (D.pos (space (Γ (-δ)))).arg) *
              Real.sin (D.ν * (D.pos (space (Γ δ))).arg) *
              (along D.ang Γ (-δ) * along D.ang Γ δ / (D.distSq (space (Γ 0)) * n - m ^ 2)) =
          Real.cos (D.ν *
            (Real.arctan ((m + n * δ) / √(D.distSq (space (Γ 0)) * n - m ^ 2)) -
              Real.arctan ((m - n * δ) / √(D.distSq (space (Γ 0)) * n - m ^ 2))))) := by
  have hle : -δ ≤ δ := by linarith
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have dN (u : ℝ) (hu : u ∈ Icc (-δ) δ) : HasDerivAt (along D.fN Γ) 0 u :=
    D.obs_N.hasDerivAt_along (Ψ := fun _ => 0) ⟨fun _ _ _ _ => contDiffAt_const,
      fun _ _ _ _ _ _ _ => rfl⟩ D.isOpen D.flow_N hΓ (hW u hu)
  have cN (u : ℝ) (hu : u ∈ Icc (-δ) δ) : along D.fN Γ u = along D.fN Γ 0 := by
    have h1 := constant_of_has_deriv_right_zero
      (fun u hu => (dN u hu).continuousAt.continuousWithinAt)
      (fun u hu => (dN u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    rw [h1 u hu, h1 0 h0]
  set n := along D.fN Γ 0
  set m := along D.radial Γ 0
  have dM (u : ℝ) (hu : u ∈ Icc (-δ) δ) : HasDerivAt (along D.radial Γ) n u := by
    have h1 := D.obs_M.hasDerivAt_along D.obs_N D.isOpen D.flow_M hΓ (hW u hu)
    rwa [cN u hu] at h1
  have cM (u : ℝ) (hu : u ∈ Icc (-δ) δ) : along D.radial Γ u = m + n * u := by
    have h2 (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
        HasDerivAt (fun t => along D.radial Γ t - n * t) 0 t :=
      ((dM t ht).fun_sub ((hasDerivAt_id t).const_mul n)).congr_deriv (by simp)
    have h1 := constant_of_has_deriv_right_zero
      (fun u hu => (h2 u hu).continuousAt.continuousWithinAt)
      (fun u hu => (h2 u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    have h3 := (h1 u hu).trans (h1 0 h0).symm
    simp only [mul_zero, sub_zero] at h3
    linarith
  have hR (u : ℝ) : along D.fR Γ u = D.distSq (space (Γ u)) := by
    rw [along, fR, lift_space]
  have hC (u : ℝ) : along D.fC Γ u = D.cosine (space (Γ u)) := by
    rw [along, fC, lift_space]
  have dR (u : ℝ) (hu : u ∈ Icc (-δ) δ) : HasDerivAt (along D.fR Γ) (2 * (m + n * u)) u := by
    have h1 := D.obs_dist.hasDerivAt_along (Ψ := fun z => 2 * D.radial z)
      ⟨fun z h1 h2 h3 => contDiffAt_const.mul (D.obs_M.smooth z h1 h2 h3),
        fun z w h1 h2 h3 h4 h5 => by rw [D.obs_M.invariant z w h1 h2 h3 h4 h5]⟩
      D.isOpen D.flow_dist hΓ (hW u hu)
    rw [← cM u hu]
    exact h1
  have cR (u : ℝ) (hu : u ∈ Icc (-δ) δ) :
      along D.fR Γ u = along D.fR Γ 0 + 2 * m * u + n * u ^ 2 := by
    have h2 (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
        HasDerivAt (fun t => along D.fR Γ t - (2 * m * t + n * t ^ 2)) 0 t :=
      ((dR t ht).fun_sub (((hasDerivAt_id t).const_mul (2 * m)).fun_add
        ((hasDerivAt_pow 2 t).const_mul n))).congr_deriv (by norm_num; ring)
    have h1 := constant_of_has_deriv_right_zero
      (fun u hu => (h2 u hu).continuousAt.continuousWithinAt)
      (fun u hu => (h2 u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    have h3 := (h1 u hu).trans (h1 0 h0).symm
    norm_num at h3
    linarith
  have dE (u : ℝ) (hu : u ∈ Icc (-δ) δ) :
      HasDerivAt (along (fun z => ⟪z.2.1, D.e⟫) Γ) 0 u :=
    D.obs_edge.hasDerivAt_along (Ψ := fun _ => 0) ⟨fun _ _ _ _ => contDiffAt_const,
      fun _ _ _ _ _ _ _ => rfl⟩ D.isOpen D.flow_edge hΓ (hW u hu)
  have cE (u : ℝ) (hu : u ∈ Icc (-δ) δ) :
      ⟪(lift (Γ u)).val.2.1, D.e⟫ = ⟪(lift (Γ 0)).val.2.1, D.e⟫ := by
    have h1 := constant_of_has_deriv_right_zero
      (fun u hu => (dE u hu).continuousAt.continuousWithinAt)
      (fun u hu => (dE u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    exact (h1 u hu).trans (h1 0 h0).symm
  have cH (u : ℝ) (hu : u ∈ Icc (-δ) δ) : ⟪space (Γ u) - D.foot, D.e⟫ =
      ⟪space (Γ 0) - D.foot, D.e⟫ + ⟪(lift (Γ 0)).val.2.1, D.e⟫ * u := by
    have h3 (t : ℝ) : along (fun z => ⟪z.1.1 - D.foot, D.e⟫) Γ t = ⟪space (Γ t) - D.foot, D.e⟫ := by
      rw [along, lift_space]
    have h2 (t : ℝ) (ht : t ∈ Icc (-δ) δ) : HasDerivAt
        (fun t => along (fun z => ⟪z.1.1 - D.foot, D.e⟫) Γ t -
          ⟪(lift (Γ 0)).val.2.1, D.e⟫ * t) 0 t := by
      have h4 := D.obs_height.hasDerivAt_along D.obs_edge D.isOpen D.flow_height hΓ (hW t ht)
      refine (h4.fun_sub ((hasDerivAt_id t).const_mul _)).congr_deriv ?_
      rw [along, cE t ht, mul_one, sub_self]
    have h1 := constant_of_has_deriv_right_zero
      (fun u hu => (h2 u hu).continuousAt.continuousWithinAt)
      (fun u hu => (h2 u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    have h5 := (h1 u hu).trans (h1 0 h0).symm
    simp only [h3, mul_zero, sub_zero] at h5
    linarith
  set K := D.distSq (space (Γ 0)) * n - m ^ 2 with hK
  have eK (u : ℝ) (hu : u ∈ Icc (-δ) δ) : along D.ang Γ u ^ 2 = K := by
    have h1 : along D.ang Γ u ^ 2 = along D.fR Γ u * along D.fN Γ u - along D.radial Γ u ^ 2 :=
      D.shell_ang (lift (Γ u))
    rw [h1, cN u hu, cM u hu, cR u hu, hR, hK]
    ring
  refine ⟨m, n, fun t ht => ⟨by rw [← hR, ← hR]; exact cR t ht, cM t ht, cE t ht, cH t ht,
    eK t ht⟩, le_of_le_of_eq (sq_nonneg _) (eK 0 h0), fun hpos => ?_⟩
  have hκ : 0 < √K := Real.sqrt_pos.mpr hpos
  have hκ2 : √K ^ 2 = K := Real.sq_sqrt hpos.le
  have hν := D.ν_pos
  have hRpos (u : ℝ) (hu : u ∈ Icc (-δ) δ) : 0 < along D.fR Γ u := by
    rw [hR]
    exact D.distSq_pos (by rw [← lift_space]; exact (lift (Γ u)).property.1) (hW u hu)
  have hkey (u : ℝ) (hu : u ∈ Icc (-δ) δ) :
      along D.fR Γ u * n = √K ^ 2 + (m + n * u) ^ 2 := by
    rw [hκ2, cR u hu, hR, hK]
    ring
  have hn (u : ℝ) (hu : u ∈ Icc (-δ) δ) : HasDerivAt
      (fun t => Real.arctan ((m + n * t) / √K)) (√K / along D.fR Γ u) u := by
    have h1 : HasDerivAt (fun t => (m + n * t) / √K) (n / √K) u :=
      ((((hasDerivAt_id u).const_mul n).const_add m).div_const _).congr_deriv (by simp)
    refine h1.arctan.congr_deriv ?_
    have h2 := (hRpos u hu).ne'
    have h3 := hkey u hu
    have h4 : 0 < √K ^ 2 + (m + n * u) ^ 2 := by positivity
    have h5 : 1 + ((m + n * u) / √K) ^ 2 = along D.fR Γ u * n / √K ^ 2 := by
      rw [h3]
      field_simp
    have h6 : n ≠ 0 := by
      rintro h7
      rw [h7, mul_zero] at h3
      simp only [h7] at h4
      linarith
    rw [h5]
    field_simp
  have h1 := rotation_identity (c := along D.fC Γ) (s := fun u => along D.fS Γ u / (D.ν * √K))
    (ν := D.ν) hle hn (fun u hu => ?_) (fun u hu => ?_) ?_
  · simp only [hC, mul_neg, ← sub_eq_add_neg] at h1
    refine ⟨h1.1, ?_⟩
    rw [← h1.2]
    congr 1
    have h2 (u : ℝ) : along D.fS Γ u =
        -(D.ν * Real.sin (D.ν * (D.pos (space (Γ u))).arg) * along D.ang Γ u) := by
      rw [along, fS, lift_space, along]
    rw [h2, h2, div_mul_div_comm, mul_mul_mul_comm D.ν, ← sq √K, hκ2]
    have h3 : K ≠ 0 := hpos.ne'
    field_simp
    rw [← hK]
  · refine (D.obs_C.hasDerivAt_along D.obs_C' D.isOpen D.flow_C hΓ (hW u hu)).congr_deriv ?_
    change along D.fS Γ u / along D.fR Γ u = _
    have h2 := (hRpos u hu).ne'
    field_simp
  · refine ((D.obs_S.hasDerivAt_along D.obs_S' D.isOpen D.flow_S hΓ
      (hW u hu)).div_const _).congr_deriv ?_
    have h3 : along D.fS' Γ u = -(D.ν ^ 2 * along D.fC Γ u * K / along D.fR Γ u) := by
      rw [← eK u hu]
      change -(_ * (_ * _ - _ ^ 2) / _) = _
      rw [← shell_ang]
      rfl
    have h2 := (hRpos u hu).ne'
    obtain ⟨κ, h4⟩ : ∃ κ, κ = √K := ⟨_, rfl⟩
    rw [← h4] at hκ hκ2 ⊢
    rw [h3, ← hκ2]
    field_simp
  · have h2 := eK (-δ) (left_mem_Icc.mpr hle)
    have h3 : along D.fS Γ (-δ) ^ 2 = D.ν ^ 2 *
        Real.sin (D.ν * (D.pos (lift (Γ (-δ))).val.1.1).arg) ^ 2 * K := by
      rw [← h2]
      change (-(_ * _ * _)) ^ 2 = _
      simp only [along]
      ring
    have h4 : along D.fC Γ (-δ) = Real.cos (D.ν * (D.pos (lift (Γ (-δ))).val.1.1).arg) := rfl
    rw [div_pow, h3, h4, mul_pow, hκ2]
    have h5 := Real.sin_sq_add_cos_sq (D.ν * (D.pos (lift (Γ (-δ))).val.1.1).arg)
    have h6 : K ≠ 0 := hpos.ne'
    field_simp
    linarith

end EdgeWedge

end HearingTetrahedra.Wave.OrbitCover
