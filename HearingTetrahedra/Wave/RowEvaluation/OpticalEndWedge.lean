import HearingTetrahedra.Wave.RowEvaluation.EndSectionReading
import HearingTetrahedra.Wave.RowEvaluation.PoleWedge
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorRow

/-!
# The chain at the end of an optical band

The directed orbit of an optical two-mirror row starts at a small distance before the active
edge. Its first gap crosses the wedge of the edge and the later gaps unfold to the straight ray
leaving the edge. The sum of the two azimuths is twice the frozen angle, which is a pole. These
data satisfy the conditions of a chain whose first front has a pole, and tight sections at the
starting point are read by this chain.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ImageEvaluation HearingTetrahedra.Wave.LocalModel

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The frozen angle of an optical row is a pole: twice this angle is optical for the wedge. -/
theorem optical_frozen {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}
    (R : PhysicalRow v hv L hL) (hR : OpticalTwoMirror R.row) :
    Real.cos (Real.pi / R.row.key.angle * (2 * areaFrozenAngle v L hL R.ρ R.row.key)) =
      Real.cos (Real.pi * (Real.pi / R.row.key.angle)) := by
  have hchart := abs_lt.mp R.frozen_chart
  have hpole : R.row.key.den (Real.tan (areaFrozenAngle v L hL R.ρ R.row.key)) = 0 := by
    by_contra hne
    have h2 := hR.2
    rw [R.frozen_computed, areaFrozen, frozenOfAngle, dif_neg hne] at h2
    exact h2
  rw [Key.den, Real.arctan_tan hchart.1 hchart.2, sub_eq_zero, Key.nu] at hpole
  rw [← hpole]
  congr 1
  ring

/-- **The geometry of one end of an optical band.** The wedge data belong to a two-mirror row and
to one direction of its orbit: the azimuths are the frozen angle plus and minus `arctan c₀`, the
base point lies at the distance `x` before the active edge, and the frame at the base point is the
common-edge frame of the row with its last two vectors exchanged. The directed orbit `O` starts at
the base point. -/
structure OpticalWedge {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}
    (R : PhysicalRow v hv L hL) (k l : Face) (A : Point) (e : Point ≃ᵃⁱ[ℝ] Point) (y : Path)
    (x : ℝ) {r : ℕ} (W : WedgeEnd r) (O : DirectedOrbit v L) (η a b c d : ℝ) : Prop where
  /-- The conditions on the geometry. -/
  fits : W.Fits L
  /-- The opening is the angle of the row. -/
  opening : W.opening = R.row.key.angle
  /-- The placement of the wedge. -/
  edge : W.edge = e
  /-- The outgoing azimuth. -/
  out : W.outAzimuth = areaFrozenAngle v L hL R.ρ R.row.key + Real.arctan (η * R.row.key.c₀)
  /-- The incoming azimuth. -/
  into : W.inAzimuth = areaFrozenAngle v L hL R.ρ R.row.key - Real.arctan (η * R.row.key.c₀)
  /-- The sum of the azimuths is optical. -/
  sign : W.sign = -1
  /-- The longitudinal component of the ray. -/
  slope : W.slope = a
  /-- The distance before the edge. -/
  start : W.start = x
  /-- The distance after the edge. -/
  reach : W.reach = x
  /-- The motion of the closed path. -/
  turn : W.turn = mirrorMotion v k l
  /-- The product of the signs of the images. -/
  parity : pathSign W.model W.image = 1
  /-- The base point lies before the edge. -/
  base : W.base = A - x • mirrorSideIn v k l A L
  /-- The first vector of the frame is the direction of the ray. -/
  frame_zero : W.frame 0 = mirrorSideIn v k l A L
  /-- The sign of the running term. -/
  eta : η = 1 ∨ η = -1
  /-- The constants of the frame. -/
  constants : MirrorConstants a b c d
  /-- The horizontal constant in terms of the row. -/
  horizontal : b = R.row.key.Q * R.row.key.skew
  /-- The first offset in terms of the row. -/
  offset : a * c / b = η * R.row.key.c₀
  /-- The second offset in terms of the row. -/
  offset_one : (1 - c ^ 2) / b = R.row.key.c₁
  /-- The common-edge frame `o`. The reflection of the wedge composed with the turn fixes `o 0` and
  `o 2` and reverses `o 1`, so the transverse vector of the band is `o 2`. -/
  mirrorFrame : ∃ o : OrthonormalBasis (Fin 3) ℝ Point,
    MirrorFrame e W.outAzimuth W.inAzimuth a b c d x (L - x) o W.base W.turn ∧
      W.frame 0 = o 0 ∧ W.frame 1 = o 2 ∧ W.frame 2 = o 1
  /-- The orbit starts at the base point. -/
  orbit_base : O.path 0 = W.base
  /-- The orbit starts in the direction of the ray. -/
  orbit_dir : O.dir = mirrorSideIn v k l A L
  /-- The orbit meets the edge at the time `x`. -/
  orbit_edge : O.path x = A
  /-- The orbit is a shift of the given ray. -/
  orbit_shift : ∃ s, O.path = timeShift y s
  /-- The orbit meets the foot only at these times. -/
  orbit_foot : ∀ u, O.path u = A → ∃ n : ℤ, u = x + n * L
  /-- The later marks lie on the orbit. -/
  orbit_centers : ∀ m : Fin (r + 1), W.center m.castSucc = O.path (lateTime L W.delay m)
  /-- The orbit is determined by the base point and the later marks. -/
  orbit_unique : ∀ z ∈ rays v L, z 0 = O.path 0 →
    (∀ m : Fin (r + 1), z (lateTime L W.delay m) = O.path (lateTime L W.delay m)) → z = O.path
  /-- The models of the later gaps are free or one mirror. -/
  kinds : ∀ m, W.model m = .free ∨ W.model m = .image 0
  /-- Every gap has its local model in the tetrahedron. -/
  models : HasLinkModels v (Fin.cons W.base W.center : Fin (r + 3) → Point)
    (linkDelay (W.reach + W.start) W.delay) (linkModels (.wedge W.opening) W.model)
    (linkPlaces W.edge W.place)

/-- **Every direction of the orbit of an optical two-mirror row has a chain** that starts at an
arbitrarily small distance before the active edge. -/
theorem exists_opticalWedge {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ}
    {hL : 0 < L} (R : PhysicalRow v hv L hL) (hR : OpticalTwoMirror R.row) {k l : Face}
    (hkl : k = R.ρ 2 ∧ l = R.ρ 3 ∨ k = R.ρ 3 ∧ l = R.ρ 2) {A B P Q : Point} {κ : ℝ}
    (T : MirrorTriangle v (R.ρ 0) (R.ρ 1) k l A B P Q κ L) {P' Q' : Point}
    (T23 : MirrorTriangle v (R.ρ 0) (R.ρ 1) (R.ρ 2) (R.ρ 3) A B P' Q' κ L)
    {e : Point ≃ᵃⁱ[ℝ] Point} (he : EdgePlacement v (R.ρ 0) (R.ρ 1) A e) {y : Path}
    (hy : y ∈ rays v L) (hvis : OrderedVisits y L (A, P, Q)) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x ≤ x₀ →
      ∃ (r : ℕ) (W : WedgeEnd r) (O : DirectedOrbit v L) (η a b c d : ℝ),
        OpticalWedge R k l A e y x W O η a b c d := by
  obtain ⟨x₀, hx₀, unfold⟩ := exists_mirror_unfolding T he hy hvis
  obtain ⟨η, a, b, c, d, hη, hconst, hb, h0, h1, frame⟩ := exists_row_mirrorFrame R hkl T he
  obtain ⟨hψ, hφ⟩ := row_mirror_azimuths R hR.1 T23 hη
  refine ⟨x₀, hx₀, fun x hx hxx => ?_⟩
  obtain ⟨r, model, place, image, delay, center, O, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10,
    u11, u12, u13, u14, u15, u16, u17⟩ := unfold x hx hxx
  obtain ⟨o, p₀, hframe, hp₀, -, ho0, hout⟩ := frame x
  have hangle : R.row.key.angle = dihedral v (R.ρ 0) (R.ρ 1) :=
    HearingTetrahedra.Inverse.row_key_angle_eq_dihedral R
  have hd := hconst.d_pos
  have had := hconst.unit
  have hroot : Real.sqrt (1 - a ^ 2) = d := by
    rw [show 1 - a ^ 2 = d ^ 2 by linarith, Real.sqrt_sq hd.le]
  subst hp₀
  let W : WedgeEnd r :=
    { opening := R.row.key.angle
      edge := e
      outAzimuth := areaFrozenAngle v L hL R.ρ R.row.key + Real.arctan (η * R.row.key.c₀)
      inAzimuth := areaFrozenAngle v L hL R.ρ R.row.key - Real.arctan (η * R.row.key.c₀)
      sign := -1
      slope := a
      start := x
      reach := x
      model := model
      place := place
      image := image
      delay := delay
      center := center
      base := A - x • mirrorSideIn v k l A L
      frame := o.reindex (Equiv.swap 1 2)
      turn := mirrorMotion v k l }
  have hray : W.exitRay = fun t => A + t • mirrorSideOut v k l A L := by
    funext t
    apply e.injective
    have h2 := hframe.hasParts_later he.foot t
    rw [hout] at h2
    have h3 := WedgeEnd.exitRay_parts (D := W) t
    change HasParts _ _ (t * Real.sqrt (1 - a ^ 2)) 0 (t * a) at h3
    rw [hroot] at h3
    exact h3.ext h2
  have hfits : W.Fits L :=
    { opening_mem := ⟨R.row.key.anglePos, R.row.key.angleLt⟩
      opening_sin := by
        intro hs
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs
        rw [mul_comm Real.pi] at hm
        refine T.active m ?_
        rw [← hangle]
        exact (mul_right_cancel₀ Real.pi_ne_zero hm).symm
      out_mem := hψ
      in_mem := hφ
      sign_eq := Or.inr rfl
      optical := by
        rw [← optical_frozen R hR]
        congr 1
        change Real.pi / R.row.key.angle * (_ + _ - -1 * (_ - _)) = _
        ring
      slope_lt := by
        change a ^ 2 < 1
        have := pow_pos hd 2
        linarith
      start_pos := hx
      reach_pos := hx
      base_parts := by
        change HasParts _ _ (x * Real.sqrt (1 - a ^ 2)) 0 (-(x * a))
        rw [hroot]
        exact hframe.base
      unfolds := by
        rw [hray]
        exact u1
      returns := u3
      turn_eq := u4
      delay_pos := u6
      total := u8 }
  have hf0 : W.frame 0 = o 0 := by
    change o.reindex (Equiv.swap 1 2) 0 = o 0
    rw [OrthonormalBasis.reindex_apply]
    rfl
  have hf1 : W.frame 1 = o 2 := by
    change o.reindex (Equiv.swap 1 2) 1 = o 2
    rw [OrthonormalBasis.reindex_apply]
    rfl
  have hf2 : W.frame 2 = o 1 := by
    change o.reindex (Equiv.swap 1 2) 2 = o 1
    rw [OrthonormalBasis.reindex_apply]
    rfl
  refine ⟨r, W, O, η, a, b, c, d, hfits, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, u5, rfl,
    hf0.trans ho0, hη, hconst, hb, h0, h1, ⟨o, hframe, hf0, hf1, hf2⟩, u9, u10, u13, u12, u15, u11,
    u17, u7, ?_⟩
  change HasLinkModels v _ (linkDelay (x + x) delay)
    (linkModels (.wedge R.row.key.angle) model) (linkPlaces e place)
  rw [hangle]
  exact u16

/-- **Tight sections at the end of an optical band are read by the chain.** The numerator and the
density on the hyperplane of the pole belong to a cutoff in the directions with arbitrarily small
support about the direction of the ray. -/
theorem OpticalWedge.exists_reading {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ}
    {hL : 0 < L} {R : PhysicalRow v hv L hL} {k l : Face} {A : Point} {e : Point ≃ᵃⁱ[ℝ] Point}
    {y : Path} {x : ℝ} {r : ℕ} {W : WedgeEnd r} {O : DirectedOrbit v L} {η a b c d : ℝ}
    (h : OpticalWedge R k l A e y x W O η a b c d) (comparison : LocalComparison)
    (regular : ModelsRegular) (forbidden : ForbiddenTrace) (front : WedgeFrontPole)
    (hiso : ∃ ε : ℝ, 0 < ε ∧ IsolatedPeriod v L ε) (hcomp : IsCompact (rays v L))
    {s : ℝ → ℝ} {T : ℝ} (hs : SmoothCosineBelow s T) (hT : T < 1) (haT : a ^ 2 < T) {ε : ℝ}
    (hε : 0 < ε) (B : DirichletEigenbasis (tetrahedronInterior v)) :
    ∃ (bc : Dir → ℝ) (n : Dir → ℂ), ContDiff ℝ ∞ bc ∧ tsupport bc ⊆ Metric.ball W.central ε ∧
      bc =ᶠ[𝓝 W.central] 1 ∧
      (∀ u, poleCoord W.sign u ≠ 0 → n u =
        twoDensity (Real.pi / W.opening) W.outAzimuth W.inAzimuth bc u *
          (poleCoord W.sign u : ℂ)) ∧
      (W.endLink s n (poleHalf W.sign bc)).Fits L ∧
      (W.endLink s n (poleHalf W.sign bc)).ReadsSections v L O.path B := by
  obtain ⟨bc, n, h1, h2, h3, h4, h5⟩ := h.fits.exists_endLink front regular hs hT
    (by rw [h.slope]; exact haT) hε
  refine ⟨bc, n, h1, h2, h3, h4, h5, ?_⟩
  refine h5.readsSections hv comparison regular forbidden (W₀ := .wedge W.opening)
    (h.fits.opening_mem) (fun j => ?_) (e₀ := W.edge) rfl h.models hiso hcomp h.orbit_base
    h.orbit_centers h.orbit_unique B
  change (W.model j).Valid
  rcases h.kinds j with h6 | h6 <;> rw [h6] <;> trivial

end HearingTetrahedra.Wave.RowEvaluation
