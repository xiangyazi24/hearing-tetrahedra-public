import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkApexRow
import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkChain
import HearingTetrahedra.Wave.RowEvaluation.LinkPath
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkRay

/-!
# The chain data of the vertex row

The geometry of the apex gives the data of the chain at the apex: the frame of the section, the
two marks near the vertex, the delays, the clear path, the local models, the directed orbit and
the uniqueness of the ray through the marks.
-/

noncomputable section

open Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The phase of the cap gap at a pair of points. -/
theorem dirPhase_cap (e : Point ≃ᵃⁱ[ℝ] Point) (s : ℝ → ℝ) (φ : ℝ) (y z : Point) (w : Dir) :
    dirPhase (edgeDir e s φ) (capShift e s φ) y z w =
      ⟪rayOut s φ w, e y⟫ + ⟪rayIn s φ w, cutPlace e z⟫ := by
  have h1 : cutPlace e z = flipCoord 2 (e z) := rfl
  have h2 : capShift e s φ (z, w) =
      twoShift e s φ φ (e.symm (flipCoord 2 (e z)), w) := rfl
  have h3 := dirPhase_two e s φ φ y (e.symm (flipCoord 2 (e z))) w
  rw [e.apply_symm_apply] at h3
  rw [h1, ← h3, dirPhase, dirPhase, h2]

/-- **The data of the vertex row.** For a vertex row at a product vertex, with a frozen angle
which is neither zero nor a pole, there are chain data that fit the row, with local models, a
directed orbit along the altitude and uniqueness of the ray through the marks. -/
theorem exists_apexChain {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}
    (R : PhysicalRow v hv L hL) (ho : R.row.owner = .apex) {b : Face}
    (hb : b = R.ρ 2 ∨ b = R.ρ 3) (hprod : ProductVertex v b) (hL2 : L = 2 * FourFacePaths.altitude v b)
    (hz : areaFrozenAngle v L hL R.ρ R.row.key ≠ 0)
    (hreg : R.row.key.den (Real.tan (areaFrozenAngle v L hL R.ρ R.row.key)) ≠ 0)
    {Y : Path} (hY : Y ∈ rays v L) (Y0 : Y 0 = v b) :
    ∃ (r : ℕ) (D : ApexChain r) (O : DirectedOrbit v L), D.Fits R.row L ∧
      HasLinkModels v (r := r) (Fin.cons D.base D.center) (linkDelay D.firstDelay D.delay)
        (linkModels (.edgeProduct R.row.key.angle) D.model) (linkPlaces D.edge D.place) ∧
      (∃ d, O.path = timeShift Y d) ∧ O.path 0 = D.base ∧ O.dir = D.frame 0 ∧
      (∀ l, D.center l.castSucc = O.path (lateTime L D.delay l)) ∧
      ∀ y ∈ rays v L, y 0 = O.path 0 →
        (∀ l, y (lateTime L D.delay l) = O.path (lateTime L D.delay l)) → y = O.path := by
  obtain ⟨c, e, n, a, h⟩ := exists_apexGeometry R hb hprod hL2 hz hY Y0
  obtain ⟨x₀, hx₀, hunfold⟩ := h.exists_unfolding hL2 hY Y0
  obtain ⟨x, hx, hxx⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ x₀ := ⟨x₀, hx₀, le_rfl⟩
  obtain ⟨r, model, place, image, delay, center, O, unfolds, h0c, hlast, hmotion, hsign, hpos,
    -, htotal, hO0, hOdir, hOmarks, hOY, -, hmodels, hplace⟩ := hunfold x hx hxx
  obtain ⟨o, p₀, hframe, hp₀, ho0⟩ := h.exists_frame hL2 hY Y0 x
  obtain ⟨δ, hδ⟩ : ∃ z, z = areaFrozenAngle v L hL R.ρ R.row.key := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ z, z = R.row.key.Q := ⟨_, rfl⟩
  have hQ0 : 0 < Q := hQ ▸ R.row.key.Qpos
  have hsq : a ^ 2 + Q ^ 2 = 1 := hQ ▸ h.square
  have hcoords : e.linearIsometryEquiv n = azimuthParts δ Q 0 a := by
    rw [hδ, hQ]
    exact h.coords
  have hbase : e (v b + x • n) = azimuthParts δ (x * Q) 0 (x * a) := by
    rw [h.placement.apply, add_sub_cancel_left, map_smul, hcoords]
    ext i
    fin_cases i <;> simp [azimuthParts] <;> ring
  have hδlt : |δ| < Real.pi / 2 := hδ ▸ R.frozen_chart
  have hvalue : R.row.fixed.value = R.row.key.wedge (Real.tan δ) := by
    rw [hδ, R.frozen_computed, areaFrozen, frozenOfAngle, dif_neg hreg]
    rfl
  let D : ApexChain r :=
    { edge := e
      model := model
      place := place
      image := image
      delay := delay
      firstDelay := x + x
      center := center
      base := v b + x • n
      frame := o
      mirror := faceMirror v b
      azimuth := δ
      axial := a
      start := x
      reach := x }
  have hfits : D.Fits R.row L :=
    { owner := ho
      azimuth_mem := by
        change δ ∈ Ioo 0 R.row.key.angle
        rw [hδ]
        exact h.azimuth
      azimuth_lt := hδlt
      value := hvalue
      regular := by
        change R.row.key.den (Real.tan δ) ≠ 0
        rw [hδ]
        exact hreg
      axial_pos := h.axial
      unit := h.square
      start_pos := hx
      reach_pos := hx
      frame_eq := by
        change MirrorFrame (cutPlace e) δ δ a R.row.key.Q 0 R.row.key.Q x (L - x) o
          (v b + x • n) (apexTurn e (faceMirror v b))
        rw [hδ, ← hp₀]
        exact hframe
      at_base := by
        change e (v b + x • n) = azimuthParts δ (x * R.row.key.Q) 0 (x * a)
        rw [← hQ]
        exact hbase
      at_mark := by
        change e (center 0) = azimuthParts δ (x * R.row.key.Q) 0 (x * a)
        rw [h0c, ← hQ]
        exact hbase
      first_eq := rfl
      delay_pos := hpos
      total := htotal
      returns := hlast
      turn_eq := hmotion
      sign := hsign
      clear := fun s T hs haT hT1 => by
        change ∃ ρ R' : ℝ, 0 < ρ ∧ 0 < R' ∧ PathClear (Metric.closedBall (![a, 0, 0] : Dir) ρ)
          R' (v b + x • n) (r + 1) model place image delay center (edgeDir e s δ)
          (capShift e s δ)
        change a ^ 2 < T at haT
        have hsa : s (a ^ 2) = Q := by
          rw [hs.2 _ (by rwa [abs_of_nonneg (sq_nonneg a)]),
            show 1 - a ^ 2 = Q ^ 2 by linear_combination -hsq, Real.sqrt_sq hQ0.le]
        have hν : edgeDir e s δ ![a, 0, 0] = n := by
          have h1 : rayOut s δ ![a, 0, 0] = e.linearIsometryEquiv n := by
            rw [hcoords]
            ext i
            fin_cases i <;> simp [rayOut, azimuthParts, hsa]
          rw [edgeDir, h1, LinearIsometryEquiv.symm_apply_apply]
        have hstep (t τ : ℝ) :
            (v b + (t + τ) • n) - τ • edgeDir e s δ ![a, 0, 0] = v b + t • n := by
          rw [hν]
          module
        obtain ⟨ρ₀, hρ₀, hcrit⟩ := exists_two_critical hQ0 hsq haT hT1 hs hx
        have hphase (t : ℝ) : dirPhase (edgeDir e s δ) (capShift e s δ) (v b + t • n)
            (v b + x • n) = fun w : Dir => t * Q * s (w 0 ^ 2 + w 1 ^ 2) +
              x * Q * s (w 0 ^ 2 + w 2 ^ 2) + (t + x) * a * w 0 := by
          funext w
          have h1 : e (v b + t • n) = azimuthParts δ (t * Q) 0 (t * a) := by
            rw [h.placement.apply, add_sub_cancel_left, map_smul, hcoords]
            ext i
            fin_cases i <;> simp [azimuthParts] <;> ring
          have h2 : cutPlace e (v b + x • n) = azimuthParts δ (x * Q) 0 (-(x * a)) := by
            change flipCoord 2 (e (v b + x • n)) = _
            rw [hbase, flipCoord_azimuthParts]
          obtain ⟨p1, p2, p3⟩ := hasParts_azimuthParts δ (t * Q) 0 (t * a)
          obtain ⟨q1, q2, q3⟩ := hasParts_azimuthParts δ (x * Q) 0 (-(x * a))
          rw [dirPhase_cap, h1, h2, inner_rayOut, inner_rayIn, p1, p2, p3, q1, q2, q3]
          ring
        have hsmooth : ContDiff ℝ ∞ (edgeDir e s δ) := (contDiff_two e hs.1 δ δ).1
        have h3 := exists_pathClear_at (P := fun t => v b + t • n) (z₁ := v b + x • n)
          (ν := edgeDir e s δ) (M := capShift e s δ) hρ₀ hsmooth.continuous ![a, 0, 0] hstep
          (fun t ht w hw hc => by
            rw [hphase t] at hc
            exact hcrit t ht w hw hc) hx unfolds
        have e1 : pullDir (AffineIsometryEquiv.refl ℝ Point) (edgeDir e s δ) = edgeDir e s δ := by
          funext w
          rfl
        have e2 : pullShift (AffineIsometryEquiv.refl ℝ Point) (edgeDir e s δ)
            (capShift e s δ) = capShift e s δ := by
          funext p
          simp [pullShift]
        rwa [e1, e2] at h3 }
  refine ⟨r, D, O, hfits, hmodels, hOY, hO0, ?_, hOmarks, hplace⟩
  change O.dir = o 0
  rw [hOdir, ho0]

end HearingTetrahedra.Wave.RowEvaluation
