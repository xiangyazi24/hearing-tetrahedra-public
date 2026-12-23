import HearingTetrahedra.Wave.OrbitCover.KindCensus
import HearingTetrahedra.Wave.OrbitCover.RowMirrorTriangle
import HearingTetrahedra.Wave.RowEvaluation.RetracedCarrier
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkRay
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkUnfold

/-!
# Evaluation of the carriers of regular two-mirror rows

The carrier of a regular two-mirror row consists of one directed orbit and its reverse. Each of
them has the trace of half of the circle integral of the row, so the carrier has the circle
integral. The case of an optical centre is a named hypothesis.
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

/-- **The trace of one directed orbit of a two-mirror row with an optical centre.** The orbit and
its gaps are those of the unfolding of the ray. The trace is half of the circle integral of the
row plus a multiple of the oscillation at the length. -/
def MirrorPoleReading : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v) (L : ℝ) (hL : 0 < L)
    (R : PhysicalRow v hv L hL), RegularTwoMirror R.row → R.row.key.den R.row.key.c₀ = 0 →
    ∀ (k l : Face), (k = R.ρ 2 ∧ l = R.ρ 3 ∨ k = R.ρ 3 ∧ l = R.ρ 2) →
    ∀ (A B P Q : Point) (κ : ℝ), MirrorTriangle v (R.ρ 0) (R.ρ 1) k l A B P Q κ L →
    ∀ e : Point ≃ᵃⁱ[ℝ] Point, EdgePlacement v (R.ρ 0) (R.ρ 1) A e →
    ∃ x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
    ∀ (r : ℕ) (model : Fin (r + 1) → WaveModel) (place : Fin (r + 1) → Point ≃ᵃⁱ[ℝ] Point)
      (image : (j : Fin (r + 1)) → (model j).images.Element) (delay : Fin (r + 1) → ℝ)
      (center : Fin (r + 2) → Point) (O : DirectedOrbit v L),
      UnfoldsTo (fun t => A + t • mirrorSideOut v k l A L) (r + 1) model place image delay
        center (AffineIsometryEquiv.refl ℝ Point) x →
      center 0 = A + x • mirrorSideOut v k l A L →
      center (Fin.last (r + 1)) = A - x • mirrorSideIn v k l A L →
      (∀ z, pathMotion (r + 1) model place image z = mirrorMotion v k l z) →
      pathSign model image = 1 → (∀ m, 0 < delay m) → x + x + ∑ m, delay m = L →
      O.path 0 = A - x • mirrorSideIn v k l A L → O.dir = mirrorSideIn v k l A L →
      (∀ m : Fin (r + 1), center m.castSucc = O.path (lateTime L delay m)) →
      HasLinkModels v (Fin.cons (A - x • mirrorSideIn v k l A L) center)
        (linkDelay (x + x) delay) (linkModels (.wedge (dihedral v (R.ρ 0) (R.ρ 1))) model)
        (linkPlaces e place) →
      ∀ Bs : DirichletEigenbasis (tetrahedronInterior v), ∃ c : ℂ,
        OrbitRead Bs O delay fun χ k =>
          rowCircle χ L R.row k / 2 + c * Complex.exp (Complex.I * ((k * L : ℝ) : ℂ))

/-- Shifting a path does not change the set of its shifts. -/
theorem range_timeShift_timeShift (y : Path) (s : ℝ) :
    range (timeShift (timeShift y s)) = range (timeShift y) := by
  have h (a b : ℝ) : timeShift (timeShift y a) b = timeShift y (b + a) := by
    ext1 u
    simp only [timeShift_apply, add_assoc]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact ⟨c + s, (h s c).symm⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨c - s, by rw [h, sub_add_cancel]⟩

/-- **One directed orbit of a regular two-mirror row.** For every small distance of the base point
from the active edge there is a directed orbit along the ray with a known trace. -/
theorem exists_mirror_orbit_read {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ}
    {hL : 0 < L} (comparison : LocalComparison) (regular : ModelsRegular)
    (front : WedgeFrontKernel) (pole : MirrorPoleReading) (R : PhysicalRow v hv L hL)
    (hR : RegularTwoMirror R.row) {k l : Face}
    (hkl : k = R.ρ 2 ∧ l = R.ρ 3 ∨ k = R.ρ 3 ∧ l = R.ρ 2) {A B P Q : Point} {κ : ℝ}
    (T : MirrorTriangle v (R.ρ 0) (R.ρ 1) k l A B P Q κ L) {P' Q' : Point}
    (T23 : MirrorTriangle v (R.ρ 0) (R.ρ 1) (R.ρ 2) (R.ρ 3) A B P' Q' κ L)
    {e : Point ≃ᵃⁱ[ℝ] Point} (he : EdgePlacement v (R.ρ 0) (R.ρ 1) A e) {y : Path}
    (hy : y ∈ rays v L) (hvis : OrderedVisits y L (A, P, Q))
    (Bs : DirichletEigenbasis (tetrahedronInterior v)) :
    ∃ x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ∃ (r : ℕ) (delay : Fin (r + 1) → ℝ) (O : DirectedOrbit v L) (c : ℂ),
        (∀ m, 0 < delay m) ∧ ∑ m, delay m < L ∧ (∃ s, O.path = timeShift y s) ∧
          O.path x = A ∧ O.path (x + x) = A + x • mirrorSideOut v k l A L ∧
          (∀ u, O.path u = A → ∃ n : ℤ, u = x + n * L) ∧
          (∀ z ∈ rays v L, z 0 = O.path 0 →
            (∀ m : Fin (r + 1), z (lateTime L delay m) = O.path (lateTime L delay m)) →
              z = O.path) ∧
          OrbitRead Bs O delay fun χ k =>
            rowCircle χ L R.row k / 2 + c * Complex.exp (Complex.I * ((k * L : ℝ) : ℂ)) := by
  obtain ⟨x₀, hx₀, unfold⟩ := exists_mirror_unfolding T he hy hvis
  by_cases hden : R.row.key.den R.row.key.c₀ = 0
  · obtain ⟨x₁, hx₁, read⟩ := pole v hv L hL R hR hden k l hkl A B P Q κ T e he
    refine ⟨min x₀ x₁, lt_min hx₀ hx₁, fun x hx hxx => ?_⟩
    obtain ⟨r, model, place, image, delay, center, O, h1, h2, h3, h4, h5, h6, -, h8, h9, h10,
      h11, h12, h13, h14, h15, h16, h17⟩ := unfold x hx (hxx.trans (min_le_left _ _))
    obtain ⟨c, hc⟩ := read x hx (hxx.trans (min_le_right _ _)) r model place image delay center O
      h1 h2 h3 h4 h5 h6 h8 h9 h10 h11 h16 Bs
    exact ⟨r, delay, O, c, h6, by linarith, h12, h13, h14, h15, h17, hc⟩
  · obtain ⟨hC, hreg⟩ := hR
    have hpole : R.row.key.den (Real.tan (areaFrozenAngle v L hL R.ρ R.row.key)) ≠ 0 := by
      intro h0
      rw [R.frozen_computed, areaFrozen, frozenOfAngle, dif_pos h0] at hreg
      exact hreg
    have hvalue : R.row.fixed.value =
        R.row.key.wedge (Real.tan (areaFrozenAngle v L hL R.ρ R.row.key)) := by
      have h1 : R.row.fixed.value =
          (areaFrozen v L hL R.ρ R.row.key R.frozen_chart).value :=
        congrArg Frozen.value R.frozen_computed
      rw [h1, areaFrozen, frozenOfAngle, dif_neg hpole]
      rfl
    obtain ⟨η, a, b, c, d, hη, hconst, hb, h0, h1, frame⟩ := exists_row_mirrorFrame R hkl T he
    obtain ⟨hψ, hφ⟩ := row_mirror_azimuths R hC T23 hη
    refine ⟨x₀, hx₀, fun x hx hxx => ?_⟩
    obtain ⟨r, model, place, image, delay, center, O, u1, u2, u3, u4, u5, u6, -, u8, u9, u10,
      u11, u12, u13, u14, u15, u16, u17⟩ := unfold x hx hxx
    obtain ⟨o, p₀, hframe, hp₀, -, ho0, hout⟩ := frame x
    have hcenter0 : center 0 =
        A + x • (mirrorMotion v k l).linearIsometryEquiv (o 0) := by rw [hout, u2]
    have hP (S t : ℝ) : A + (S + t) • mirrorSideOut v k l A L -
        t • (mirrorMotion v k l).linearIsometryEquiv (o 0) =
          A + S • mirrorSideOut v k l A L := by
      rw [hout]
      module
    obtain ⟨D, d1, d2, d3, d4, d5, d6, d7, d8, fits⟩ := exists_mirror_fits hC hden
      R.frozen_chart hvalue hpole hL hconst hb hη h0 h1 hψ hφ hx hframe
      (y := center 0) (by rw [hcenter0]; exact hframe.hasParts_later he.foot x)
      (P := fun t => A + t • mirrorSideOut v k l A L) hP rfl (u3.trans hp₀.symm) u1 u4 u5 u8
      front regular
    have hangle : R.row.key.angle = dihedral v (R.ρ 0) (R.ρ 1) := HearingTetrahedra.Inverse.row_key_angle_eq_dihedral R
    have read : OrbitRead Bs O D.delay fun χ k => rowCircle χ L R.row k / 2 := by
      refine fits.orbitRead hv comparison regular (W₀ := .wedge R.row.key.angle) (e₀ := e)
        ⟨R.row.key.anglePos, R.row.key.angleLt⟩ d1 ?_ (u9.trans (hp₀.symm.trans d7.symm))
        (u10.trans (by rw [d8, ho0])) (by rwa [d5, d6]) Bs
      unfold SectionLink.markCenter
      rw [d2, d3, d4, d5, d6, d7, hp₀, hangle]
      exact u16
    rw [d5] at read
    refine ⟨r, delay, O, 0, u6, by linarith, u12, u13, u14, u15, u17, ?_⟩
    simpa only [zero_mul, add_zero] using read

/-- **The carriers of regular two-mirror rows have the circle integral of the row.** -/
theorem evaluationOf_regularTwoMirror_of_poleReading (forbidden : ForbiddenTrace)
    (comparison : LocalComparison) (regular : ModelsRegular) (front : WedgeFrontKernel)
    (finite : FiniteCarriers) (isolation : PeriodIsolation) (pole : MirrorPoleReading) :
    EvaluationOf RegularTwoMirror := by
  classical
  intro v hv hshape B L hL hfa n rows hcensus _ K hK carried hcarried hex
  obtain ⟨i, hone, hrow, horbit⟩ :=
    regularCensus hv hshape hL hfa rows hcensus hK carried hcarried hex
  have hsub := carrier_subset hK
  have hcar := (hcarried i).mp (by rw [hone]; exact Finset.mem_singleton_self i)
  obtain ⟨p, q, κ, T, -⟩ := mirrorTriangle_of_row (rows i) hrow
  set A := mirrorFoot v (rows i).ρ (rows i).s with hA
  -- a ray of the carrier that visits the corners
  have hcontact : (rows i).contact = contactSet (A, p, q) := by
    rcases T.corners_of_feasible (rows i).cycle_contact (rows i).cycle_feasible
      (rows i).cycle_clock with h | h
    · rw [PhysicalRow.contact, h]
    · rw [PhysicalRow.contact, h, contactSet, contactSet]
      change convexHull ℝ {A, q, p} = convexHull ℝ {A, p, q}
      rw [pair_comm]
  obtain ⟨tr, htr, htrf, htrp, y₀, hy₀, t₀, t₁, t₂, -, -, -, e₀, e₁, e₂⟩ := hcar
  obtain ⟨vA, vp, vq⟩ := T.corners_mem htrf htrp (htr.trans hcontact) (C := {u | ∃ t, y₀ t = u})
    (by
      intro u hu
      simp only [mem_insert_iff, mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨t₀, e₀⟩
      · exact ⟨t₁, e₁⟩
      · exact ⟨t₂, e₂⟩)
  have inK (w : Path) (hw : w ∈ K) : reversePath w ∈ K := by
    have h := horbit w hw
    have h1 : reversePath w ∈ range (timeShift (reversePath w)) :=
      ⟨0, by
        ext1 u
        rw [timeShift_apply, add_zero]⟩
    rw [h]
    exact Or.inr h1
  obtain ⟨y, hyK, hvis⟩ : ∃ y ∈ K, OrderedVisits y L (A, p, q) := by
    have hper := PeriodicRay.periodic (hsub hy₀)
    rcases ordered_or_flipped hper hL vA vp vq with h | h
    · exact ⟨y₀, hy₀, h⟩
    · exact ⟨reversePath y₀, inK _ hy₀, orderedVisits_flip hper h⟩
  have hyrev : OrderedVisits (reversePath y) L (A, q, p) :=
    orderedVisits_flip (PeriodicRay.periodic (hsub hyK)) hvis
  obtain ⟨e, he⟩ := exists_edgePlacement hv T.ne_ij T.A_i T.A_j
  obtain ⟨xa, hxa, orbit₁⟩ := exists_mirror_orbit_read comparison regular front pole (rows i)
    hrow (Or.inl ⟨rfl, rfl⟩) T T he (hsub hyK) hvis B
  obtain ⟨xb, hxb, orbit₂⟩ := exists_mirror_orbit_read comparison regular front pole (rows i)
    hrow (Or.inr ⟨rfl, rfl⟩) T.swapMirror T he (hsub (inK y hyK)) hyrev B
  obtain ⟨x, hx, hxa', hxb'⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ xa ∧ x ≤ xb :=
    ⟨min xa xb, lt_min hxa hxb, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨r₁, a₁, O₁, c₁, p₁, s₁, ⟨m₁, q₁⟩, A₁, S₁, U₁, place₁, read₁⟩ := orbit₁ x hx hxa'
  obtain ⟨r₂, a₂, O₂, c₂, p₂, s₂, ⟨m₂, q₂⟩, A₂, S₂, -, place₂, read₂⟩ := orbit₂ x hx hxb'
  -- the two orbits cover the carrier
  have ne (c : ℝ) : timeShift O₁.path c ≠ O₂.path := by
    intro h
    have h1 : O₁.path (x + c) = A := by
      have h2 := congrArg (fun z : Path => z x) h
      exact h2.trans A₂
    obtain ⟨m, hm⟩ := U₁ _ h1
    have hc : c = m • L := by
      rw [zsmul_eq_mul]
      linarith
    have hper := PeriodicRay.periodic O₁.mem
    have h3 : O₁.path = O₂.path := by
      rw [← h]
      ext1 u
      rw [timeShift_apply, hc, hper.zsmul m u]
    rw [h3, S₂] at S₁
    have h4 := add_left_cancel S₁
    exact mirrorSides_ne T (smul_right_injective Point hx.ne' h4).symm
  let O : Bool → DirectedOrbit v L := fun β => bif β then O₂ else O₁
  obtain ⟨hfin, hdis, hcomp⟩ := finite v hv hshape L hL hfa.ge
  have cover : OrbitCover K O := by
    refine ⟨?_, ?_, isCompact_other hfin hdis hcomp hK, fun _ hz c => periodicRay_shiftPath hz c⟩
    · have h1 : (⋃ β, range (timeShift (O β).path)) =
          range (timeShift O₁.path) ∪ range (timeShift O₂.path) := by
        ext z
        simp only [mem_iUnion, Bool.exists_bool, mem_union, O, cond_false, cond_true]
      rw [h1, q₁, q₂, range_timeShift_timeShift, range_timeShift_timeShift]
      exact horbit y hyK
    · intro α β hne c
      cases α <;> cases β
      · exact (hne rfl).elim
      · exact ne c
      · intro h
        refine ne (-c) ?_
        change timeShift O₂.path c = O₁.path at h
        rw [← h]
        ext1 u
        simp only [timeShift_apply, neg_add_cancel_right]
      · exact (hne rfl).elim
  let q' : Bool → ℕ := fun β => Bool.rec r₁ r₂ β
  let a' : ∀ β, Fin (q' β + 1) → ℝ := fun β => Bool.rec (motive := fun β => Fin (q' β + 1) → ℝ)
    a₁ a₂ β
  let c' : Bool → ℂ := fun β => bif β then c₂ else c₁
  obtain ⟨δ, ε, η, hδ, hε, hη, heval⟩ := carrier_of_reads cover forbidden hv B hL
    (isolation v hv hshape L hL hfa.ge) (q := q') (a := a')
    (fun β => by cases β <;> assumption) (fun β => by cases β <;> assumption)
    (fun β => by cases β <;> assumption)
    (target := fun β χ k => rowCircle χ L (rows i).row k / 2 +
      c' β * Complex.exp (Complex.I * ((k * L : ℝ) : ℂ)))
    (fun β => by cases β <;> assumption)
  refine ⟨0, δ, ε, η, hδ, hε, hη, fun χ hχ ρ hρ m θ hθ A' hA' =>
    ⟨Polynomial.C (c₁ + c₂), ?_⟩⟩
  have h1 := heval χ hχ ρ hρ m θ hθ A' hA'
  rw [hone]
  convert h1 using 1
  funext k
  simp only [zero_mul, sub_zero, Polynomial.eval_C, Finset.sum_singleton, Fintype.sum_bool, c',
    cond_true, cond_false]
  ring

end HearingTetrahedra.Wave.RowEvaluation
