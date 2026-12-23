import HearingTetrahedra.Wave.RowEvaluation.AltitudeApexTieFront
import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkApexFits
import HearingTetrahedra.Wave.RowEvaluation.EndLink
import HearingTetrahedra.Wave.RowEvaluation.PoleClear
import HearingTetrahedra.Wave.RowEvaluation.EndSectionReading

/-!
# The chain at the apex of the altitude band with one tie

The first gap is the gap through the vertex, with the product model of the cap. Its azimuth is
optical for the sum, so its front has a pole. The later gaps are those of the vertex row. The
chain satisfies the conditions `EndLink.Fits`, for every frame at the base point.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The rest of the phase of the cap gap at an optical azimuth. -/
def apexTieShift (e : Point ≃ᵃⁱ[ℝ] Point) (s : ℝ → ℝ) (δ : ℝ) (p : Point × Dir) : ℝ :=
  twoShift e s δ δ (capMirror e p.1, p.2)

private theorem contDiff_isometry (f : Point ≃ᵃⁱ[ℝ] Point) : ContDiff ℝ ∞ f := by
  have h : (f : Point → Point) = fun z => f.linearIsometryEquiv z + f 0 := by
    funext z
    simpa using f.map_vadd 0 z
  rw [h]
  exact f.linearIsometryEquiv.contDiff.add contDiff_const

theorem contDiff_apexTieShift (e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s)
    (δ : ℝ) : ContDiff ℝ ∞ (apexTieShift e s δ) :=
  (contDiff_two e hs δ δ).2.comp
    (((contDiff_isometry (capMirror e)).comp contDiff_fst).prodMk contDiff_snd)

/-- **The chain at the apex of the altitude band with one tie.** The base point is at the small
distance `x` from the vertex on the ray through it. The front has the reflection of the incoming
placement in the cap and the densities of the opposite sign. -/
theorem exists_apexTieLink (front : WedgeFrontPole) (regular : ModelsRegular)
    {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}
    (R : PhysicalRow v hv L hL) {b c : Face} {e : Point ≃ᵃⁱ[ℝ] Point} {n : Point} {a : ℝ}
    (h : ApexGeometry v hv L hL R b c e n a) (hL2 : L = 2 * FourFacePaths.altitude v b)
    {Y : Path} (hY : Y ∈ rays v L) (Y0 : Y 0 = v b)
    (hsin : Real.sin (Real.pi * (Real.pi / R.row.key.angle)) ≠ 0)
    (hopt : Real.cos (Real.pi / R.row.key.angle *
        (areaFrozenAngle v L hL R.ρ R.row.key -
          (-1) * areaFrozenAngle v L hL R.ρ R.row.key)) =
      Real.cos (Real.pi * (Real.pi / R.row.key.angle)))
    {s : ℝ → ℝ} {T : ℝ} (hs : SmoothCosineBelow s T) (hT : T < 1) (haT : a ^ 2 < T) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x ≤ x₀ → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (model : Fin (r + 1) → WaveModel) (place : Fin (r + 1) → Point ≃ᵃⁱ[ℝ] Point)
        (image : (j : Fin (r + 1)) → (model j).images.Element) (delay : Fin (r + 1) → ℝ)
        (center : Fin (r + 2) → Point) (O : DirectedOrbit v L) (bc : Dir → ℝ) (m : Dir → ℂ),
        ContDiff ℝ ∞ bc ∧ tsupport bc ⊆ Metric.ball ![a, 0, 0] ε ∧ bc =ᶠ[𝓝 ![a, 0, 0]] 1 ∧
        (∀ d, poleCoord (-1) d ≠ 0 → m d =
          twoDensity (Real.pi / R.row.key.angle) (areaFrozenAngle v L hL R.ρ R.row.key)
            (areaFrozenAngle v L hL R.ρ R.row.key) bc d * (poleCoord (-1) d : ℂ)) ∧
        (∀ o : OrthonormalBasis (Fin 3) ℝ Point,
          (EndLink.mk (r := r) ((WaveModel.edgeProduct R.row.key.angle).modes e) (x + x)
            model place image delay center (v b + x • n) o (-1)
            (edgeDir e s (areaFrozenAngle v L hL R.ρ R.row.key))
            (apexTieShift e s (areaFrozenAngle v L hL R.ρ R.row.key))
            (-m) (-poleHalf (-1) bc) (faceMirror v b)).Fits L) ∧
        center 0 = v b + x • n ∧ pathSign model image = -1 ∧
        (∀ l, model l = .free ∨ model l = .image 0) ∧
        O.path 0 = v b + x • n ∧ O.dir = -n ∧
        (∀ l : Fin (r + 1), center l.castSucc = O.path (lateTime L delay l)) ∧
        (∃ d, O.path = timeShift Y d) ∧ O.path x = v b ∧
        HasLinkModels v (Fin.cons (v b + x • n) center) (linkDelay (x + x) delay)
          (linkModels (.edgeProduct R.row.key.angle) model) (linkPlaces e place) ∧
        ∀ z ∈ rays v L, z 0 = O.path 0 →
          (∀ l : Fin (r + 1), z (lateTime L delay l) = O.path (lateTime L delay l)) →
            z = O.path := by
  obtain ⟨x₀, hx₀, hunfold⟩ := h.exists_unfolding hL2 hY Y0
  refine ⟨x₀, hx₀, fun x hx hxx ε hε => ?_⟩
  obtain ⟨r, model, place, image, delay, center, O, unfolds, h0c, hlast, hmotion, hsign, hpos,
    hkind, htotal, hO0, hOdir, hOmarks, hOY, hOx, hmodels, hplace⟩ := hunfold x hx hxx
  obtain ⟨δ, hδ⟩ : ∃ z, z = areaFrozenAngle v L hL R.ρ R.row.key := ⟨_, rfl⟩
  obtain ⟨β, hβk⟩ : ∃ z, z = R.row.key.angle := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ z, z = R.row.key.Q := ⟨_, rfl⟩
  have hQ0 : 0 < Q := hQ ▸ R.row.key.Qpos
  have hsq : a ^ 2 + Q ^ 2 = 1 := hQ ▸ h.square
  have hβ : β ∈ Ioo 0 Real.pi := hβk ▸ ⟨R.row.key.anglePos, R.row.key.angleLt⟩
  have hazi : δ ∈ Ioo 0 β := by
    rw [hδ, hβk]
    exact h.azimuth
  rw [← hδ, ← hβk] at hopt
  rw [← hβk] at hsin
  rw [← hδ, ← hβk]
  rw [← hβk] at hmodels
  have hQr : Real.sqrt (1 - a ^ 2) = Q := by
    rw [show 1 - a ^ 2 = Q ^ 2 by linear_combination -hsq, Real.sqrt_sq hQ0.le]
  have hcoords : e.linearIsometryEquiv n = azimuthParts δ Q 0 a := by
    rw [hδ, hQ]
    exact h.coords
  have hpoint (t : ℝ) : e (v b + t • n) = azimuthParts δ (t * Q) 0 (t * a) := by
    rw [h.placement.apply, add_sub_cancel_left, map_smul, hcoords]
    ext i
    fin_cases i <;> simp [azimuthParts] <;> ring
  have hsa : s (a ^ 2) = Q := by
    rw [hs.2 _ (by rwa [abs_of_nonneg (sq_nonneg a)]), hQr]
  have hν : edgeDir e s δ ![a, 0, 0] = n := by
    have h1 : rayOut s δ ![a, 0, 0] = e.linearIsometryEquiv n := by
      rw [hcoords]
      ext i
      fin_cases i <;> simp [rayOut, azimuthParts, hsa]
    rw [edgeDir, h1, LinearIsometryEquiv.symm_apply_apply]
  -- the later gaps near the pole
  have hstep (t τ : ℝ) :
      (v b + (t + τ) • n) - τ • edgeDir e s δ ![a, 0, 0] = v b + t • n := by
    rw [hν]
    module
  obtain ⟨r₀, hr₀, hin⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ y z : ℝ, |y - a| < r₀ → |z| < r₀ →
      y ^ 2 + z ^ 2 < T := by
    have hO : IsOpen {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < T} :=
      isOpen_lt (by fun_prop) continuous_const
    have h0 : (a, (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < T} := by
      change a ^ 2 + 0 ^ 2 < T
      rwa [zero_pow two_ne_zero, add_zero]
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hO _ h0
    refine ⟨r₀, hr₀, fun y z hy hz => hball (a := (y, z)) ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt hy hz
  let ρ₀ := r₀ / 6
  have hρ₀ : 0 < ρ₀ := by positivity
  have hlt : ρ₀ < r₀ := by simp only [ρ₀]; linarith
  have hd1 (d : Dir) (hd : d ∈ poleBox ![a, 0, 0] ρ₀) : |d 0 - a| < r₀ ∧ |d 1| < r₀ := by
    refine ⟨hd.1.trans_lt hlt, ?_⟩
    have h2 : |d 1 - 0| ≤ ρ₀ := hd.2.1
    rw [sub_zero] at h2
    exact h2.trans_lt hlt
  have hν2 : ∀ d d' : Dir, d 0 = d' 0 → d 1 = d' 1 → edgeDir e s δ d = edgeDir e s δ d' := by
    intro d d' h2 h3
    rw [edgeDir, edgeDir, rayOut, rayOut, h2, h3]
  obtain ⟨ρ, R', hρ, hR, hle, hclear⟩ := exists_pathClear_pole (a := ![a, 0, 0]) (τ := -1)
    (z₁ := v b + x • n) (P := fun t => v b + t • n) (M := apexTieShift e s δ) hρ₀
    (contDiff_two e hs.1 δ δ).1.continuous hν2 hstep (fun t ht u hu d hd hc => by
      obtain ⟨p1, p2, p3⟩ := hasParts_azimuthParts δ (u * Q) 0 (u * a)
      rw [← hpoint u] at p1 p2 p3
      obtain ⟨q1, q2, q3⟩ := hasParts_azimuthParts δ (x * Q) 0 (-(x * a))
      have hz : e (capMirror e (v b + x • n)) = azimuthParts δ (x * Q) 0 (-(x * a)) := by
        rw [apply_capMirror, hpoint, flipCoord_azimuthParts]
      rw [← hz] at q1 q2 q3
      obtain ⟨k1, k2⟩ := hd1 d hd
      have k3 : |poleChart (-1) t d 2| < r₀ := by
        have k4 : |poleChart (-1) t d 2| = |d 1 - t * d 2| := by
          change |(-1) * (d 1 - t * d 2)| = _
          rw [neg_one_mul, abs_neg]
        have k5 : |d 1| ≤ ρ₀ := by
          have h2 : |d 1 - 0| ≤ ρ₀ := hd.2.1
          rwa [sub_zero] at h2
        have k6 : |t * d 2| ≤ ρ₀ * 4 := by
          rw [abs_mul, abs_of_nonneg ht.1]
          exact mul_le_mul ht.2 hd.2.2 (abs_nonneg _) hρ₀.le
        rw [k4]
        have k7 := abs_sub (d 1) (t * d 2)
        simp only [ρ₀] at k5 k6
        linarith
      have hc' : fderiv ℝ (dirPhase (edgeDir e s δ) (poleShift (-1) t (twoShift e s δ δ))
          (v b + u • n) (capMirror e (v b + x • n))) d = 0 := hc
      obtain ⟨m1, m2⟩ := pole_critical e hs hT (Or.inr rfl) (a₀ := a)
        (mul_pos hx hQ0) (mul_pos hu hQ0) (haT.trans hT) p1 p2 q1 q2
        (by
          rw [p3, q3, hQr]
          field_simp
          ring) t (hin _ _ k1 k2) (hin _ _ k1 k3) hc'
      exact hν2 _ _ m1 m2) hx unfolds
  -- the front of the cap gap
  obtain ⟨p1, p2, p3⟩ := hasParts_azimuthParts δ (x * Q) 0 (x * a)
  rw [← hpoint x] at p1 p2 p3
  have hh : e (v b + x • n) 2 + e (v b + x • n) 2 = (x + x) * a := by
    rw [p3]
    ring
  have hxa : 0 < e (v b + x • n) 2 := p3 ▸ mul_pos hx h.axial
  obtain ⟨ρ₁, bc, m, δ₁, t₁, hδ₁, ht₁, w1, w2, w3, b1, b2, b3, n1, n2, n3, m1, m2, hf⟩ :=
    exists_hasFront_apexCapPole front regular hβ hsin hazi hazi (Or.inr rfl) hopt e hs hT
      haT (X := x * Q) (Y := x * Q) (ℓ := x + x) (mul_pos hx hQ0) (mul_pos hx hQ0) p1 p2 p1 p2
      hxa hxa
      (by
        rw [hh]
        have h2 : (x * Q + x * Q) ^ 2 + ((x + x) * a) ^ 2 = (x + x) ^ 2 := by
          linear_combination (x + x) ^ 2 * hsq
        rw [h2, Real.sqrt_sq (by linarith)])
      (by rw [hh, mul_div_cancel_left₀ _ (by linarith : x + x ≠ 0)]) (lt_min hε hρ)
  have hunit (d : Dir) (hd : d ∈ poleBox ![a, 0, 0] ρ) :
      ∀ᶠ d' in 𝓝 d, ‖edgeDir e s δ d'‖ = 1 := by
    obtain ⟨k1, k2⟩ := hd1 d (poleBox_mono _ hle hd)
    have k3 : IsOpen {w : Dir | w 0 ^ 2 + w 1 ^ 2 < T} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [k3.mem_nhds (hin _ _ k1 k2)] with w hw
    rw [edgeDir, LinearIsometryEquiv.norm_map]
    exact norm_rayOut_below hs hT _ hw
  have hpath (t : ℝ) (ht : t ∈ Icc 0 ρ) : PathClear (poleBox ![a, 0, 0] ρ) R' (v b + x • n)
      (r + 1) model place image delay center (edgeDir e s δ)
      (poleShift (-1) t (apexTieShift e s δ)) := by
    have h2 := hclear t ⟨ht.1, ht.2.trans hle⟩
    obtain ⟨h3, h4⟩ := RetracedRay.pull_refl (edgeDir e s δ)
      (poleShift (-1) t (apexTieShift e s δ))
    rwa [h3, h4] at h2
  have hcoord : poleCoord (-1) ![a, 0, 0] = 0 := by
    change (0 : ℝ) - (-1) * 0 = 0
    ring
  refine ⟨r, model, place, image, delay, center, O, bc, m, b1,
    b2.trans (Metric.ball_subset_ball (min_le_left _ _)), b3, n1, fun o => ?_, h0c, hsign, hkind,
    hO0,
    hOdir, hOmarks, hOY, hOx, hmodels, hplace⟩
  exact
    { regular := regular (.edgeProduct β) hβ e
      front := ⟨ρ₁, w1, w2, ⟨t₁, ht₁, w3⟩, δ₁, hδ₁, by
        change HasFront _ _ (poleKernel (-1) (edgeDir e s δ)
          (fun p => twoShift e s δ δ (capMirror e p.1, p.2)) (-m) (-poleHalf (-1) bc))
          (center 0) (v b + x • n) δ₁
        rw [h0c]
        exact hf⟩
      sign_eq := Or.inr rfl
      dir_smooth := (contDiff_two e hs.1 δ δ).1
      shift_smooth := contDiff_apexTieShift e hs.1 δ
      dir_two := hν2
      numer_smooth := n2.neg
      plane_smooth := m1.neg
      clear := by
        refine ⟨![a, 0, 0], ρ, R', hρ, hR, hcoord, ?_, ?_, hunit, hpath⟩
        · change tsupport (-m) ⊆ _
          rw [tsupport_neg]
          exact n3.trans (Metric.closedBall_subset_closedBall (min_le_right _ _))
        · change tsupport (-poleHalf (-1) bc) ⊆ _
          rw [tsupport_neg]
          exact m2.trans (Metric.closedBall_subset_closedBall (min_le_right _ _))
      returns := hlast
      turn_eq := hmotion
      first_pos := add_pos hx hx
      delay_pos := hpos
      total := htotal }

/-- **Tight sections at the apex are read by the chain at the apex.** The first gap has the
product model of the cap. The numerator and the density on the hyperplane of the pole belong to a
cutoff in the directions with arbitrarily small support about the direction of the ray. -/
theorem exists_apexTieReading (front : WedgeFrontPole) (regular : ModelsRegular)
    (comparison : LocalComparison) (forbidden : ForbiddenTrace)
    {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}
    (R : PhysicalRow v hv L hL) {b c : Face} {e : Point ≃ᵃⁱ[ℝ] Point} {n : Point} {a : ℝ}
    (h : ApexGeometry v hv L hL R b c e n a) (hL2 : L = 2 * FourFacePaths.altitude v b)
    {Y : Path} (hY : Y ∈ rays v L) (Y0 : Y 0 = v b)
    (hsin : Real.sin (Real.pi * (Real.pi / R.row.key.angle)) ≠ 0)
    (hopt : Real.cos (Real.pi / R.row.key.angle *
        (areaFrozenAngle v L hL R.ρ R.row.key -
          (-1) * areaFrozenAngle v L hL R.ρ R.row.key)) =
      Real.cos (Real.pi * (Real.pi / R.row.key.angle)))
    (hiso : ∃ ε : ℝ, 0 < ε ∧ IsolatedPeriod v L ε) (hcomp : IsCompact (rays v L))
    {s : ℝ → ℝ} {T : ℝ} (hs : SmoothCosineBelow s T) (hT : T < 1) (haT : a ^ 2 < T)
    (B : DirichletEigenbasis (tetrahedronInterior v)) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x ≤ x₀ → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (model : Fin (r + 1) → WaveModel) (place : Fin (r + 1) → Point ≃ᵃⁱ[ℝ] Point)
        (image : (j : Fin (r + 1)) → (model j).images.Element) (delay : Fin (r + 1) → ℝ)
        (center : Fin (r + 2) → Point) (O : DirectedOrbit v L) (bc : Dir → ℝ) (m : Dir → ℂ),
        ContDiff ℝ ∞ bc ∧ tsupport bc ⊆ Metric.ball ![a, 0, 0] ε ∧ bc =ᶠ[𝓝 ![a, 0, 0]] 1 ∧
        (∀ d, poleCoord (-1) d ≠ 0 → m d =
          twoDensity (Real.pi / R.row.key.angle) (areaFrozenAngle v L hL R.ρ R.row.key)
            (areaFrozenAngle v L hL R.ρ R.row.key) bc d * (poleCoord (-1) d : ℂ)) ∧
        O.path 0 = v b + x • n ∧ O.dir = -n ∧ (∃ d, O.path = timeShift Y d) ∧ O.path x = v b ∧
        ∀ o : OrthonormalBasis (Fin 3) ℝ Point,
          let D := EndLink.mk (r := r) ((WaveModel.edgeProduct R.row.key.angle).modes e) (x + x)
            model place image delay center (v b + x • n) o (-1)
            (edgeDir e s (areaFrozenAngle v L hL R.ρ R.row.key))
            (apexTieShift e s (areaFrozenAngle v L hL R.ρ R.row.key))
            (-m) (-poleHalf (-1) bc) (faceMirror v b)
          D.Fits L ∧ D.ReadsSections v L O.path B := by
  obtain ⟨x₀, hx₀, hlink⟩ :=
    exists_apexTieLink front regular R h hL2 hY Y0 hsin hopt hs hT haT
  refine ⟨x₀, hx₀, fun x hx hxx ε hε => ?_⟩
  obtain ⟨r, model, place, image, delay, center, O, bc, m, h1, h2, h3, h4, hfits, -, -, hkind,
    hO0,    hOdir, hOmarks, hOY, hOx, hmodels, hplace⟩ := hlink x hx hxx ε hε
  refine ⟨r, model, place, image, delay, center, O, bc, m, h1, h2, h3, h4, hO0, hOdir, hOY,
    hOx, fun o => ⟨hfits o, ?_⟩⟩
  have hvalid (j : Fin (r + 1)) : (model j).Valid := by
    rcases hkind j with h' | h' <;> rw [h'] <;> trivial
  exact (hfits o).readsSections hv comparison regular forbidden
    (W₀ := .edgeProduct R.row.key.angle) ⟨R.row.key.anglePos, R.row.key.angleLt⟩ hvalid
    (e₀ := e) rfl hmodels hiso hcomp hO0 hOmarks hplace B

end HearingTetrahedra.Wave.RowEvaluation
