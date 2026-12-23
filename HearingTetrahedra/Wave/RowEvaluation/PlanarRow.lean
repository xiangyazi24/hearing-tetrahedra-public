import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPolygon
import HearingTetrahedra.Wave.OrbitCover.PlanarCoverOrientation
import HearingTetrahedra.Wave.OrbitCover.PlanarRowCoverCensus
import HearingTetrahedra.Wave.RowEvaluation.PlanarFaceRayUnique
import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkAssembly
import HearingTetrahedra.Wave.RowEvaluation.RetracedCarrier

/-!
# The evaluation of the carriers of planar rows from the read of one direction

The carrier of a planar row consists of the time shifts of the ray of its closed triangle and of
the reverse ray. Both directions are rays of triangles of the same form, so the read of one
direction of such a ray evaluates the carrier.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Dirichlet
open HearingTetrahedra.FirstActive PlanarHingeConfig
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The read of one direction of a planar ray.** For the ray of the triangle of a planar row,
with the base point shortly before the first corner, the Dirichlet trace near the orbit reads the
directed planar section, with marks that include two times on every side. -/
def PlanarDirectionRead : Prop :=
  ∀ (v : Fin 4 → Point) (_hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (B : DirichletEigenbasis (tetrahedronInterior v)) (L : ℝ) (_hL : 0 < L),
      firstActive v = (L : WithTop ℝ) →
      ∀ (a b c d : Face) (X Y Z : Point) (e : Point ≃ᵃⁱ[ℝ] Point) (Q σ : ℝ) (u u₁ w : Point)
        (l₁ l₂ l₃ : ℝ) (row : Row), PlanarRow row → dihedral v a b = row.key.angle →
        Q = row.key.Q → PlanarTriangle v a b c d X Y Z L e Q σ u u₁ w l₁ l₂ l₃ →
          ∃ x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ → ∀ O : DirectedOrbit v L,
            O.dir = w → O.path 0 = X - x • w →
            (∀ t ∈ Icc 0 l₁, O.path (x + t) = X + t • u) →
            (∀ t ∈ Icc 0 l₂, O.path (x + l₁ + t) = Y + t • u₁) →
            (∀ t ∈ Icc 0 (l₃ - x), O.path (x + l₁ + l₂ + t) = Z + t • w) →
              ∃ (q : ℕ) (dl : Fin (q + 1) → ℝ), (∀ l, 0 < dl l) ∧ ∑ l, dl l < L ∧
                (∀ t ∈ ({2 * x, l₁, l₁ + 2 * x, l₁ + l₂, l₁ + l₂ + 2 * x} : Set ℝ),
                  ∃ l, lateTime L dl l = t) ∧
                  OrbitRead B O dl (planarDirectedSection row L)

variable {v : Fin 4 → Point} {a b c d : Face} {X Y Z : Point} {L : ℝ}
  {e : Point ≃ᵃⁱ[ℝ] Point} {Q σ : ℝ} {u u₁ w : Point} {l₁ l₂ l₃ : ℝ}

/-- The base point of the orbit lies before the first corner on the incoming side. -/
theorem planar_orbit (T : PlanarTriangle v a b c d X Y Z L e Q σ u u₁ w l₁ l₂ l₃)
    {γ : Path} (hγ : γ ∈ rays v L) (s₁ : ∀ t ∈ Icc 0 l₁, γ t = X + t • u)
    (s₂ : ∀ t ∈ Icc 0 l₂, γ (l₁ + t) = Y + t • u₁)
    (s₃ : ∀ t ∈ Icc 0 l₃, γ (l₁ + l₂ + t) = Z + t • w)
    (least : ∀ t ∈ Ioo 0 L, timeShift γ t ≠ γ) {x : ℝ} (hx : 0 < x) (hx₃ : 2 * x < l₃) :
    ∃ O : DirectedOrbit v L, O.path = timeShift γ (-x) ∧ O.dir = w ∧ O.path 0 = X - x • w ∧
      (∀ t ∈ Icc 0 l₁, O.path (x + t) = X + t • u) ∧
      (∀ t ∈ Icc 0 l₂, O.path (x + l₁ + t) = Y + t • u₁) ∧
      (∀ t ∈ Icc 0 l₃, O.path (x + l₁ + l₂ + t) = Z + t • w) := by
  have per := PeriodicRay.periodic hγ
  have value (t : ℝ) : timeShift γ (-x) t = γ (t - x) := by
    rw [timeShift_apply, ← sub_eq_add_neg]
  have near (r : ℝ) (hr : |r| < x) : timeShift γ (-x) r = Z + (l₃ + r - x) • w := by
    have h := abs_lt.mp hr
    rw [value, ← per, show r - x + L = l₁ + l₂ + (l₃ + r - x) by rw [← T.length]; ring]
    exact s₃ _ ⟨by linarith [h.1], by linarith [h.2]⟩
  have zero : timeShift γ (-x) 0 = Z + (l₃ - x) • w := by
    rw [near 0 (by rwa [abs_zero]), add_zero]
  have back : Z + (l₃ - x) • w = X - x • w := by
    conv_rhs => rw [T.side₃]
    rw [add_sub_assoc, ← sub_smul]
  have shifts (c₀ t : ℝ) (h : timeShift (timeShift γ (-x)) t = timeShift γ (-x))
      (hc : c₀ = t) : timeShift γ c₀ = γ := by
    ext1 r
    have h1 := DFunLike.congr_fun h (r + x)
    rw [timeShift_apply, value, value, add_sub_cancel_right] at h1
    rw [timeShift_apply, hc, ← h1]
    congr 1
    ring
  refine ⟨{ path := timeShift γ (-x)
            dir := w
            radius := x
            mem := periodicRay_shiftPath hγ (-x)
            norm_dir := T.norm_w
            radius_pos := hx
            straight := fun r hr => ?_
            least := fun t ht h => least t ht (shifts t t h rfl) },
    rfl, rfl, zero.trans back, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [near r hr, zero, add_assoc, ← add_smul]
    congr 2
    ring
  · change timeShift γ (-x) (x + t) = _
    rw [value, add_sub_cancel_left]
    exact s₁ t ht
  · change timeShift γ (-x) (x + l₁ + t) = _
    rw [value, show x + l₁ + t - x = l₁ + t by ring]
    exact s₂ t ht
  · change timeShift γ (-x) (x + l₁ + l₂ + t) = _
    rw [value, show x + l₁ + l₂ + t - x = l₁ + l₂ + t by ring]
    exact s₃ t ht

/-- A carrier of a planar triangle contains a ray that starts at the first corner and runs along
the three sides, and both chronological orders are its two directions. -/
theorem exists_triangle_ray (C : PlanarHingeCertificate v a b c d X Y Z)
    (T : PlanarTriangle v a b c d X Y Z L e Q σ u u₁ w l₁ l₂ l₃) {K : Set Path} (hK : K ∈ carriers v L)
    (hcar : Carries v L K (contactSet (X, Y, Z)))
    (hrange : ∀ y ∈ K, K = range (timeShift y) ∪ range (timeShift (reversePath y))) :
    ∃ γ : Path, γ ∈ rays v L ∧ (∀ t ∈ Icc 0 l₁, γ t = X + t • u) ∧
      (∀ t ∈ Icc 0 l₂, γ (l₁ + t) = Y + t • u₁) ∧
      (∀ t ∈ Icc 0 l₃, γ (l₁ + l₂ + t) = Z + t • w) ∧
      K = range (timeShift γ) ∪ range (timeShift (reversePath γ)) := by
  obtain ⟨y, hy, s, t, r, hst, htr, hrs, hs, word, len⟩ := carries_planar_witness C hK hcar
  have ray : y ∈ rays v L := carrier_subset hK hy
  have pery := PeriodicRay.periodic ray
  have shift_range (z : Path) (c₀ : ℝ) : range (timeShift (timeShift z c₀)) =
      range (timeShift z) := by
    have h (c₁ : ℝ) : timeShift (timeShift z c₀) c₁ = timeShift z (c₁ + c₀) := by
      ext1 q
      rw [timeShift_apply, timeShift_apply, timeShift_apply, add_assoc]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨c₁, rfl⟩
      exact ⟨_, (h c₁).symm⟩
    · rintro _ ⟨c₁, rfl⟩
      exact ⟨c₁ - c₀, by rw [h, sub_add_cancel]⟩
  have rev_shift (z : Path) (c₀ : ℝ) :
      reversePath (timeShift z c₀) = timeShift (reversePath z) (-c₀) := by
    ext1 q
    change z (-q + c₀) = z (-(q + -c₀))
    congr 1
    ring
  have rev_rev (z : Path) : reversePath (reversePath z) = z := by
    ext1 q
    change z (- -q) = z q
    rw [neg_neg]
  -- a ray with the corners in the order of the triangle
  obtain ⟨γ, t₁, t₂, γray, γrange, h1, h12, h2, g0, g1, g2⟩ :
      ∃ (γ : Path) (t₁ t₂ : ℝ), γ ∈ rays v L ∧
        K = range (timeShift γ) ∪ range (timeShift (reversePath γ)) ∧ 0 < t₁ ∧ t₁ < t₂ ∧
          t₂ < L ∧ γ 0 = X ∧ γ t₁ = Y ∧ γ t₂ = Z := by
    rcases word with ⟨ht, hr⟩ | ⟨ht, hr⟩
    · refine ⟨timeShift y s, t - s, r - s, periodicRay_shiftPath ray s, ?_, by linarith,
        by linarith, by linarith, ?_, ?_, ?_⟩
      · rw [rev_shift, shift_range, shift_range]
        exact hrange y hy
      · rw [timeShift_apply, zero_add, hs]
      · rw [timeShift_apply, sub_add_cancel, ht]
      · rw [timeShift_apply, sub_add_cancel, hr]
    · refine ⟨timeShift (reversePath y) (-s), s - r + L, s - t + L,
        periodicRay_shiftPath (periodicRay_reversePath ray) (-s), ?_, by linarith, by linarith,
        by linarith, ?_, ?_, ?_⟩
      · rw [rev_shift, shift_range, shift_range, rev_rev, union_comm]
        exact hrange y hy
      · change y (-(0 + -s)) = X
        rw [zero_add, neg_neg, hs]
      · change y (-(s - r + L + -s)) = Y
        rw [show -(s - r + L + -s) = r - L by ring, pery.sub_eq, hr]
      · change y (-(s - t + L + -s)) = Z
        rw [show -(s - t + L + -s) = t - L by ring, pery.sub_eq, ht]
  have pγ := PeriodicRay.periodic γray
  have gL : γ L = X := by
    rw [← g0, ← pγ 0, zero_add]
  have lip := lipschitz_of_periodicRay γray
  have bound (p q : ℝ) (h : p ≤ q) : dist (γ p) (γ q) ≤ q - p := by
    refine (lip.dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  have length (A B q : Point) (l : ℝ) (h : B = A + l • q) (hq : ‖q‖ = 1) (hl : 0 < l) :
      dist A B = l := by
    rw [h, dist_self_add_right, norm_smul, hq, mul_one, Real.norm_of_nonneg hl.le]
  have d1 := length X Y u l₁ T.side₁ T.norm_u T.pos₁
  have d2 := length Y Z u₁ l₂ T.side₂ T.norm_u₁ T.pos₂
  have d3 := length Z X w l₃ T.side₃ T.norm_w T.pos₃
  have b1 := bound 0 t₁ h1.le
  have b2 := bound t₁ t₂ h12.le
  have b3 := bound t₂ L h2.le
  rw [g0, g1, d1, sub_zero] at b1
  rw [g1, g2, d2] at b2
  rw [g2, gL, d3] at b3
  have hL := T.length
  have e1 : t₁ = l₁ := by linarith
  have e2 : t₂ = l₁ + l₂ := by linarith
  have q₁ := ray_side γray (s := 0) (t := l₁) (A := X) (q := u) T.pos₁ T.norm_u g0
    (by rw [sub_zero, ← e1, g1, e1, T.side₁])
  have q₂ := ray_side γray (s := l₁) (t := l₁ + l₂) (A := Y) (q := u₁)
    (by linarith [T.pos₂]) T.norm_u₁ (by rw [← e1, g1])
    (by rw [add_sub_cancel_left, ← e2, g2, T.side₂])
  have q₃ := ray_side γray (s := l₁ + l₂) (t := L) (A := Z) (q := w)
    (by linarith [T.pos₃]) T.norm_w (by rw [← e2, g2])
    (by rw [gL, show L - (l₁ + l₂) = l₃ by rw [← hL]; ring, ← T.side₃])
  refine ⟨γ, γray, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, γrange⟩
  · rw [q₁ p hp, sub_zero]
  · rw [q₂ _ ⟨by linarith [hp.1], by linarith [hp.2]⟩, add_sub_cancel_left]
  · rw [q₃ _ ⟨by linarith [hp.1], by linarith [hp.2]⟩, add_sub_cancel_left]

/-- **The reads of the two directions of a planar ray** follow from the read of one direction. -/
theorem planarOrbitReads (read : PlanarDirectionRead) : PlanarOrbitReads := by
  intro v hv hshape B L hL hfa n rows census i hrow K hK hcar hrange
  obtain ⟨a, b, c, d, X, Y, Z, C, hset⟩ :=
    planarCensusHull v hv hshape L hL hfa n rows census i hrow
  rw [hset] at hcar
  have per : trianglePerimeter (X, Y, Z) = L := by
    obtain ⟨y, -, s, t, r, -, -, -, hs, word, len⟩ := carries_planar_witness C hK hcar
    rcases word with ⟨ht, hr⟩ | ⟨ht, hr⟩
    · rw [hs, ht, hr] at len
      exact len
    · rw [hs, ht, hr, dist_comm X Z, dist_comm Z Y, dist_comm Y X] at len
      rw [← len]
      simp only [trianglePerimeter]
      ring
  obtain ⟨hβ, hQ⟩ := planar_row_numbers (rows i) C hset
  obtain ⟨e, Q, σ, u, u₁, w, l₁, l₂, l₃, T⟩ := exists_planarTriangle C per
  have hQ' : Q = (rows i).row.key.Q := T.Q_eq.trans hQ
  have T' := T.reverse
  obtain ⟨γ, γray, s₁, s₂, s₃, hKγ⟩ := exists_triangle_ray C T hK hcar hrange
  -- the reverse direction
  have pγ := PeriodicRay.periodic γray
  have hlen := T.length
  have γ'ray : reversePath γ ∈ rays v L := periodicRay_reversePath γray
  have rv (t : ℝ) (s : ℝ) (h : s = -t + L) : reversePath γ t = γ s := by
    change γ (-t) = γ s
    rw [h, pγ]
  have r₁ : ∀ t ∈ Icc 0 l₃, reversePath γ t = X + t • (-w) := by
    intro t ht
    rw [rv t (l₁ + l₂ + (l₃ - t)) (by rw [← hlen]; ring),
      s₃ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, T.side₃]
    module
  have r₂ : ∀ t ∈ Icc 0 l₂, reversePath γ (l₃ + t) = Z + t • (-u₁) := by
    intro t ht
    rw [rv (l₃ + t) (l₁ + (l₂ - t)) (by rw [← hlen]; ring),
      s₂ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, T.side₂]
    module
  have r₃ : ∀ t ∈ Icc 0 l₁, reversePath γ (l₃ + l₂ + t) = Y + t • (-u) := by
    intro t ht
    rw [rv (l₃ + l₂ + t) (l₁ - t) (by rw [← hlen]; ring),
      s₁ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, T.side₁]
    module
  -- the triangle is not traversed by a shorter time, and the two directions differ
  obtain ⟨oppX, oppY, oppZ⟩ := planar_hinge_opposite_sides C
  have g0 : γ 0 = X := by rw [s₁ 0 ⟨le_rfl, T.pos₁.le⟩, zero_smul, add_zero]
  have g1 : γ l₁ = Y := by rw [s₁ l₁ ⟨T.pos₁.le, le_rfl⟩, ← T.side₁]
  have g2 : γ (l₁ + l₂) = Z := by rw [s₂ l₂ ⟨T.pos₂.le, le_rfl⟩, ← T.side₂]
  have lens : dist (γ 0) (γ l₁) + dist (γ l₁) (γ (l₁ + l₂)) + dist (γ (l₁ + l₂)) (γ 0) = L := by
    rw [g0, g1, g2]
    exact per
  have hab : (0 : ℝ) < l₁ := T.pos₁
  have hbc : l₁ < l₁ + l₂ := by linarith [T.pos₂]
  have hca : l₁ + l₂ < 0 + L := by linarith [T.pos₃]
  have least : ∀ t ∈ Ioo 0 L, timeShift γ t ≠ γ := fun t ht =>
    no_shorter_shift_of_triangle γray hab hbc hca lens (by rwa [g0, g1, g2]) ht
  have other := reverse_not_shift_of_triangle (lipschitz_of_periodicRay γray) pγ hab hbc hca lens
    (by rwa [g0, g1, g2]) (by rwa [g0, g1, g2]) (by rwa [g0, g1, g2])
  have least' : ∀ t ∈ Ioo 0 L, timeShift (reversePath γ) t ≠ reversePath γ := by
    intro t ht h
    refine least t ht ?_
    ext1 q
    have h1 := DFunLike.congr_fun h (-(q + t))
    change γ (-(-(q + t) + t)) = γ (- -(q + t)) at h1
    rw [timeShift_apply, ← neg_neg (q + t), ← h1]
    congr 1
    ring
  -- the base points
  obtain ⟨x₁, hx₁, read₁⟩ := read v hv hshape B L hL hfa a b c d X Y Z e Q σ u u₁ w l₁ l₂ l₃
    (rows i).row hrow hβ hQ' T
  obtain ⟨x₂, hx₂, read₂⟩ := read v hv hshape B L hL hfa a b d c X Z Y e Q (-σ) (-w) (-u₁) (-u)
    l₃ l₂ l₁ (rows i).row hrow hβ hQ' T'
  obtain ⟨x, hx, xx₁, xx₂, q₁, q₂, q₃⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ x₁ ∧ x ≤ x₂ ∧ 4 * x < l₁ ∧
      4 * x < l₂ ∧ 4 * x < l₃ := by
    refine ⟨min x₁ (min x₂ (min (l₁ / 8) (min (l₂ / 8) (l₃ / 8)))), ?_, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_, ?_, ?_⟩
    · simp only [lt_min_iff]
      exact ⟨hx₁, hx₂, by linarith [T.pos₁], by linarith [T.pos₂], by linarith [T.pos₃]⟩
    all_goals
      have h := (min_le_right x₁ _).trans (min_le_right x₂
        (min (l₁ / 8) (min (l₂ / 8) (l₃ / 8))))
    · linarith [h.trans (min_le_left _ _), T.pos₁]
    · linarith [h.trans ((min_le_right _ _).trans (min_le_left _ _)), T.pos₂]
    · linarith [h.trans ((min_le_right _ _).trans (min_le_right _ _)), T.pos₃]
  obtain ⟨O₁, p₁, dir₁, base₁, a₁, a₂, a₃⟩ :=
    planar_orbit T γray s₁ s₂ s₃ least hx (by linarith)
  obtain ⟨O₂, p₂, dir₂, base₂, b₁, b₂, b₃⟩ :=
    planar_orbit T' γ'ray r₁ r₂ r₃ least' hx (by linarith)
  obtain ⟨n₁, dl₁, pos₁, sum₁, marks₁, orbit₁⟩ := read₁ x hx xx₁ O₁ dir₁ base₁ a₁ a₂
    (fun t ht => a₃ t ⟨ht.1, ht.2.trans (by linarith)⟩)
  obtain ⟨n₂, dl₂, pos₂, sum₂, marks₂, orbit₂⟩ := read₂ x hx xx₂ O₂ dir₂ base₂ b₁ b₂
    (fun t ht => b₃ t ⟨ht.1, ht.2.trans (by linarith)⟩)
  -- the cover of the carrier
  have cover : OrbitCover K (fun β : Bool => bif β then O₂ else O₁) := by
    obtain ⟨hfin, hdis, hcomp⟩ := finiteCarriers v hv hshape L hL hfa.ge
    have range_shift (z : Path) (c₀ : ℝ) : range (timeShift (timeShift z c₀)) =
        range (timeShift z) := by
      have h (c₁ : ℝ) : timeShift (timeShift z c₀) c₁ = timeShift z (c₁ + c₀) := by
        ext1 q
        rw [timeShift_apply, timeShift_apply, timeShift_apply, add_assoc]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨c₁, rfl⟩
        exact ⟨_, (h c₁).symm⟩
      · rintro _ ⟨c₁, rfl⟩
        exact ⟨c₁ - c₀, by rw [h, sub_add_cancel]⟩
    have differ (c₀ : ℝ) : timeShift O₁.path c₀ ≠ O₂.path := by
      intro h
      apply other c₀
      ext1 q
      have h1 := DFunLike.congr_fun h (q + x)
      rw [p₁, p₂] at h1
      change γ (q + x + c₀ + -x) = γ (-(q + x + -x)) at h1
      change γ (q + c₀) = γ (-q)
      rw [show q + c₀ = q + x + c₀ + -x by ring, h1]
      congr 1
      ring
    exact
      { eq := by
          rw [hKγ]
          ext z
          simp only [mem_union, mem_iUnion, Bool.exists_bool, cond_false, cond_true, p₁, p₂,
            range_shift]
        disjoint := by
          intro β₁ β₂ hne c₀ h
          cases β₁ <;> cases β₂
          · exact hne rfl
          · exact differ c₀ h
          · refine differ (-c₀) ?_
            ext1 q
            have h1 := DFunLike.congr_fun h (q - c₀)
            change O₂.path (q - c₀ + c₀) = O₁.path (q - c₀) at h1
            rw [sub_add_cancel] at h1
            rw [timeShift_apply, ← sub_eq_add_neg, h1]
          · exact hne rfl
        rest := isCompact_other hfin hdis hcomp hK
        shift := fun y hy c₀ => periodicRay_shiftPath hy c₀ }
  -- the marks determine the two rays
  have unique {a' b' c' d' : Face} {X' Y' Z' : Point} {e' : Point ≃ᵃⁱ[ℝ] Point} {σ' : ℝ}
      {v₁ v₂ v₃ : Point} {m₁ m₂ m₃ : ℝ}
      (T₀ : PlanarTriangle v a' b' c' d' X' Y' Z' L e' Q σ' v₁ v₂ v₃ m₁ m₂ m₃)
      (h₁ : 4 * x < m₁) (h₂ : 4 * x < m₂) (h₃ : 4 * x < m₃) (O : DirectedOrbit v L)
      (c₁ : ∀ t ∈ Icc 0 m₁, O.path (x + t) = X' + t • v₁)
      (c₂ : ∀ t ∈ Icc 0 m₂, O.path (x + m₁ + t) = Y' + t • v₂)
      (c₃ : ∀ t ∈ Icc 0 m₃, O.path (x + m₁ + m₂ + t) = Z' + t • v₃)
      {n' : ℕ} {dl : Fin (n' + 1) → ℝ}
      (marks : ∀ t ∈ ({2 * x, m₁, m₁ + 2 * x, m₁ + m₂, m₁ + m₂ + 2 * x} : Set ℝ),
        ∃ l, lateTime L dl l = t) :
      ∀ y ∈ rays v L, y 0 = O.path 0 →
        (∀ l, y (lateTime L dl l) = O.path (lateTime L dl l)) → y = O.path := by
    intro y hy h0 hl
    have at_mark : ∀ t ∈ ({2 * x, m₁, m₁ + 2 * x, m₁ + m₂, m₁ + m₂ + 2 * x} : Set ℝ),
        y t = O.path t := by
      intro t ht
      obtain ⟨l, hl'⟩ := marks t ht
      rw [← hl']
      exact hl l
    exact T₀.ray_unique hx h₁ h₂ h₃ O.mem hy c₁ c₂ c₃ h0 (at_mark _ (by simp))
      (at_mark _ (by simp)) (at_mark _ (by simp)) (at_mark _ (by simp)) (at_mark _ (by simp))
  refine ⟨fun β => bif β then O₂ else O₁, fun β => bif β then n₂ else n₁,
    fun β => Bool.rec (motive := fun β => Fin ((bif β then n₂ else n₁) + 1) → ℝ) dl₁ dl₂ β,
    cover, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _) l
    exacts [pos₁ l, pos₂ l]
  · rintro (_ | _)
    exacts [sum₁, sum₂]
  · rintro (_ | _)
    · exact unique T q₁ q₂ q₃ O₁ a₁ a₂ a₃ marks₁
    · exact unique T' q₃ q₂ q₁ O₂ b₁ b₂ b₃ marks₂
  · rintro (_ | _)
    exacts [orbit₁, orbit₂]

/-- **Evaluation of the carriers of planar rows**, from the read of one direction. -/
theorem evaluationOf_planarRow_of_direction (read : PlanarDirectionRead) :
    EvaluationOf PlanarRow :=
  evaluationOf_planarRow_of_orbitReads (planarOrbitReads read)

end HearingTetrahedra.Wave.RowEvaluation
