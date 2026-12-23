import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndRay
import HearingTetrahedra.Wave.RowEvaluation.EndSectionReading
import HearingTetrahedra.Wave.LocalModel.LocalComparison
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkSection
import HearingTetrahedra.Wave.RowEvaluation.RetracedChoices
import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustPath
import HearingTetrahedra.Wave.WedgeFrontPole.FrontPoleTheorem
import HearingTetrahedra.Wave.WedgeKernel.TraceBoundRegular

/-!
# The chain of a tied end satisfies the conditions of the end chain

For a tied row the closed ray at the end of the altitude band is the common perpendicular. It
leaves the active edge, of opening `β`, at the azimuth `π / 2 - β`, orthogonally to the edge; this
azimuth is optical for the sum of the azimuths. The other edge of the perpendicular has a right
angle and is passed by images. So the data form a `WedgeEnd`, and the trace of its chain is read
from the value at the base point.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.ActiveRow HearingTetrahedra.Dirichlet
open HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ImageEvaluation HearingTetrahedra.FirstActive
open scoped Topology RealInnerProductSpace ContDiff

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The path that runs back and forth along a segment of length `L / 2`, with the foot `A` at the
time `x`, is periodic and runs along the segment. -/
theorem exists_runs_path (A d : Point) {L : ℝ} (hL : 0 < L) (x : ℝ) :
    ∃ y : Path, Function.Periodic y L ∧ Runs y A d L x := by
  have hc : Continuous fun t : ℝ => A + (L / 2 * foldTime (2 * (t - x) / L)) • d :=
    continuous_const.add ((continuous_const.mul (continuous_foldTime.comp
      (by fun_prop))).smul continuous_const)
  refine ⟨⟨_, hc⟩, fun t => ?_, fun t ht => ?_⟩
  · change A + (L / 2 * foldTime (2 * (t + L - x) / L)) • d =
      A + (L / 2 * foldTime (2 * (t - x) / L)) • d
    rw [show 2 * (t + L - x) / L = 2 * (t - x) / L + 2 by field_simp; ring, foldTime_periodic]
  · change A + (L / 2 * foldTime (2 * (t - x) / L)) • d = A + |t - x| • d
    have h1 : |2 * (t - x) / L| ∈ Icc (0 : ℝ) 1 := by
      refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩
      · rw [le_div_iff₀ hL]
        linarith [ht.1]
      · rw [div_le_one hL]
        linarith [ht.2]
    have h2 : foldTime (2 * (t - x) / L) = |2 * (t - x) / L| := by
      rcases le_or_gt 0 (2 * (t - x) / L) with h | h
      · rw [abs_of_nonneg h] at h1 ⊢
        exact foldTime_eq h1
      · rw [abs_of_neg h] at h1 ⊢
        rw [← foldTime_neg]
        exact foldTime_eq h1
    rw [h2, abs_div, abs_mul, abs_two, abs_of_pos hL]
    congr 2
    field_simp

variable {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}

/-- The faces at the two feet of a tied perpendicular: `A` lies on the faces `i` and `j`, `B` on
the faces `k` and `l`, and the last two are orthogonal. -/
structure TiedCorners (v : Fin 4 → Point) (i j k l : Face) (A B : Point) : Prop where
  /-- The four labels are all faces. -/
  cover : ∀ m : Face, m = i ∨ m = j ∨ m = k ∨ m = l
  /-- The first foot lies on the face `i`. -/
  A_i : bary v i A = 0
  /-- The first foot lies on the face `j`. -/
  A_j : bary v j A = 0
  /-- The first foot is off the face `k`. -/
  A_k : 0 < bary v k A
  /-- The first foot is off the face `l`. -/
  A_l : 0 < bary v l A
  /-- The second foot is off the face `i`. -/
  B_i : 0 < bary v i B
  /-- The second foot is off the face `j`. -/
  B_j : 0 < bary v j B
  /-- The second foot lies on the face `k`. -/
  B_k : bary v k B = 0
  /-- The second foot lies on the face `l`. -/
  B_l : bary v l B = 0
  /-- The faces of the second edge are orthogonal. -/
  orthogonal : ⟪grad v k, grad v l⟫ = 0

/-- The corners of a tied perpendicular, and the coordinates of a unit vector along the second
edge. -/
theorem TiedFeet.corners {i j k l : Face} {A B d : Point} {row : Row} {e e' : Point ≃ᵃⁱ[ℝ] Point}
    {φ c : ℝ} {ε : Point} (F : TiedFeet v i j k l A B d row L e e' φ c ε) :
    TiedCorners v i j k l A B ∧
      ∀ n : Point, ‖n‖ = 1 → ⟪grad v k, n⟫ = 0 → ⟪grad v l, n⟫ = 0 →
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          HasParts φ (e.linearIsometryEquiv n) 0 (-(s * row.key.skew)) (s * c) := by
  have hl (w : Point) : ⟪grad v l, w⟫ = ‖grad v l‖ * e'.linearIsometryEquiv w 0 := by
    rw [F.passive.grad_j, F.mirror, Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul,
      sub_zero]
  have horth : ⟪grad v k, grad v l⟫ = 0 := by
    have h1 : e'.linearIsometryEquiv (grad v k) 0 = 0 := by
      have h2 := F.passive.grad_i (e'.linearIsometryEquiv.symm (EuclideanSpace.single 0 1))
      rw [← e'.linearIsometryEquiv.inner_map_map, e'.linearIsometryEquiv.apply_symm_apply,
        EuclideanSpace.inner_single_right] at h2
      simpa using h2
    rw [real_inner_comm, hl, h1, mul_zero]
  refine ⟨⟨F.cover, F.A_i, F.A_j, F.A_k, F.A_l, F.B_i, F.B_j, F.B_k, F.B_l, horth⟩,
    fun n hn hk hn' => ?_⟩
  set m := e'.linearIsometryEquiv n with hm
  have m1 : m 1 = 0 := by
    have h := F.passive.grad_i n
    rw [hk, eq_comm, mul_eq_zero] at h
    exact h.resolve_left F.passive.pos_i.ne'
  have m0 : m 0 = 0 := by
    have h := hl n
    rw [hn', eq_comm, mul_eq_zero] at h
    exact h.resolve_left F.passive.pos_j.ne'
  have m2 : m 2 = 1 ∨ m 2 = -1 := by
    have h : ‖m‖ ^ 2 = 1 := by rw [hm, e'.linearIsometryEquiv.norm_map, hn, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, m0, m1] at h
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Real.norm_eq_abs, sq_abs] at h
    exact sq_eq_one_iff.mp h
  have hm' : m = m 2 • edgeAxis := by
    ext q
    fin_cases q
    · simp [m0, edgeAxis]
    · simp [m1, edgeAxis]
    · simp [edgeAxis]
  obtain ⟨s, hs, hne⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ n = s • ε := by
    rcases F.edge with h | h
    · refine ⟨m 2, m2, e'.linearIsometryEquiv.injective ?_⟩
      rw [map_smul, h, ← hm, ← hm']
    · refine ⟨-m 2, ?_, e'.linearIsometryEquiv.injective ?_⟩
      · rcases m2 with h2 | h2
        · exact Or.inr (by rw [h2])
        · exact Or.inl (by rw [h2, neg_neg])
      · rw [map_smul, h, neg_smul_neg, ← hm, ← hm']
  obtain ⟨s1, s2, s3⟩ := F.skew
  refine ⟨s, hs, ?_, ?_, ?_⟩
  · rw [hne, map_smul]
    simp only [radialPart, PiLp.smul_apply, smul_eq_mul] at s1 ⊢
    linear_combination s * s1
  · rw [hne, map_smul]
    simp only [angularPart, PiLp.smul_apply, smul_eq_mul] at s2 ⊢
    linear_combination s * s2
  · rw [hne, map_smul, PiLp.smul_apply, smul_eq_mul, s3]

/-- **The wedge end of a tied row.** For a row with unit resultant and an optical frozen angle and
for all small distances `x` of the base point from the active foot, there is a wedge end of length
`L`. Its opening is the angle of the row, both azimuths are `π / 2` minus the opening, the pole
belongs to the sum of the azimuths, the ray is orthogonal to the edge, and the product of the
images is the half-turn about the edge with the right angle. The frame at the base point is the
frame of two mirrors with the constants `(0, skew, c, 1)`, its last two vectors exchanged. -/
theorem exists_tiedWedgeEnd (P : PhysicalRow v hv L hL) (hQ : P.row.key.Q = 1)
    (hp : P.row.fixed.isPole) :
    ∃ (d : Point) (e e' : Point ≃ᵃⁱ[ℝ] Point) (c x₀ : ℝ),
      MirrorConstants 0 P.row.key.skew c 1 ∧ 0 < x₀ ∧ ‖d‖ = 1 ∧
      activeFoot v P.ρ P.t = mirrorFoot v P.ρ P.s + (L / 2) • d ∧
      EdgePlacement v (P.ρ 0) (P.ρ 1) (mirrorFoot v P.ρ P.s) e ∧
      EdgePlacement v (P.ρ 2) (P.ρ 3) (activeFoot v P.ρ P.t) e' ∧
      TiedCorners v (P.ρ 0) (P.ρ 1) (P.ρ 2) (P.ρ 3) (mirrorFoot v P.ρ P.s)
        (activeFoot v P.ρ P.t) ∧
      (∀ n : Point, ‖n‖ = 1 → ⟪grad v (P.ρ 2), n⟫ = 0 → ⟪grad v (P.ρ 3), n⟫ = 0 →
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HasParts (Real.pi / 2 - P.row.key.angle)
          (e.linearIsometryEquiv n) 0 (-(s * P.row.key.skew)) (s * c)) ∧
      ∀ x : ℝ, 0 < x → x ≤ x₀ → ∃ (r : ℕ) (D : WedgeEnd r), D.Fits L ∧
        D.opening = P.row.key.angle ∧ D.edge = e ∧ D.turn = halfTurn e' ∧
        D.outAzimuth = Real.pi / 2 - P.row.key.angle ∧
        D.inAzimuth = Real.pi / 2 - P.row.key.angle ∧ D.sign = -1 ∧ D.slope = 0 ∧
        D.start = x ∧ D.reach = x ∧
        D.base = mirrorFoot v P.ρ P.s + x • d ∧ D.frame 0 = -d ∧
        (∃ o : OrthonormalBasis (Fin 3) ℝ Point,
          MirrorFrame e D.outAzimuth D.inAzimuth 0 P.row.key.skew c 1 x (L - x) o D.base
            D.turn ∧ D.frame 0 = o 0 ∧ D.frame 1 = o 2 ∧ D.frame 2 = o 1) ∧
        pathSign D.model D.image = 1 ∧ (∀ j, (D.model j).Valid) ∧
        HasLinkModels v (Fin.cons D.base D.center : Fin (r + 3) → Point)
          (linkDelay (D.reach + D.start) D.delay)
          (linkModels (.wedge P.row.key.angle) D.model) (linkPlaces e D.place) ∧
        ∃ y : Path, Function.Periodic y L ∧ Runs y (mirrorFoot v P.ρ P.s) d L x ∧
          (∀ l, D.center l.castSucc = y (lateTime L D.delay l)) ∧
          (∀ y' ∈ rays v L, y' 0 = y 0 →
            (∀ l, y' (lateTime L D.delay l) = y (lateTime L D.delay l)) → y' = y) ∧
          ∀ y' ∈ rays v L, y' x = mirrorFoot v P.ρ P.s →
            y' (x + L / 2) = activeFoot v P.ρ P.t → y' = y := by
  obtain ⟨d, e, e', φ, c, ε, F⟩ := exists_tiedFeet P hQ hp
  obtain ⟨x₀, hx₀, hx₀L, hA, hB⟩ := F.exists_base_radius
  have hconst : MirrorConstants 0 P.row.key.skew c 1 :=
    { b_pos := P.row.key.skewPos
      d_pos := one_pos
      split := by linear_combination -F.angle
      unit := by norm_num }
  refine ⟨d, e, e', c, x₀, hconst, hx₀, F.norm_dir, F.direction, F.active, F.passive,
    F.corners.1, F.azimuth_eq ▸ F.corners.2, fun x hx hxx => ?_⟩
  have hxL : 8 * x ≤ L / 2 := by linarith
  obtain ⟨y, hper, hy⟩ := exists_runs_path (mirrorFoot v P.ρ P.s) d hL x
  obtain ⟨ν, hν, hin⟩ := F.exists_inner_radius hx
  obtain ⟨μ, a, τ, hμ, hμx, hμν, ha, haL, t1, t2, t3, t4, r, W, p, g, b, q, h⟩ :=
    F.exists_tail hx hxL
      (fun z hz => hB z (Metric.ball_subset_ball (by linarith) hz)) hper hy hν hin
  obtain ⟨o, hframes, ho0⟩ := exists_rayFrame e φ F.angle x
  have hfirst : o 0 = -d := by
    apply e.linearIsometryEquiv.injective
    rw [ho0, map_neg, F.ray]
  have hr : r ≠ 0 := by
    rintro rfl
    have h1 := h.total
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
    linarith
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  have hβ1 := F.angle_gt
  have hβ2 := F.angle_lt
  have hβ0 := P.row.key.anglePos
  have hπ := Real.pi_pos
  have hφ := F.azimuth_eq
  have hmem : φ ∈ Ioo 0 P.row.key.angle := ⟨by linarith, by linarith⟩
  let D : WedgeEnd r :=
    { opening := P.row.key.angle, edge := e, outAzimuth := φ, inAzimuth := φ, sign := -1
      slope := 0, start := x, reach := x, model := W, place := p, image := g, delay := b
      center := q, base := mirrorFoot v P.ρ P.s + x • d, frame := o, turn := halfTurn e' }
  have hexit : D.exitRay = fun T => mirrorFoot v P.ρ P.s + T • d := by
    funext T
    rw [← F.edgeRay_eq T]
    change e.symm (T • D.exitVector) = e.symm (T • azimuthVector φ)
    congr 2
    simp [D, WedgeEnd.exitVector, azimuthVector]
  have hbyImages := UnfoldsTo.byImages h.unfolds
  have hmodels : HasLinkModels v (Fin.cons D.base D.center : Fin (r + 3) → Point)
      (linkDelay (D.reach + D.start) D.delay)
      (linkModels (.wedge P.row.key.angle) D.model) (linkPlaces e D.place) := by
    refine ⟨μ, hμ, fun j => Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j⟩
    · refine F.agree_active (R := x + x + μ) (x := mirrorFoot v P.ρ P.s + x • d)
        fun z hz => hA z ?_
      have h3 : dist (mirrorFoot v P.ρ P.s + x • d) (mirrorFoot v P.ρ P.s) = x := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, F.norm_dir, mul_one,
          Real.norm_of_nonneg hx.le]
      rw [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z (mirrorFoot v P.ρ P.s + x • d) (mirrorFoot v P.ρ P.s)]
    · have h1 : (Fin.cons D.base D.center : Fin (r + 3) → Point) (Fin.last (r + 1)).succ =
          mirrorFoot v P.ρ P.s + x • d := by
        rw [Fin.cons_succ]
        exact h.last
      have h2 : linkDelay (D.reach + D.start) D.delay (Fin.last (r + 1)).succ = 0 := by
        rw [Fin.succ_last]
        exact (linkDelay_facts _ D.delay).2.2
      have h3 : linkModels (.wedge P.row.key.angle) D.model (Fin.last (r + 1)).succ = .free := by
        simp only [linkModels, Fin.cons_succ, Fin.snoc_last]
      rw [h1, h2, h3, zero_add, inter_eq_right.mpr ((Metric.ball_subset_ball hμν).trans
        (hin x ⟨le_rfl, by linarith⟩))]
      exact (univ_inter _).symm
    · have h1 := h.agree j
      have h2 := (linkDelay_facts (D.reach + D.start) D.delay).2.1 j
      have h3 : linkModels (.wedge P.row.key.angle) D.model j.castSucc.succ = W j := by
        simp only [linkModels, Fin.cons_succ, Fin.snoc_castSucc, D]
      have h4 : linkPlaces e D.place j.castSucc.succ = p j := by
        simp only [linkPlaces, Fin.cons_succ, Fin.snoc_castSucc, D]
      rw [h2, h3, h4]
      exact h1
  have htimes : ∀ t ∈ ({x + x, x + x + a, L / 2 - a, L / 2} : Set ℝ),
      ∃ l, lateTime L b l = t := by
    rintro t (rfl | rfl | rfl | rfl)
    · exact h.times _ t1
    · exact h.times _ t2
    · exact h.times _ t3
    · exact h.times _ t4
  have h0 : y 0 = mirrorFoot v P.ρ P.s + x • d := by
    rw [hy 0 ⟨by linarith, by linarith⟩, zero_sub, abs_neg, abs_of_pos hx]
  have hdet : ∀ y' ∈ rays v L, y' 0 = y 0 →
      (∀ l, y' (lateTime L b l) = y (lateTime L b l)) → y' = y := by
    intro y' hy' h1 h2
    have hvisit (t : ℝ) (ht : t ∈ ({x + x, x + x + a, L / 2 - a, L / 2} : Set ℝ))
        (T : ℝ) (hT : y t = mirrorFoot v P.ρ P.s + T • d) :
        y' t = mirrorFoot v P.ρ P.s + T • d := by
      obtain ⟨l, hl⟩ := htimes t ht
      rw [← hl, h2 l, hl, hT]
    have hat (t : ℝ) (ht1 : x - L / 2 ≤ t) (ht2 : t ≤ x + L / 2) (T : ℝ) (hT : |t - x| = T) :
        y t = mirrorFoot v P.ρ P.s + T • d := by rw [hy t ⟨ht1, ht2⟩, hT]
    refine TiedFeet.runs_unique (L := L) hL (PeriodicRay.periodic hy') hper
      (F.runs_of_visits hy' hx (by linarith) ha
        (hvisit _ (Or.inl rfl) x (hat _ (by linarith) (by linarith) _ ?_))
        (hvisit _ (Or.inr (Or.inl rfl)) (x + a) (hat _ (by linarith) (by linarith) _ ?_))
        (hvisit _ (Or.inr (Or.inr (Or.inl rfl))) (L / 2 - x - a)
          (hat _ (by linarith) (by linarith) _ ?_))
        (hvisit _ (Or.inr (Or.inr (Or.inr rfl))) (L / 2 - x)
          (hat _ (by linarith) (by linarith) _ ?_))) hy
    · rw [add_sub_cancel_right, abs_of_pos hx]
    · rw [show x + x + a - x = x + a by ring, abs_of_pos (by linarith)]
    · rw [abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith)]
  have hmirror : MirrorFrame e φ φ 0 P.row.key.skew c 1 x (L - x)
      (o.reindex (Equiv.swap 1 2)) (mirrorFoot v P.ρ P.s + x • d) (halfTurn e') := by
    have h0 : o.reindex (Equiv.swap 1 2) 0 = o 0 := by
      rw [OrthonormalBasis.reindex_apply, Equiv.symm_swap,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    have h1 : o.reindex (Equiv.swap 1 2) 1 = o 2 := by
      rw [OrthonormalBasis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left]
    have h2 : o.reindex (Equiv.swap 1 2) 2 = o 1 := by
      rw [OrthonormalBasis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_right]
    have hbase : mirrorFoot v P.ρ P.s + x • d = edgeRay e φ x := (F.edgeRay_eq x).symm
    obtain ⟨b1, b2, b3⟩ := hframes.base
    obtain ⟨f1, f2, f3⟩ := hframes.first
    obtain ⟨s1, s2, s3⟩ := hframes.second
    obtain ⟨t1, t2, t3⟩ := hframes.third
    have hlin (w : Point) : e.linearIsometryEquiv ((halfTurn e').linearIsometryEquiv w) =
        e (halfTurn e' w) - e (halfTurn e' 0) := by
      have h3 := (halfTurn e').map_vadd 0 w
      have h4 := e.map_vadd (halfTurn e' 0) ((halfTurn e').linearIsometryEquiv w)
      simp only [vadd_eq_add, add_zero] at h3 h4
      rw [h3, h4, add_sub_cancel_right]
    have hplain (w : Point) : e.linearIsometryEquiv w = e w - e 0 := by
      have h3 := e.map_vadd 0 w
      simp only [vadd_eq_add, add_zero] at h3
      rw [h3, add_sub_cancel_right]
    have himage (w : Point) (p q z : ℝ) (hp : radialPart φ (e.linearIsometryEquiv w) = p)
        (hq : angularPart φ (e.linearIsometryEquiv w) = q)
        (hz : e.linearIsometryEquiv w 2 = z) :
        HasParts φ (e.linearIsometryEquiv ((halfTurn e').linearIsometryEquiv w)) (-p)
          (2 * (-P.row.key.skew * q + c * z) * -P.row.key.skew - q)
          (2 * (-P.row.key.skew * q + c * z) * c - z) := by
      obtain ⟨u1, u2, u3⟩ := F.isHalfTurn w
      obtain ⟨v1, v2, v3⟩ := F.isHalfTurn 0
      have hr (a b : Point) : radialPart φ (a - b) = radialPart φ a - radialPart φ b := by
        simp only [radialPart, PiLp.sub_apply]
        ring
      have ha (a b : Point) : angularPart φ (a - b) = angularPart φ a - angularPart φ b := by
        simp only [angularPart, PiLp.sub_apply]
        ring
      rw [hplain, hr] at hp
      rw [hplain, ha] at hq
      rw [hplain, PiLp.sub_apply] at hz
      refine ⟨?_, ?_, ?_⟩
      · rw [hlin, hr, u1, v1, ← hp]
        ring
      · rw [hlin, ha, u2, v2, ← hq, ← hz]
        ring
      · rw [hlin, PiLp.sub_apply, u3, v3, ← hq, ← hz]
        ring
    have hang := F.angle
    refine
      { base := ?_, image := ?_, first := ?_, second := ?_, third := ?_, firstImage := ?_,
        secondImage := ?_, thirdImage := ?_ }
    · rw [hbase, mul_one, mul_zero, neg_zero]
      exact ⟨b1, b2, b3⟩
    · rw [F.halfTurn_line, ← F.edgeRay_eq, edgeRay, e.apply_symm_apply, mul_one, mul_zero]
      exact azimuthVector_parts φ (L - x)
    · rw [h0]
      exact ⟨f1, f2, f3⟩
    · rw [h1]
      refine ⟨t1.trans (by ring), t2.trans (by ring), t3⟩
    · rw [h2]
      refine ⟨s1.trans (by ring), s2.trans (by ring), s3⟩
    · rw [h0]
      obtain ⟨u1, u2, u3⟩ := himage (o 0) _ _ _ f1 f2 f3
      exact ⟨u1.trans (by ring), u2.trans (by ring), u3.trans (by ring)⟩
    · rw [h1]
      obtain ⟨u1, u2, u3⟩ := himage (o 2) _ _ _ t1 t2 t3
      refine ⟨u1.trans (by ring), u2.trans ?_, u3.trans ?_⟩
      · linear_combination (2 * c) * hang * 0
      · linear_combination (2 * P.row.key.skew) * hang * 0
    · rw [h2]
      obtain ⟨u1, u2, u3⟩ := himage (o 1) _ _ _ s1 s2 s3
      refine ⟨u1.trans (by ring), u2.trans ?_, u3.trans ?_⟩
      · linear_combination (-2 * P.row.key.skew) * hang
      · linear_combination (2 * c) * hang
  refine ⟨r, D, ?_, rfl, rfl, rfl, hφ, hφ, rfl, rfl, rfl, rfl, rfl, hfirst,
    ⟨o.reindex (Equiv.swap 1 2), hmirror, ?_, ?_, ?_⟩, h.sign,
    fun j => by
      have h1 := hbyImages j
      change (W j).Valid
      revert h1
      cases W j <;> simp [WaveModel.ByImages, WaveModel.Valid],
    hmodels, y, hper, hy, h.places, hdet,
    fun y' hy' h1 h2 => TiedFeet.runs_unique (L := L) hL (PeriodicRay.periodic hy') hper
      (F.runs hy' h1 h2) hy⟩
  · refine
      { opening_mem := ⟨hβ0, by change P.row.key.angle < Real.pi; linarith⟩
        opening_sin := ?_
        out_mem := hmem
        in_mem := hmem
        sign_eq := Or.inr rfl
        optical := ?_
        slope_lt := by simp [D]
        start_pos := hx
        reach_pos := hx
        base_parts := ?_
        unfolds := hexit ▸ h.unfolds
        returns := h.last
        turn_eq := fun z => ?_
        delay_pos := UnfoldsTo.delay_pos h.unfolds
        total := ?_ }
    · change Real.sin (Real.pi * (Real.pi / P.row.key.angle)) ≠ 0
      have h2 : 2 < Real.pi / P.row.key.angle := by
        rw [lt_div_iff₀ hβ0]
        linarith
      have h3 : Real.pi / P.row.key.angle < 3 := by
        rw [div_lt_iff₀ hβ0]
        linarith
      rw [← Real.sin_sub_two_pi]
      refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
      · nlinarith
      · nlinarith
    · change Real.cos (Real.pi / P.row.key.angle * (φ - -1 * φ)) =
        Real.cos (Real.pi * (Real.pi / P.row.key.angle))
      rw [← Real.cos_sub_two_pi (Real.pi * (Real.pi / P.row.key.angle)), hφ]
      congr 1
      field_simp
      ring
    · have h1 : e (mirrorFoot v P.ρ P.s + x • d) = x • azimuthVector φ := by
        rw [F.active.apply, add_sub_cancel_left, map_smul, F.ray]
      obtain ⟨p1, p2, p3⟩ := azimuthVector_parts φ x
      rw [← h1] at p1 p2 p3
      refine ⟨?_, p2, ?_⟩
      · simpa [D] using p1
      · simpa [D] using p3
    · have h1 := motionFrom_last _ (AffineIsometryEquiv.refl ℝ Point) W p g z
      exact h1.symm.trans (h.turn z)
    · have h1 := h.total
      change x + x + ∑ j, b j = L
      linarith
  · change o 0 = o.reindex (Equiv.swap 1 2) 0
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  · change o 1 = o.reindex (Equiv.swap 1 2) 2
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_right]
  · change o 2 = o.reindex (Equiv.swap 1 2) 1
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left]

/-- **The reading of the end sections of a tied row.** For all small distances `x` of the base
point from the active foot there are a wedge end `W` and the end ray `y`, which runs back and
forth along the common perpendicular with the active foot at the time `x`. The frame at the base
point is that of two mirrors. For every smooth cosine there are a numerator and a density on the
hyperplane of the pole, belonging to a cutoff in the directions with arbitrarily small support,
such that the chain satisfies the conditions for the length `L` and reads every flat end section
that is tight about `y`. Every ray that visits the two feet at the times `x` and `x + L / 2`
is `y`. -/
theorem exists_tiedEndReading (P : PhysicalRow v hv L hL) (hQ : P.row.key.Q = 1)
    (hp : P.row.fixed.isPole) :
    ∃ (d : Point) (e e' : Point ≃ᵃⁱ[ℝ] Point) (c x₀ : ℝ),
      MirrorConstants 0 P.row.key.skew c 1 ∧ 0 < x₀ ∧ ‖d‖ = 1 ∧
      activeFoot v P.ρ P.t = mirrorFoot v P.ρ P.s + (L / 2) • d ∧
      TiedCorners v (P.ρ 0) (P.ρ 1) (P.ρ 2) (P.ρ 3) (mirrorFoot v P.ρ P.s)
        (activeFoot v P.ρ P.t) ∧
      ∀ x : ℝ, 0 < x → x ≤ x₀ → ∃ (r : ℕ) (W : WedgeEnd r) (y : Path),
        W.Fits L ∧ W.opening = P.row.key.angle ∧ W.edge = e ∧ W.turn = halfTurn e' ∧
        W.outAzimuth = Real.pi / 2 - P.row.key.angle ∧
        W.inAzimuth = Real.pi / 2 - P.row.key.angle ∧ W.sign = -1 ∧ W.slope = 0 ∧
        W.start = x ∧ W.reach = x ∧ W.base = y 0 ∧
        W.base = mirrorFoot v P.ρ P.s + x • d ∧ W.frame 0 = -d ∧
        (∃ o : OrthonormalBasis (Fin 3) ℝ Point,
          MirrorFrame e W.outAzimuth W.inAzimuth 0 P.row.key.skew c 1 x (L - x) o W.base
            W.turn ∧ W.frame 0 = o 0 ∧ W.frame 1 = o 2 ∧ W.frame 2 = o 1) ∧
        (∀ n : Point, ‖n‖ = 1 → ⟪grad v (P.ρ 2), n⟫ = 0 → ⟪grad v (P.ρ 3), n⟫ = 0 →
          n = W.frame 1 ∨ n = -W.frame 1) ∧
        pathSign W.model W.image = 1 ∧ Function.Periodic y L ∧
        Runs y (mirrorFoot v P.ρ P.s) d L x ∧
        (∀ y' ∈ rays v L, y' x = mirrorFoot v P.ρ P.s →
          y' (x + L / 2) = activeFoot v P.ρ P.t → y' = y) ∧
        ∀ (sm : ℝ → ℝ) (T : ℝ), SmoothCosineBelow sm T → 0 < T → T < 1 → ∀ cut : ℝ, 0 < cut →
          ∃ (bc : Dir → ℝ) (n : Dir → ℂ), ContDiff ℝ ∞ bc ∧
            tsupport bc ⊆ Metric.ball W.central cut ∧ bc =ᶠ[𝓝 W.central] 1 ∧
            (∀ u, poleCoord W.sign u ≠ 0 → n u =
              twoDensity (Real.pi / W.opening) W.outAzimuth W.inAzimuth bc u *
                (poleCoord W.sign u : ℂ)) ∧
            (W.endLink sm n (poleHalf W.sign bc)).Fits L ∧
            (ForbiddenTrace → (∃ ε : ℝ, 0 < ε ∧ IsolatedPeriod v L ε) → IsCompact (rays v L) →
              ∀ B : DirichletEigenbasis (tetrahedronInterior v),
                (W.endLink sm n (poleHalf W.sign bc)).ReadsSections v L y B) := by
  obtain ⟨d, e, e', c, x₀, hc, hx₀, hd, hdir, -, -, corners, across, h⟩ :=
    exists_tiedWedgeEnd P hQ hp
  refine ⟨d, e, e', c, x₀, hc, hx₀, hd, hdir, corners, fun x hx hxx => ?_⟩
  obtain ⟨r, W, hW, hopening, hedge, hturn, hout, hin, hsign, hslope, hstart, hreach, hbase,
    hframe, hmirror, hpar, hvalid, hmodels, y, hper, hy, hplaces, hdet, huniq⟩ := h x hx hxx
  have h0 : y 0 = W.base := by
    have hx2 : x ≤ L / 2 := by
      have h1 := hW.total
      have h2 : 0 ≤ ∑ j, W.delay j := Finset.sum_nonneg fun j _ => (hW.delay_pos j).le
      linarith [hstart, hreach]
    rw [hbase, hy 0 ⟨by linarith, by linarith⟩, zero_sub, abs_neg, abs_of_pos hx]
  refine ⟨r, W, y, hW, hopening, hedge, hturn, hout, hin, hsign, hslope, hstart, hreach, h0.symm,
    hbase, hframe, hmirror, fun n hn h2 h3 => ?_, hpar, hper, hy, huniq,
    fun sm T hs hT0 hT cut hcut => ?_⟩
  · obtain ⟨o, hm, -, h1, -⟩ := hmirror
    obtain ⟨s, hs, a1, a2, a3⟩ := across n hn h2 h3
    obtain ⟨t1, t2, t3⟩ := hm.third
    rw [← hout] at a1 a2
    have key : n = s • o 2 := by
      apply e.linearIsometryEquiv.injective
      rw [map_smul]
      set m := e.linearIsometryEquiv n
      set w := e.linearIsometryEquiv (o 2)
      have r1 : radialPart W.outAzimuth m = radialPart W.outAzimuth (s • w) := by
        have h4 : radialPart W.outAzimuth (s • w) = s * radialPart W.outAzimuth w := by
          simp only [radialPart, PiLp.smul_apply, smul_eq_mul]
          ring
        have h5 : W.inAzimuth = W.outAzimuth := hin.trans hout.symm
        rw [h5] at t1
        rw [h4, a1, t1]
        ring
      have r2 : angularPart W.outAzimuth m = angularPart W.outAzimuth (s • w) := by
        have h4 : angularPart W.outAzimuth (s • w) = s * angularPart W.outAzimuth w := by
          simp only [angularPart, PiLp.smul_apply, smul_eq_mul]
          ring
        have h5 : W.inAzimuth = W.outAzimuth := hin.trans hout.symm
        rw [h5] at t2
        rw [h4, a2, t2]
        ring
      have r3 : m 2 = (s • w) 2 := by rw [PiLp.smul_apply, smul_eq_mul, a3, t3]
      have hsq := Real.sin_sq_add_cos_sq W.outAzimuth
      simp only [radialPart, angularPart] at r1 r2
      ext q
      fin_cases q
      · change m 0 = (s • w) 0
        linear_combination (Real.cos W.outAzimuth) * r1 - (Real.sin W.outAzimuth) * r2 -
          (m 0 - (s • w) 0) * hsq
      · change m 1 = (s • w) 1
        linear_combination (Real.sin W.outAzimuth) * r1 + (Real.cos W.outAzimuth) * r2 -
          (m 1 - (s • w) 1) * hsq
      · exact r3
    rw [h1, key]
    rcases hs with rfl | rfl
    · exact Or.inl (one_smul ℝ _)
    · exact Or.inr (neg_one_smul ℝ _)
  have regular : ModelsRegular := modelsRegular_of_wedge LocalModel.wedgeModesRegular
  obtain ⟨bc, n, h1, h2, h3, h4, hfits⟩ := hW.exists_endLink WedgeFrontPole.wedgeFrontPole
    regular hs hT (by rw [hslope, zero_pow two_ne_zero]; exact hT0) hcut
  refine ⟨bc, n, h1, h2, h3, h4, hfits, fun forbidden hiso hcomp B => ?_⟩
  have hfirst : (W.endLink sm n (poleHalf W.sign bc)).first =
      (WaveModel.wedge P.row.key.angle).modes e := by
    change (WaveModel.wedge W.opening).modes W.edge = _
    rw [hopening, hedge]
  have hangle : (WaveModel.wedge P.row.key.angle).Valid :=
    hopening ▸ hW.opening_mem
  exact hfits.readsSections hv LocalModel.localComparison regular forbidden hangle hvalid
    hfirst hmodels hiso hcomp h0 hplaces hdet B

end HearingTetrahedra.Wave.RowEvaluation
