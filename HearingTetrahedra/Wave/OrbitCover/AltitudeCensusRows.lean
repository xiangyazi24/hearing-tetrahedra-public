import HearingTetrahedra.Wave.OrbitCover.AltitudeCensusMember
import HearingTetrahedra.Wave.OrbitCover.PlanarRowCoverHull
import HearingTetrahedra.Wave.FirstArrival.MinimumAltitudeProduct
import HearingTetrahedra.Wave.FirstArrival.OrdinaryClockBridge
import HearingTetrahedra.Inverse.FrozenGeometry

/-!
# The census rows on the altitude carrier

In a normalized product chart the contact set of an end member is the altitude segment or a tied
perpendicular. A census row with such a contact set is the apex row, or a perpendicular row of
unit resultant with a frozen pole.
-/

noncomputable section

open Set Matrix WithLp
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open ProductEndpoint
open PlanarHingeConfig
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.ActiveRow HearingTetrahedra.Inverse
open HearingTetrahedra.AreaNormals (Vec len opening)
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover.ProductChart

variable {w : Face → Point} (G : ProductGeometry w)

/-- The squared length of the second planar gradient is below one. -/
theorem norm_side (tie : sqK G = 2 * pairing G) :
    ‖grad w G.k.succ‖ ^ 2 = 2 * pairing G ∧ 0 < ‖grad w G.k.succ‖ ∧
      ‖grad w G.k.succ‖ < 1 ∧ ‖grad w 0‖ = 1 ∧
        ⟪grad w G.k.succ, grad w 0⟫ = -pairing G := by
  have h2 : ‖grad w G.k.succ‖ ^ 2 = 2 * pairing G := tie
  have X := (coneForm G).X_pos
  have lt := sqK_lt_one G
  have n0 := norm_nonneg (grad w G.k.succ)
  have unit : ‖grad w 0‖ = 1 := by
    have h := inner_nn G
    rw [real_inner_self_eq_norm_sq, altitudeBaseNormal, norm_neg] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  refine ⟨h2, ?_, ?_, unit, ?_⟩
  · exact lt_of_le_of_ne n0 fun e => by rw [← e] at h2; nlinarith
  · have : sqK G = ‖grad w G.k.succ‖ ^ 2 := rfl
    nlinarith
  · have h := inner_nk G
    rw [altitudeBaseNormal, inner_neg_left, tie, real_inner_comm] at h
    change -⟪grad w G.k.succ, grad w 0⟫ = 2 * pairing G - pairing G at h
    linarith

private theorem not_image {α : ℝ} (h0 : 0 < Real.cos α) (h1 : Real.cos α < 1 / 2) :
    ¬ ImageAngle α := by
  rintro ⟨n, hn, rfl⟩
  have hπ := Real.pi_pos
  rcases lt_or_ge n 3 with h | h
  · interval_cases n
    · rw [Nat.cast_one, div_one, Real.cos_pi] at h0
      linarith
    · rw [Nat.cast_ofNat, Real.cos_pi_div_two] at h0
      linarith
  · have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h
    have le : Real.pi / n ≤ Real.pi / 3 := div_le_div_of_nonneg_left hπ.le (by norm_num) h3
    have := Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg hπ.le (Nat.cast_nonneg n))
      (by linarith) le
    rw [Real.cos_pi_div_three] at this
    linarith

/-- The edge of the base and the second planar face is active at its width tie. -/
theorem active_tied (tie : sqK G = 2 * pairing G) : ActiveEdge w 0 G.k.succ := by
  obtain ⟨h2, pos, lt, unit, inner⟩ := norm_side G tie
  refine ⟨(Fin.succ_ne_zero _).symm, ?_⟩
  have c : Real.cos (dihedral w 0 G.k.succ) = ‖grad w G.k.succ‖ / 2 := by
    rw [cos_dihedral_grad G.independent, real_inner_comm, inner, unit, neg_neg, one_mul]
    rw [div_eq_div_iff pos.ne' two_ne_zero]
    linear_combination -h2
  exact not_image (by rw [c]; positivity) (by rw [c]; linarith)

/-- If the edge of the two planar faces is not active, then both widths are tied. -/
theorem ties_of_inactive (h : ¬ ActiveEdge w G.j.succ G.k.succ) :
    sqK G = 2 * pairing G ∧ sqJ G = 2 * pairing G := by
  have hF := coneForm G
  have X := hF.X_pos
  have gx := hF.guard_x
  have gy := hF.guard_y
  have ne : G.j.succ ≠ G.k.succ := (Fin.succ_injective _).ne G.hjk
  have image : ImageAngle (dihedral w G.j.succ G.k.succ) := not_not.mp fun c => h ⟨ne, c⟩
  have a0 : 0 < ‖grad w G.j.succ‖ := norm_pos_iff.mpr
    (HearingTetrahedra.FirstActive.grad_ne_zero G.independent _)
  have b0 : 0 < ‖grad w G.k.succ‖ := norm_pos_iff.mpr
    (HearingTetrahedra.FirstActive.grad_ne_zero G.independent _)
  have ja : sqJ G = ‖grad w G.j.succ‖ ^ 2 := rfl
  have kb : sqK G = ‖grad w G.k.succ‖ ^ 2 := rfl
  set a := ‖grad w G.j.succ‖ with ha
  set b := ‖grad w G.k.succ‖ with hb
  have c : Real.cos (dihedral w G.j.succ G.k.succ) = pairing G / (a * b) := by
    rw [cos_dihedral_grad G.independent]
    rfl
  have prod : 2 * pairing G ≤ a * b := by
    have h1 : (2 * pairing G) ^ 2 ≤ (a * b) ^ 2 := by
      rw [sq, mul_pow]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (sq_nonneg _)
    exact (sq_le_sq₀ (by linarith) (mul_pos a0 b0).le).mp h1
  have half : 1 / 2 ≤ Real.cos (dihedral w G.j.succ G.k.succ) := by
    have pos : 0 < Real.cos (dihedral w G.j.succ G.k.succ) := by
      rw [c]
      exact div_pos X (mul_pos a0 b0)
    by_contra lt
    exact not_image pos (not_le.mp lt) image
  rw [c, div_le_div_iff₀ two_pos (mul_pos a0 b0), one_mul] at half
  have e : a * b = 2 * pairing G := le_antisymm (by linarith) prod
  have sq : sqJ G * sqK G = (2 * pairing G) * (2 * pairing G) := by
    rw [ja, kb, ← e]
    ring
  constructor
  · refine le_antisymm ?_ gy
    by_contra lt
    have := mul_lt_mul' gx (not_le.mp lt) (by linarith) (by linarith : (0 : ℝ) < sqJ G)
    linarith
  · refine le_antisymm ?_ gx
    by_contra lt
    have := mul_lt_mul (not_le.mp lt) gy (by linarith) (by linarith : (0 : ℝ) ≤ sqJ G)
    linarith

end HearingTetrahedra.Wave.OrbitCover.ProductChart

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Face → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}

/-- The mirror foot and the active foot of two rows with the same face order have
the same mirror parameter. -/
theorem feet_parameter (P : PhysicalRow v hv L hL)
    (F : OpenOppositeFeet (periodVertices v L hL) P.ρ) : F.s = P.s := by
  suffices h : ∀ u : Face → Point, u = periodVertices v L hL →
      ∀ G : OpenOppositeFeet u P.ρ, G.s = P.s from h _ rfl F
  clear F
  intro u hu F
  have huu : AffineIndependent ℝ u := hu ▸ affineIndependent_periodVertices hv L hL
  set ea : Point := u (P.ρ 1) - u (P.ρ 0) with hea
  set em : Point := u (P.ρ 3) - u (P.ρ 2) with hem
  have ne : ∀ i j : Fin 4, i ≠ j → P.ρ i ≠ P.ρ j := fun i j h => P.ρ.injective.ne h
  have gv : ∀ i j k : Fin 4, ⟪grad u (P.ρ i), u (P.ρ j) - u (P.ρ k)⟫ =
      (if i = j then (1 : ℝ) else 0) - (if i = k then 1 else 0) := by
    intro i j k
    rw [← bary_sub, FourFacePaths.bary_vertex u huu, FourFacePaths.bary_vertex u huu]
    simp only [P.ρ.injective.eq_iff]
  have dot : ∀ x y : Point, ofLp x ⬝ᵥ ofLp y = ⟪y, x⟫ := fun x y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have nn : ∀ m, Geometry.baryNormal u m = ofLp (-grad u m) := fun m => by
    rw [HearingTetrahedra.Wave.FirstArrival.baryNormal_eq_outwardGradient u huu]
    rfl
  have disp : ∀ s t : ℝ, AreaNormals.footDisplacement u P.ρ s t =
      ofLp ((u (P.ρ 0) + t • ea) - (u (P.ρ 2) + s • em)) := fun _ _ => rfl
  obtain ⟨μ, hμ⟩ := P.radial
  rw [← hu, nn, nn] at hμ
  have perp : ∀ e : Point, ⟪grad u (P.ρ 2) + grad u (P.ρ 3), e⟫ = 0 →
      AreaNormals.footDisplacement u P.ρ P.s P.t ⬝ᵥ ofLp e = 0 := by
    intro e he
    rw [hμ, ← ofLp_add, ← ofLp_smul, dot, inner_smul_right, inner_add_right, inner_neg_right,
      inner_neg_right, ← neg_add, real_inner_comm (grad u (P.ρ 2)),
      real_inner_comm (grad u (P.ρ 3)), ← inner_add_left, he, neg_zero, mul_zero]
  have pa := perp ea (by
    rw [inner_add_left, hea, gv, gv]
    simp)
  have pm := perp em (by
    rw [inner_add_left, hem, gv, gv]
    simp)
  set Δ : Point := (F.t - P.t) • ea - (F.s - P.s) • em with hΔ
  have diff : ofLp Δ = AreaNormals.footDisplacement u P.ρ F.s F.t -
      AreaNormals.footDisplacement u P.ρ P.s P.t := by
    rw [disp, disp, ← ofLp_sub]
    congr 1
    rw [hΔ]
    module
  have zero : Δ = 0 := by
    have h : ofLp Δ ⬝ᵥ ofLp Δ = 0 := by
      nth_rw 1 [diff]
      have e : ofLp Δ = (F.t - P.t) • ofLp ea - (F.s - P.s) • ofLp em := by
        rw [hΔ, ofLp_sub, ofLp_smul, ofLp_smul]
      have fa : AreaNormals.footDisplacement u P.ρ F.s F.t ⬝ᵥ ofLp ea = 0 := F.active_perp
      have fm : AreaNormals.footDisplacement u P.ρ F.s F.t ⬝ᵥ ofLp em = 0 := F.mirror_perp
      rw [e, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, fa, fm, pa, pm]
      simp
    rw [dot, inner_self_eq_zero] at h
    exact h
  have h := congrArg (fun z : Point => ⟪grad u (P.ρ 3), z⟫) zero
  simp only [hΔ, inner_sub_right, real_inner_smul_right, inner_zero_right, hea, hem, gv] at h
  simp only [show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 2 by decide, if_false, if_true, sub_self, mul_zero, sub_zero, mul_one,
    zero_sub, neg_eq_zero] at h
  linarith

/-- The active edge of a physical row. -/
theorem row_activeEdge (P : PhysicalRow v hv L hL) : ActiveEdge v (P.ρ 0) (P.ρ 1) := by
  have ne : P.ρ 0 ≠ P.ρ 1 := P.ρ.injective.ne (by decide)
  have hc : (0 : ℝ) < 2 / L := div_pos two_pos hL
  have huu : AffineIndependent ℝ (periodVertices v L hL) :=
    affineIndependent_periodVertices hv L hL
  refine ⟨ne, fun ⟨m, hm, he⟩ => P.active (m : ℤ) ?_⟩
  have ho : opening (Geometry.baryNormal (periodVertices v L hL) (P.ρ 0))
      (Geometry.baryNormal (periodVertices v L hL) (P.ρ 1)) = dihedral v (P.ρ 0) (P.ρ 1) := by
    rw [HearingTetrahedra.Wave.FirstArrival.opening_baryNormal_eq_dihedral _ huu ne]
    exact dihedral_smul v hv hc _ _
  rw [ho, he]
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  push_cast
  field_simp

/-- The marked point of a row lies on its two active faces. -/
theorem row_marked (P : PhysicalRow v hv L hL) :
    bary v (P.ρ 0) P.cycle.1 = 0 ∧ bary v (P.ρ 1) P.cycle.1 = 0 := by
  have ne : ∀ i j : Fin 4, i ≠ j → P.ρ i ≠ P.ρ j := fun i j h => P.ρ.injective.ne h
  have line : ∀ i : Fin 4, i ≠ 2 → i ≠ 3 → bary v (P.ρ i) (mirrorFoot v P.ρ P.s) = 0 := by
    intro i h2 h3
    have e : mirrorFoot v P.ρ P.s = (1 - P.s) • v (P.ρ 2) + P.s • v (P.ρ 3) := by
      unfold mirrorFoot
      module
    rw [e, bary_combination _ _ _ (sub_add_cancel 1 P.s), FourFacePaths.bary_vertex v hv,
      FourFacePaths.bary_vertex v hv, if_neg (ne _ _ h2), if_neg (ne _ _ h3), mul_zero, mul_zero,
      add_zero]
  rw [P.cycle_contact]
  exact ⟨line 0 (by decide) (by decide), line 1 (by decide) (by decide)⟩

end HearingTetrahedra.Wave.OrbitCover
