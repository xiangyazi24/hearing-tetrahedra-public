import HearingTetrahedra.Wave.OrbitCover.PlanarRowCoverContact
import HearingTetrahedra.Wave.FirstArrival.OrdinaryClockBridge
import HearingTetrahedra.Inverse.FrozenGeometry

/-!
# The contact hulls of the planar census rows

The least contact hull of a planar census row, ordinary or cap, carries the planar hinge
certificate in physical units.
-/

noncomputable section

open Set Matrix WithLp
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open PlanarHingeConfig
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.ContactTypes HearingTetrahedra.ActiveRow
open HearingTetrahedra.Inverse
open HearingTetrahedra.AreaNormals (Vec len opening)
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Face → Point}

/-- A wave-type tetrahedron has no three mutually orthogonal faces. -/
theorem not_three_right_faces (hv : AffineIndependent ℝ v) (hs : WaveShape v)
    {a b c d : Face} (f : Four a b c d) (h02 : ⟪grad v a, grad v c⟫ = 0)
    (h03 : ⟪grad v a, grad v d⟫ = 0) : ⟪grad v c, grad v d⟫ ≠ 0 := by
  intro h23
  have sc : ∀ i : Face, steps v i = (-(3 * TetraGram.volume v)) • grad v i := by
    intro i
    have he := congrArg (WithLp.toLp 2) (outwardGradient_eq_outwardArea v hv i)
    have hh : -(grad v i) = (3 * TetraGram.volume v)⁻¹ • steps v i := by
      simpa [outwardGradient, steps, WithLp.toLp_smul] using he
    have h3 : (3 * TetraGram.volume v) ≠ 0 := (mul_pos (by norm_num) (volume_pos v hv)).ne'
    rw [neg_smul, ← smul_neg, hh, smul_smul, mul_inv_cancel₀ h3, one_smul]
  have dot : ∀ i j : Face, ⟪grad v i, grad v j⟫ = 0 → ⟪steps v i, steps v j⟫ = 0 := by
    intro i j h
    rw [sc, sc, real_inner_smul_left, real_inner_smul_right, h, mul_zero, mul_zero]
  let σ : Equiv.Perm Face := HearingTetrahedra.Wave.FirstArrival.Four.permutation
    (show Four b a c d from ⟨f.ab.symm, f.bc, f.bd, f.ac, f.ad, f.cd⟩)
  have total : steps v b + steps v a + steps v c + steps v d = 0 := by
    have hb := (Equiv.sum_comp σ (grad v)).trans (grad_sum v)
    simp only [Fin.sum_univ_four] at hb
    change grad v b + grad v a + grad v c + grad v d = 0 at hb
    rw [sc, sc, sc, sc, ← smul_add, ← smul_add, ← smul_add, hb, smul_zero]
  have eb : steps v b = -(steps v a + steps v c + steps v d) := by
    rw [eq_neg_iff_add_eq_zero, ← total]
    abel
  have ac := dot a c h02
  have ad := dot a d h03
  have cd := dot c d h23
  have ca : ⟪steps v c, steps v a⟫ = 0 := by rw [real_inner_comm]; exact ac
  have da : ⟪steps v d, steps v a⟫ = 0 := by rw [real_inner_comm]; exact ad
  have dc : ⟪steps v d, steps v c⟫ = 0 := by rw [real_inner_comm]; exact cd
  have s : ∀ x : Face, x = a ∨ x = c ∨ x = d →
      ‖steps v x‖ ^ 2 + ⟪steps v b, steps v x⟫ = 0 := by
    intro x hx
    rw [← real_inner_self_eq_norm_sq, eb, inner_neg_left, inner_add_left, inner_add_left]
    rcases hx with rfl | rfl | rfl
    · rw [ca, da]; ring
    · rw [ac, dc]; ring
    · rw [ad, cd]; ring
  have hsing : (SupportLabel.single true).Holds v := by
    have e : ∀ i : Fin 3, σ i.succ = a ∨ σ i.succ = c ∨ σ i.succ = d := by
      intro i
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have z : ∀ i : Fin 3, ‖steps v (σ i.succ)‖ ^ 2 + ⟪steps v (σ 0), steps v (σ i.succ)⟫ = 0 :=
      fun i => s _ (e i)
    exact ⟨σ, fun i => (z i).le, z 0, z 1, iff_of_true (z 2) rfl⟩
  obtain ⟨l, hl, hold, _⟩ := hs
  have he : SupportLabel.single true = l := geometric_label_unique v hv hsing hold
  subst he
  exact hl

/-- The least contact hull of a planar census row carries the planar hinge
certificate. -/
theorem planar_census_certificate (hv : AffineIndependent ℝ v) (hs : WaveShape v)
    {L : ℝ} (hL : 0 < L) (clock : firstActive v = (L : WithTop ℝ))
    (P : PhysicalRow v hv L hL) (planar : PlanarRow P.row) :
    ∃ (a b c d : Face) (X Y Z : Point),
      PlanarHingeCertificate v a b c d X Y Z ∧ P.contact = contactSet (X, Y, Z) := by
  obtain ⟨hQ, howner, hzero⟩ := planar
  -- the face labels of the row
  have ne : ∀ i j : Fin 4, i ≠ j → P.ρ i ≠ P.ρ j := fun i j h => P.ρ.injective.ne h
  have f : Four (P.ρ 0) (P.ρ 1) (P.ρ 2) (P.ρ 3) :=
    ⟨ne 0 1 (by decide), ne 0 2 (by decide), ne 0 3 (by decide),
      ne 1 2 (by decide), ne 1 3 (by decide), ne 2 3 (by decide)⟩
  have hskew : P.row.key.skew = 1 := by
    have h := P.row.shape
    revert h howner
    cases P.row.owner <;> intro howner h <;>
      first
      | exact absurd rfl howner
      | exact h.2.1
      | exact absurd h.1 hQ.ne
  have hφ : areaFrozenAngle v L hL P.ρ P.row.key = 0 := by
    have hz := hzero
    rw [← row_frozen_angle P]
    rw [P.frozen_computed] at hz ⊢
    unfold areaFrozen frozenOfAngle at hz ⊢
    by_cases hd : P.row.key.den (Real.tan (areaFrozenAngle v L hL P.ρ P.row.key)) = 0
    · simp [hd, Frozen.isZeroAngle] at hz
    · simp [hd] at hz ⊢
      exact hz
  -- normals in period coordinates
  set w := periodVertices v L hL with hw
  have hwi : AffineIndependent ℝ w := affineIndependent_periodVertices hv L hL
  have hc : (0 : ℝ) < 2 / L := div_pos two_pos hL
  set n : Fin 4 → Vec := fun i => Geometry.baryNormal w (P.ρ i) with hn
  have bal : n 0 + n 1 + n 2 + n 3 = 0 := Geometry.bary_balance w P.ρ
  have gradw : ∀ i : Face, grad w i = (L / 2) • grad v i := by
    intro i
    have h := grad_smul v hv hc i
    rw [inv_div] at h
    exact h
  have ndot : ∀ i j : Fin 4, n i ⬝ᵥ n j = (L / 2) ^ 2 * ⟪grad v (P.ρ i), grad v (P.ρ j)⟫ := by
    intro i j
    rw [hn]
    change Geometry.baryNormal w (P.ρ i) ⬝ᵥ Geometry.baryNormal w (P.ρ j) = _
    rw [HearingTetrahedra.Wave.FirstArrival.baryNormal_dot w hwi, gradw, gradw,
      real_inner_smul_left,
      real_inner_smul_right]
    ring
  have hL2 : ((L / 2) ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (div_pos hL two_pos).ne'
  have right : ∀ i j : Fin 4, n i ⬝ᵥ n j = 0 → ⟪grad v (P.ρ i), grad v (P.ρ j)⟫ = 0 := by
    intro i j h
    rw [ndot] at h
    exact (mul_eq_zero.mp h).resolve_left hL2
  -- the zero frozen angle
  have h01 : n 0 ⬝ᵥ n 0 + n 0 ⬝ᵥ n 1 = 0 := by
    have hsin := row_frozen_sin P
    rw [hφ, Real.sin_zero, eq_comm, div_eq_zero_iff] at hsin
    have h := hsin.resolve_right P.row.key.Qpos.ne'
    have h0 : 0 < len (n 0) := rowArea_pos P 0
    have h1 : 0 < len (n 1) := rowArea_pos P 1
    have hcos := Geometry.dot_cos (n 0) (n 1) h0 h1
    have ang : P.row.key.angle = opening (n 0) (n 1) := row_key_angle P
    change len (n 0) - len (n 1) * Real.cos P.row.key.angle = 0 at h
    rw [← ang] at hcos
    have hsq : n 0 ⬝ᵥ n 0 = len (n 0) ^ 2 := (AreaNormals.len_sq _).symm
    rw [hsq]
    linear_combination len (n 0) * h + hcos
  have h023 : n 0 ⬝ᵥ n 2 + n 0 ⬝ᵥ n 3 = 0 := by
    have h := congrArg (fun x => n 0 ⬝ᵥ x) bal
    simp only [dotProduct_add, dotProduct_zero] at h
    linarith
  -- the right skew
  have hcross : (n 0 ⨯₃ n 1) ⬝ᵥ (n 2 ⨯₃ n 3) = 0 := by
    have hk : P.row.key.skew = Geometry.edgeSkew (n 0) (n 1) (n 2) (n 3) := by
      rw [P.key_computed]
      rfl
    rw [hskew, Geometry.edgeSkew, eq_comm] at hk
    have hden : len (n 0 ⨯₃ n 1) * len (n 2 ⨯₃ n 3) ≠ 0 := by
      intro h
      rw [h, div_zero] at hk
      exact zero_ne_one hk
    rw [div_eq_one_iff_eq hden] at hk
    have hsq := congrArg (fun x : ℝ => x ^ 2) hk
    simp only [mul_pow, AreaNormals.len_sq] at hsq
    rw [cross_dot_cross] at hsq
    have : ((n 0 ⨯₃ n 1) ⬝ᵥ (n 2 ⨯₃ n 3)) ^ 2 = 0 := by
      rw [dotProduct_comm (n 2 ⨯₃ n 3) (n 0 ⨯₃ n 1)] at hsq
      nlinarith [hsq]
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have hsum : (n 2 + n 3) ⬝ᵥ (n 2 + n 3) ≠ 0 := by
    intro h
    have hz : n 2 + n 3 = 0 := dotProduct_self_eq_zero.mp h
    have hpos : 0 < P.row.key.Q := P.row.key.Qpos
    rw [row_key_Q] at hpos
    change 0 < len (n 2 + n 3) at hpos
    rw [hz] at hpos
    simp [len] at hpos
  have h02 : n 0 ⬝ᵥ n 2 = 0 := by
    rw [cross_dot_cross] at hcross
    have e3 : n 0 ⬝ᵥ n 3 = -(n 0 ⬝ᵥ n 2) := by linarith
    have e1 : n 1 = -(n 0 + n 2 + n 3) := by
      rw [eq_neg_iff_add_eq_zero, ← bal]
      abel
    have e : n 1 ⬝ᵥ (n 2 + n 3) = -((n 2 + n 3) ⬝ᵥ (n 2 + n 3)) := by
      rw [e1, neg_dotProduct, add_assoc, add_dotProduct, dotProduct_add (n 0), h023,
        zero_add]
    have h : (n 0 ⬝ᵥ n 2) * (n 1 ⬝ᵥ (n 2 + n 3)) = 0 := by
      rw [dotProduct_add]
      rw [e3] at hcross
      linear_combination hcross
    rw [e, mul_neg, neg_eq_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hsum
  have h03 : n 0 ⬝ᵥ n 3 = 0 := by linarith
  have g02 := right 0 2 h02
  have g03 := right 0 3 h03
  set c := P.ρ 2 with hcdef
  set d := P.ρ 3 with hddef
  set A := ‖grad v c‖ ^ 2 with hA
  set B := ‖grad v d‖ ^ 2 with hB
  set k := ⟪grad v c, grad v d⟫ with hk
  have hk0 : k ≠ 0 := not_three_right_faces hv hs f g02 g03
  have hA0 : 0 < A := pow_pos
    (norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv c)) 2
  have hB0 : 0 < B := pow_pos
    (norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv d)) 2
  have normS : ‖grad v c + grad v d‖ ^ 2 = A + B + 2 * k := by
    rw [norm_add_sq_real, hA, hB, hk]
    ring
  have hS : 0 < A + B + 2 * k := by
    rw [← normS]
    refine pow_pos (norm_pos_iff.mpr fun h => hsum ?_) 2
    have e : (n 2 + n 3) ⬝ᵥ (n 2 + n 3) = (L / 2) ^ 2 * ‖grad v c + grad v d‖ ^ 2 := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, ndot, ndot, ndot, ndot,
        ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      ring
    rw [e, h, norm_zero]
    ring
  -- the marked point and the active foot
  set X := mirrorFoot v P.ρ P.s with hX
  set F := activeFoot v P.ρ P.t with hF
  have line : ∀ (m p q : Face) (r : ℝ), m ≠ p → m ≠ q → bary v m (v p + r • (v q - v p)) = 0 := by
    intro m p q r hp hq
    have e : v p + r • (v q - v p) = (1 - r) • v p + r • v q := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [e, bary_combination m _ _ (sub_add_cancel 1 r), FourFacePaths.bary_vertex v hv,
      FourFacePaths.bary_vertex v hv, if_neg hp, if_neg hq, mul_zero, mul_zero, add_zero]
  have xa : bary v (P.ρ 0) X = 0 := line _ _ _ _ f.ac f.ad
  have xb : bary v (P.ρ 1) X = 0 := line _ _ _ _ f.bc f.bd
  have fc : bary v c F = 0 := line _ _ _ _ f.ac.symm f.bc.symm
  have fd : bary v d F = 0 := line _ _ _ _ f.ad.symm f.bd.symm
  -- normals and the foot displacement in physical units
  have nn : ∀ i : Fin 4, toLp 2 (n i) = -((L / 2) • grad v (P.ρ i)) := by
    intro i
    rw [hn]
    change toLp 2 (Geometry.baryNormal w (P.ρ i)) = _
    rw [HearingTetrahedra.Wave.FirstArrival.baryNormal_eq_outwardGradient w hwi, outwardGradient,
      toLp_ofLp, gradw]
  have disp : toLp 2 (AreaNormals.footDisplacement w P.ρ P.s P.t) = (2 / L) • (F - X) := by
    rw [AreaNormals.footDisplacement, toLp_ofLp]
    have e : ∀ i, w i = (2 / L) • v i := fun i => rfl
    rw [e, e, e, e, hF, hX]
    unfold activeFoot mirrorFoot
    module
  obtain ⟨μ, hμ⟩ := P.radial
  set κ : ℝ := μ * L ^ 2 / 4 with hκ
  have radial : X - F = κ • (grad v c + grad v d) := by
    have h := congrArg (toLp 2) hμ
    change toLp 2 (AreaNormals.footDisplacement w P.ρ P.s P.t) = toLp 2 (μ • (n 2 + n 3)) at h
    rw [disp, toLp_smul, toLp_add, nn, nn, ← hcdef, ← hddef] at h
    have h' := congrArg (fun z : Point => (-(L / 2)) • z) h
    have e1 : (-(L / 2)) • ((2 / L) • (F - X)) = X - F := by
      rw [smul_smul]
      have : -(L / 2) * (2 / L) = -1 := by field_simp
      rw [this, neg_one_smul, neg_sub]
    have e2 : (-(L / 2)) • (μ • (-((L / 2) • grad v c) + -((L / 2) • grad v d))) =
        κ • (grad v c + grad v d) := by
      rw [hκ]
      module
    exact e1.symm.trans (h'.trans e2)
  have xc' : bary v c X = κ * (A + k) := by
    have h := bary_sub v c X F
    rw [fc, sub_zero, radial, real_inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq] at h
    exact h
  have xd' : bary v d X = κ * (B + k) := by
    have h := bary_sub v d X F
    rw [fd, sub_zero, radial, real_inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_comm (grad v c)] at h
    rw [h, add_comm]
  have total : bary v (P.ρ 0) X + bary v (P.ρ 1) X + bary v c X + bary v d X = 1 := by
    have h := (Equiv.sum_comp P.ρ (fun i => bary v i X)).trans (bary_sum v X)
    simp only [Fin.sum_univ_four] at h
    exact h
  have κS : κ * (A + B + 2 * k) = 1 := by
    rw [xa, xb, xc', xd'] at total
    linear_combination total
  have κe : κ = 1 / (A + B + 2 * k) := (eq_div_iff hS.ne').mpr κS
  have xc : bary v c X = (A + k) / (A + B + 2 * k) := by
    rw [xc', κe, one_div, inv_mul_eq_div]
  have xd : bary v d X = (B + k) / (A + B + 2 * k) := by
    rw [xd', κe, one_div, inv_mul_eq_div]
  -- the unfolded chord has the physical period as its length
  have chord : ‖faceMirror v d X - faceMirror v c X‖ = L := by
    have coeff : ∀ (i : Fin 4), i = 2 ∨ i = 3 →
        toLp 2 ((2 * (AreaNormals.footDisplacement w P.ρ P.s P.t ⬝ᵥ
          Geometry.unitVec (n i))) • Geometry.unitVec (n i)) =
        (-(4 / L) * (bary v (P.ρ i) X / ‖grad v (P.ρ i)‖ ^ 2)) • grad v (P.ρ i) := by
      intro i hi
      have fi : bary v (P.ρ i) F = 0 := by
        rcases hi with rfl | rfl
        exacts [fc, fd]
      have hg : ‖grad v (P.ρ i)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv _)
      have hlen : len (n i) = (L / 2) * ‖grad v (P.ρ i)‖ := by
        rw [AreaNormals.len_eq_norm, nn, norm_neg, norm_smul,
          Real.norm_of_nonneg (div_pos hL two_pos).le]
      have hdot : AreaNormals.footDisplacement w P.ρ P.s P.t ⬝ᵥ n i = bary v (P.ρ i) X := by
        have h : ⟪toLp 2 (n i), toLp 2 (AreaNormals.footDisplacement w P.ρ P.s P.t)⟫ =
            AreaNormals.footDisplacement w P.ρ P.s P.t ⬝ᵥ n i := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial]
        rw [← h, nn, disp, inner_neg_left, real_inner_smul_left, real_inner_smul_right]
        have b := bary_sub v (P.ρ i) X F
        rw [fi, sub_zero] at b
        rw [b, ← neg_sub X F, inner_neg_right]
        field_simp
      rw [Geometry.unitVec, dotProduct_smul, hdot, smul_smul, toLp_smul, nn, hlen,
        smul_neg, smul_smul, ← neg_smul, smul_eq_mul]
      congr 1
      field_simp
      ring
    have m := P.measured
    change len (Geometry.mirrorChord (Geometry.unitVec (n 2)) (Geometry.unitVec (n 3))
      (AreaNormals.footDisplacement w P.ρ P.s P.t)) = 2 at m
    rw [AreaNormals.len_eq_norm, Geometry.mirrorChord, toLp_sub, coeff 3 (Or.inr rfl),
      coeff 2 (Or.inl rfl), ← hcdef, ← hddef] at m
    have e : (-(4 / L) * (bary v d X / ‖grad v d‖ ^ 2)) • grad v d -
        (-(4 / L) * (bary v c X / ‖grad v c‖ ^ 2)) • grad v c =
        (2 / L) • (faceMirror v d X - faceMirror v c X) := by
      unfold faceMirror
      module
    rw [e, norm_smul, Real.norm_of_nonneg hc.le] at m
    field_simp at m
    linarith
  have active : ActiveEdge v (P.ρ 0) (P.ρ 1) := by
    refine ⟨f.ab, fun ⟨m, hm, he⟩ => P.active (m : ℤ) ?_⟩
    have ho : opening (Geometry.baryNormal w (P.ρ 0)) (Geometry.baryNormal w (P.ρ 1)) =
        dihedral v (P.ρ 0) (P.ρ 1) := by
      rw [HearingTetrahedra.Wave.FirstArrival.opening_baryNormal_eq_dihedral w hwi f.ab]
      exact dihedral_smul v hv hc _ _
    change Real.pi / opening (Geometry.baryNormal w (P.ρ 0))
      (Geometry.baryNormal w (P.ρ 1)) = _
    rw [ho, he]
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast
    field_simp
  have cyc : P.cycle = (X, P.cycle.2.1, P.cycle.2.2) := Prod.ext P.cycle_contact rfl
  have feas := P.cycle_feasible
  have least := P.cycle_least
  have per := P.cycle_clock
  rw [cyc] at feas least per
  obtain ⟨Y, Z, cert, hset⟩ := planar_certificate_of_chord hv hs f clock active feas least per
    xa xb g02 g03 hA.symm hB.symm hk.symm hk0 hS xc xd chord hL
  refine ⟨P.ρ 0, P.ρ 1, c, d, X, Y, Z, cert, ?_⟩
  rw [PhysicalRow.contact, cyc]
  exact hset

end HearingTetrahedra.Wave.OrbitCover
