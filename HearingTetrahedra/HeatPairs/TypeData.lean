import HearingTetrahedra.Rigidity.Statements
import HearingTetrahedra.HeatPairs.Crelle
import HearingTetrahedra.HeatPairs.Radius
/-!
For each realized type, a `FourContactRow` at `3 * volume v * Main.cumulativeRadius` has numerator zero for the types `pair true`, `triangle true` and `single true`, a nonzero numerator for `pair false` and `triangle false`, and the numerator `-2 * S.weightProduct` for `interior 2`.
The thirteen pairs compare both types at equal volume, radius and leading coefficient.
-/
noncomputable section
namespace HearingTetrahedra.HeatPairs
open TetraGram CumulativeOrders ContactTypes WithLp StrictTie
open scoped RealInnerProductSpace BigOperators InnerProductSpace
private def rowOrder : Fin 3 → Equiv.Perm Face :=
  ![Equiv.refl _, Equiv.swap 2 3, (Equiv.swap 1 2).trans (Equiv.swap 1 3)]
private theorem points_eq_chart (v : Face → Point) (k : Fin 3) :
    points v k = supportChart (steps v) (rowOrder k) := by
  have hb : steps v 0 + steps v 1 + steps v 2 + steps v 3 = 0 := by
    have he := congrArg (toLp 2) (AreaNormals.outward_balance v (Equiv.refl Face))
    simpa [steps, Equiv.refl_apply, toLp_add, toLp_zero] using he
  have hl := eq_neg_of_add_eq_zero_right hb; funext j
  fin_cases k <;> fin_cases j <;> simp [points, supportChart,
    cumulativeOrdersOfSteps, cumulativeOrders, rowOrder, Equiv.swap_apply_def,
    Matrix.cons_val, hl]
/-- The normalized cumulative radius recovers the raw certificate maximum. -/
theorem three_volume_mul_cumulativeRadius {v : Face → Point}
    (hv : AffineIndependent ℝ v) :
    3 * volume v * Rigidity.cumulativeRadius v = rawMaximum v := by
  unfold Rigidity.cumulativeRadius rawMaximum
  have hvol : volume v ≠ 0 := (volume_pos v hv).ne'
  rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hvol)]
private theorem certificate_radius_le_rawMaximum (v : Face → Point) (j : Fin 3) :
    (certificate v j).radius ≤ rawMaximum v := by
  unfold rawMaximum
  fin_cases j
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)
private theorem physicalRadius_eq_of_chart {v : Face → Point}
    (hv : AffineIndependent ℝ v) (σ : Equiv.Perm Face)
    (g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ σ) k))
    {R : ℝ} (hle : ∀ k, (g k).radius ≤ R) (hex : ∃ k, (g k).radius = R) :
    3 * volume v * Rigidity.cumulativeRadius v = R := by
  classical
  obtain ⟨π, H⟩ := chart_fields v hv σ g
  have hr (k : Fin 3) : (g k).radius = (certificate v (π k)).radius := (H k).choose_spec.1
  have hcert_le (j : Fin 3) : (certificate v j).radius ≤ R := by
    have e := hr (π.symm j); rw [Equiv.apply_symm_apply] at e
    rw [← e]; exact hle (π.symm j)
  have hle' : rawMaximum v ≤ R := by
    unfold rawMaximum
    exact max_le (hcert_le 0) (max_le (hcert_le 1) (hcert_le 2))
  obtain ⟨k, hk⟩ := hex
  have hge : R ≤ rawMaximum v := by
    rw [← hk, hr k]; exact certificate_radius_le_rawMaximum v (π k)
  rw [three_volume_mul_cumulativeRadius hv, le_antisymm hle' hge]
private theorem signedCrelleNumerator_eq_numerator (v : Face → Point) (σ : Equiv.Perm Face) :
    signedCrelleNumerator v σ = numerator (supportChart (steps v) σ) := by
  simp only [signedCrelleNumerator, supportChart, numerator, Matrix.cons_val, zero_sub,
    norm_neg, norm_sub_rev]
private theorem numerator_chart_dots {a b c d : Point} (hbal : a + b + c + d = 0) :
    numerator (![0, a, a + b, -c] : Face → Point) =
      2 * (⟪a, d⟫ * ⟪b, c⟫ - ⟪a, b⟫ * ⟪c, d⟫ - ⟪a, c⟫ * ⟪b, d⟫) := by
  have hd : d = -(a + b + c) := eq_neg_of_add_eq_zero_right hbal
  rw [hd]
  simp [numerator, norm_add_sq_real, inner_add_left, inner_add_right,
    inner_neg_left, inner_neg_right, neg_add_rev, norm_neg, real_inner_comm]
  ring
private theorem signedCrelleNumerator_eq_signedSum (v : Face → Point) (σ : Equiv.Perm Face) :
    signedCrelleNumerator v σ =
      AreaNormals.CrelleRelation.signedSum (‖steps v (σ 0)‖ ^ 2)
        (‖steps v (σ 0) + steps v (σ 1)‖ ^ 2) (‖-steps v (σ 2)‖ ^ 2)
        ⟪steps v (σ 0), steps v (σ 0) + steps v (σ 1)⟫_ℝ
        ⟪steps v (σ 0), -steps v (σ 2)⟫_ℝ
        ⟪steps v (σ 0) + steps v (σ 1), -steps v (σ 2)⟫_ℝ := by
  let X := steps v (σ 0)
  let Z := X + steps v (σ 1)
  let Y := -steps v (σ 2)
  change ‖Z‖ ^ 2 * ‖X - Y‖ ^ 2 - ‖X‖ ^ 2 * ‖Y - Z‖ ^ 2 -
      ‖Y‖ ^ 2 * ‖Z - X‖ ^ 2 =
    AreaNormals.CrelleRelation.signedSum (‖X‖ ^ 2) (‖Z‖ ^ 2) (‖Y‖ ^ 2)
      ⟪X, Z⟫_ℝ ⟪X, Y⟫_ℝ ⟪Z, Y⟫_ℝ
  unfold AreaNormals.CrelleRelation.signedSum
  simp only [norm_sub_sq_real, real_inner_comm]
  ring
private def chartRow (v : Face → Point) (σ : Equiv.Perm Face)
    (g : Row (supportChart (steps v) σ)) (hpos : ∀ i, 0 < g.weight i) :
    FourContactRow v where
  order := σ
  center := mean (supportChart (steps v) σ) g.weight
  weight₀ := g.weight 1
  weight₁ := g.weight 2
  weight₂ := g.weight 3
  radius := g.radius
  center_eq := by simp [mean, Fin.sum_univ_four, supportChart, Matrix.cons_val]
  center_norm := by simpa [supportChart, Matrix.cons_val] using g.touches 0 (hpos 0)
  first_contact := by simpa [supportChart, Matrix.cons_val] using g.touches 1 (hpos 1)
  second_contact := by simpa [supportChart, Matrix.cons_val] using g.touches 2 (hpos 2)
  third_contact := by simpa [supportChart, Matrix.cons_val] using g.touches 3 (hpos 3)
/-- Every nonempty strict type carries a four-contact row at the physical radius. -/
theorem strict_row {v : Face → Point} (hv : AffineIndependent ℝ v) {m : ℕ}
    (h : Interior v m) (hm : 0 < m) :
    ∃ r : FourContactRow v, r.radius = 3 * volume v * Rigidity.cumulativeRadius v := by
  classical
  have hcard : 0 < (winners v).card := by rw [h.1]; exact hm
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
  have hkmax : ∀ j, (certificate v j).radius ≤ (certificate v k).radius := by
    simpa [winners] using hk
  have hcum : (certificate v k).radius = 3 * volume v * Rigidity.cumulativeRadius v := by
    rw [three_volume_mul_cumulativeRadius hv, rawMaximum, ← le_antisymm
      (max_le (hkmax 0) (max_le (hkmax 1) (hkmax 2)))
      (certificate_radius_le_rawMaximum v k)]
  let σ := rowOrder k
  let p := points v k
  have hchart : p = supportChart (steps v) σ := points_eq_chart v k
  let g : Row (supportChart (steps v) σ) :=
    { weight := (certificate v k).weight
      simplex := (certificate v k).simplex
      radius := (certificate v k).radius
      encloses i := by simpa only [p, hchart] using (certificate v k).encloses i
      touches i hi := by simpa only [p, hchart] using (certificate v k).touches i hi }
  have hpos : ∀ i, 0 < g.weight i := h.2 k hk
  refine ⟨chartRow v σ g hpos, ?_⟩
  simpa only [chartRow, g] using hcum
private def triangleContactRow (v : Face → Point) (σ : Equiv.Perm Face) (O : Point) {R : ℝ}
    (B : PositiveBall
      (![0, steps v (σ 0), steps v (σ 0) + steps v (σ 1)] : Fin 3 → Point) O R)
    (hY : ‖-steps v (σ 2) - O‖ = R) : FourContactRow v :=
  let w := Classical.choose B.2
  { order := σ
    center := O
    weight₀ := w 1
    weight₁ := w 2
    weight₂ := 0
    radius := R
    center_eq := by
      have hm := (Classical.choose_spec B.2).2.2
      simp only [Fin.sum_univ_three, Matrix.cons_val, smul_zero, zero_add] at hm; simpa [w, zero_smul, add_zero] using hm.symm
    center_norm := by simpa using B.1 0
    first_contact := by simpa using B.1 1
    second_contact := by simpa using B.1 2
    third_contact := hY }
private theorem triangle_numerator_zero_of_both {v : Face → Point}
    (σ : Equiv.Perm Face) {O : Point} {R : ℝ}
    (B : PositiveBall
      (![0, steps v (σ 0), steps v (σ 0) + steps v (σ 1)] : Fin 3 → Point) O R)
    (hY : ‖-steps v (σ 2) - O‖ = R)
    (hC : ‖(steps v (σ 0) + steps v (σ 1)) - (-steps v (σ 2)) - O‖ = R) :
    signedCrelleNumerator v σ = 0 := by
  let X := steps v (σ 0)
  let Z := steps v (σ 0) + steps v (σ 1)
  let Y := -steps v (σ 2)
  change PositiveBall (![0, X, Z] : Fin 3 → Point) O R at B
  change ‖Y - O‖ = R at hY
  change ‖(Z - Y) - O‖ = R at hC
  obtain ⟨hball, w, hw, _, hmean⟩ := B
  let i := w 1
  let j := w 2
  have hi : 0 < i := hw 1
  have hO : O = i • X + j • Z := by
    simpa [Fin.sum_univ_three, i, j, Matrix.cons_val] using hmean.symm
  have hO0 : ‖O‖ = R := by simpa using hball 0
  have hXc : ‖X - O‖ = R := by simpa using hball 1
  have hZc : ‖Z - O‖ = R := by simpa using hball 2
  have dot (p : Point) (hp : ‖p - O‖ = R) : 2 * ⟪p, O⟫_ℝ = ‖p‖ ^ 2 := by
    have e := norm_sub_sq_real p O
    rw [hp, hO0] at e
    linarith
  have hZdot := dot Z hZc
  have hYdot := dot Y hY
  have hCdot := dot (Z - Y) hC
  have hz : ‖Z‖ ^ 2 = 2 * (i * ⟪X, Z⟫_ℝ + j * ‖Z‖ ^ 2) := by
    have e := hZdot
    rw [hO] at e
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at e
    have hzx : ⟪Z, X⟫_ℝ = ⟪X, Z⟫_ℝ := real_inner_comm _ _
    rw [hzx] at e
    linarith
  have hy : ‖Y‖ ^ 2 = 2 * (i * ⟪X, Y⟫_ℝ + j * ⟪Z, Y⟫_ℝ) := by
    have e := hYdot
    rw [hO] at e
    simp only [inner_add_right, real_inner_smul_right] at e
    have hyx : ⟪Y, X⟫_ℝ = ⟪X, Y⟫_ℝ := real_inner_comm _ _
    have hyz : ⟪Y, Z⟫_ℝ = ⟪Z, Y⟫_ℝ := real_inner_comm _ _
    rw [hyx, hyz] at e
    linarith
  have hm : ⟪Z, Y⟫_ℝ = ‖Y‖ ^ 2 := by
    have e := hCdot
    rw [norm_sub_sq_real Z Y, inner_sub_left, mul_sub, hZdot, hYdot] at e
    linarith
  have hslack := AreaNormals.CrelleRelation.triangle_slack (‖X‖ ^ 2) (‖Z‖ ^ 2) (‖Y‖ ^ 2)
    ⟪X, Z⟫_ℝ ⟪X, Y⟫_ℝ ⟪Z, Y⟫_ℝ i j hz hy
  have hprod : i * AreaNormals.CrelleRelation.signedSum (‖X‖ ^ 2) (‖Z‖ ^ 2) (‖Y‖ ^ 2)
      ⟪X, Z⟫_ℝ ⟪X, Y⟫_ℝ ⟪Z, Y⟫_ℝ = 0 := by
    rw [hslack, hm, sub_self, mul_zero]
  have hsum : AreaNormals.CrelleRelation.signedSum (‖X‖ ^ 2) (‖Z‖ ^ 2) (‖Y‖ ^ 2)
      ⟪X, Z⟫_ℝ ⟪X, Y⟫_ℝ ⟪Z, Y⟫_ℝ = 0 :=
    (mul_eq_zero.mp hprod).resolve_left hi.ne'
  rw [signedCrelleNumerator_eq_signedSum]
  exact hsum
private theorem triangle_numerator_pos_of_single {v : Face → Point}
    (hv : AffineIndependent ℝ v) (σ : Equiv.Perm Face) {O : Point} {R : ℝ}
    (B : PositiveBall
      (![0, steps v (σ 0), steps v (σ 0) + steps v (σ 1)] : Fin 3 → Point) O R)
    (hY : ‖-steps v (σ 2) - O‖ = R)
    (hC : ‖(steps v (σ 0) + steps v (σ 1)) - (-steps v (σ 2)) - O‖ < R) :
    0 < signedCrelleNumerator v σ := by
  let X := steps v (σ 0)
  let Z := steps v (σ 0) + steps v (σ 1)
  let Y := -steps v (σ 2)
  change PositiveBall (![0, X, Z] : Fin 3 → Point) O R at B
  change ‖Y - O‖ = R at hY
  change ‖(Z - Y) - O‖ < R at hC
  obtain ⟨hball, w, hw, _, hmean⟩ := B
  let i := w 1
  let j := w 2
  have hi : 0 < i := hw 1
  have hj : 0 < j := hw 2
  have hO : O = i • X + j • Z := by
    simpa [Fin.sum_univ_three, i, j, Matrix.cons_val] using hmean.symm
  have hO0 : ‖O‖ = R := by simpa using hball 0
  have hZc : ‖Z - O‖ = R := by simpa using hball 2
  have dot (p : Point) (hp : ‖p - O‖ = R) : 2 * ⟪p, O⟫_ℝ = ‖p‖ ^ 2 := by
    have e := norm_sub_sq_real p O
    rw [hp, hO0] at e
    linarith
  have hZdot := dot Z hZc
  have hYdot := dot Y hY
  have hz : ‖Z‖ ^ 2 = 2 * (i * ⟪X, Z⟫_ℝ + j * ‖Z‖ ^ 2) := by
    have e := hZdot
    rw [hO] at e
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at e
    have hzx : ⟪Z, X⟫_ℝ = ⟪X, Z⟫_ℝ := real_inner_comm _ _
    rw [hzx] at e
    linarith
  have hy : ‖Y‖ ^ 2 = 2 * (i * ⟪X, Y⟫_ℝ + j * ⟪Z, Y⟫_ℝ) := by
    have e := hYdot
    rw [hO] at e
    simp only [inner_add_right, real_inner_smul_right] at e
    have hyx : ⟪Y, X⟫_ℝ = ⟪X, Y⟫_ℝ := real_inner_comm _ _
    have hyz : ⟪Y, Z⟫_ℝ = ⟪Z, Y⟫_ℝ := real_inner_comm _ _
    rw [hyx, hyz] at e
    linarith
  have hC_sq : ‖(Z - Y) - O‖ ^ 2 < R ^ 2 :=
    pow_lt_pow_left₀ hC (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  have hCnorm : ‖(Z - Y) - O‖ ^ 2 = R ^ 2 + 2 * ‖Y‖ ^ 2 - 2 * ⟪Z, Y⟫_ℝ := by
    rw [norm_sub_sq_real (Z - Y) O, norm_sub_sq_real Z Y, hO0,
      inner_sub_left, mul_sub, hZdot, hYdot]
    ring
  have hin : ‖Y‖ ^ 2 < ⟪Z, Y⟫_ℝ := by
    rw [hCnorm] at hC_sq
    linarith
  have hXne : steps v (σ 0) ≠ 0 := by
    intro hX0
    have heq : supportChart (steps v) σ 0 = supportChart (steps v) σ 1 := by
      simp [supportChart, hX0]
    exact (by decide : (0 : Face) ≠ 1) ((areaChart_independent v hv σ).injective heq)
  have hZne : steps v (σ 0) + steps v (σ 1) ≠ 0 := by
    intro hZ0
    have heq : supportChart (steps v) σ 0 = supportChart (steps v) σ 2 := by
      simp [supportChart, hZ0]
    exact (by decide : (0 : Face) ≠ 2) ((areaChart_independent v hv σ).injective heq)
  have hx : 0 < ‖X‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hXne)
  have hz0 : 0 < ‖Z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hZne)
  have hpos := AreaNormals.CrelleRelation.triangle_single_pos (‖X‖ ^ 2) (‖Z‖ ^ 2) (‖Y‖ ^ 2)
    ⟪X, Z⟫_ℝ ⟪X, Y⟫_ℝ ⟪Z, Y⟫_ℝ i j hx hz0 hi hj hin hz hy
  rw [signedCrelleNumerator_eq_signedSum]
  exact hpos
/-- A tetrahedron of a triangle type has an order with four contacts at the cumulative radius. Its Crelle numerator is zero exactly for the type `triangle true`. -/
theorem triangle_row_numerator {v : Face → Point} (hv : AffineIndependent ℝ v)
    {both : Bool} (h : Triangle v both) :
    ∃ r : FourContactRow v,
      r.radius = 3 * volume v * Rigidity.cumulativeRadius v ∧ 0 < r.radius ∧
      (signedCrelleNumerator v r.order = 0 ↔ both = true) := by
  obtain ⟨σ, O, R, B, hYle, hCle, ht, hb⟩ := h
  let X := steps v (σ 0)
  let Z := X + steps v (σ 1)
  let Y := -steps v (σ 2)
  let g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ σ) k) :=
    fun k => Classical.choice (row_exists (cumulativeOrdersOfSteps (steps v ∘ σ) k))
  have hI : AffineIndependent ℝ (![0, X, Z, Y] : Face → Point) := by
    simpa only [supportChart, X, Z, Y] using areaChart_independent v hv σ
  have hmin (k : Fin 3) : MinimumRadius (cumulativeOrders Z X Y k) (g k).radius := by
    simpa only [cumulativeOrdersOfSteps, Function.comp_apply, X, Z, Y] using (g k).minimum
  have hgap := triangle_pair_gap PlanarComparison.triangle_comparison hI B
    (by simpa only [Y] using hYle) (by simpa only [Z, Y] using hCle)
    (fun k => (g k).radius) hmin
  have hle : ∀ k, (g k).radius ≤ R := by
    intro k
    fin_cases k
    · rw [hgap.1]
    · rw [hgap.2.1]
    · exact hgap.2.2.le
  have hcum : 3 * volume v * Rigidity.cumulativeRadius v = R :=
    physicalRadius_eq_of_chart hv σ g hle ⟨0, hgap.1⟩
  have hRpos : 0 < R := by
    have hXne : steps v (σ 0) ≠ 0 := by
      intro hX0
      have heq : supportChart (steps v) σ 0 = supportChart (steps v) σ 1 := by
        simp [supportChart, hX0]
      exact (by decide : (0 : Face) ≠ 1) ((areaChart_independent v hv σ).injective heq)
    have h0 : ‖(0 : Point) - O‖ = R := by simpa using B.1 0
    have h1 : ‖X - O‖ = R := by simpa using B.1 1
    have h0' : 0 ≤ R := by rw [← h0]; exact norm_nonneg _
    rcases eq_or_lt_of_le h0' with hR | hR
    · exfalso
      have hOeq : (0 : Point) - O = 0 := norm_eq_zero.mp (h0.trans hR.symm)
      have hO : O = 0 := by simpa using hOeq
      have hXeq : X - O = 0 := norm_eq_zero.mp (h1.trans hR.symm)
      have hX0 : X = 0 := by simpa [hO] using hXeq
      exact hXne hX0
    · exact hR
  cases both with
  | true =>
      have hboth : ‖Y - O‖ = R ∧ ‖(Z - Y) - O‖ = R := by
        simpa only [Z, Y] using hb.mpr rfl
      let r := triangleContactRow v σ O B hboth.1
      have hzero : signedCrelleNumerator v σ = 0 :=
        triangle_numerator_zero_of_both σ B hboth.1 hboth.2
      refine ⟨r, ?_, ?_, ?_⟩
      · simpa [r, triangleContactRow] using hcum.symm
      · simpa [r, triangleContactRow] using hRpos
      · change signedCrelleNumerator v σ = 0 ↔ true = true
        simp [hzero]
  | false =>
      have hnotboth : ¬ (‖Y - O‖ = R ∧ ‖(Z - Y) - O‖ = R) := by
        intro hpair
        have hfalse : false = true := by simpa only [Z, Y] using hb.mp hpair
        exact (by decide : (false : Bool) ≠ true) hfalse
      by_cases hYeq : ‖Y - O‖ = R
      · have hCne : ‖(Z - Y) - O‖ ≠ R := fun hCeq => hnotboth ⟨hYeq, hCeq⟩
        have hClt : ‖(Z - Y) - O‖ < R := lt_of_le_of_ne hCle hCne
        let r := triangleContactRow v σ O B hYeq
        have hpos : 0 < signedCrelleNumerator v σ :=
          triangle_numerator_pos_of_single hv σ B hYeq hClt
        refine ⟨r, ?_, ?_, ?_⟩
        · simpa [r, triangleContactRow] using hcum.symm
        · simpa [r, triangleContactRow] using hRpos
        · change signedCrelleNumerator v σ = 0 ↔ false = true
          constructor
          · intro h0; exact False.elim ((ne_of_gt hpos) h0)
          · intro hfalse
            exact False.elim ((by decide : (false : Bool) ≠ true) hfalse)
      · have hCeq : ‖(Z - Y) - O‖ = R := ht.resolve_left hYeq
        have hYlt : ‖Y - O‖ < R := lt_of_le_of_ne hYle hYeq
        let τ : Equiv.Perm Face := (Equiv.swap 2 3).trans σ
        have hτ0 : steps v (τ 0) = steps v (σ 0) := by
          simp [τ, Equiv.swap_apply_def]
        have hτ1 : steps v (τ 1) = steps v (σ 1) := by
          simp [τ, Equiv.swap_apply_def]
        have hτ2 : τ 2 = σ 3 := by
          simp [τ]
        have hYτ_eq : -steps v (τ 2) = Z - Y := by
          rw [hτ2]
          have h3 : steps v (σ 3) =
              -(steps v (σ 0) + steps v (σ 1) + steps v (σ 2)) :=
            eq_neg_of_add_eq_zero_right (relabel_balance v σ)
          rw [h3]
          dsimp only [X, Z, Y]
          abel
        have hYτ : ‖-steps v (τ 2) - O‖ = R := by
          rw [hYτ_eq]
          exact hCeq
        have hCτ_eq : (steps v (τ 0) + steps v (τ 1)) - (-steps v (τ 2)) = Y := by
          rw [hτ0, hτ1, hYτ_eq]
          dsimp only [X, Z, Y]
          abel
        have hCτ : ‖(steps v (τ 0) + steps v (τ 1)) - (-steps v (τ 2)) - O‖ < R := by
          rw [hCτ_eq]
          exact hYlt
        have Bτ : PositiveBall
            (![0, steps v (τ 0), steps v (τ 0) + steps v (τ 1)] : Fin 3 → Point) O R := by
          simpa only [hτ0, hτ1] using B
        let r := triangleContactRow v τ O Bτ hYτ
        have hpos : 0 < signedCrelleNumerator v τ :=
          triangle_numerator_pos_of_single hv τ Bτ hYτ hCτ
        refine ⟨r, ?_, ?_, ?_⟩
        · simpa [r, triangleContactRow] using hcum.symm
        · simpa [r, triangleContactRow] using hRpos
        · change signedCrelleNumerator v τ = 0 ↔ false = true
          constructor
          · intro h0; exact False.elim ((ne_of_gt hpos) h0)
          · intro hfalse
            exact False.elim ((by decide : (false : Bool) ≠ true) hfalse)
private def pairContactRow (v : Face → Point) (σ : Equiv.Perm Face)
    (hx : ‖steps v (σ 0) - (1 / 2 : ℝ) • (steps v (σ 0) + steps v (σ 1))‖ =
      ‖steps v (σ 0) + steps v (σ 1)‖ / 2)
    (hy : ‖-steps v (σ 2) - (1 / 2 : ℝ) • (steps v (σ 0) + steps v (σ 1))‖ =
      ‖steps v (σ 0) + steps v (σ 1)‖ / 2) : FourContactRow v where
  order := σ
  center := (1 / 2 : ℝ) • (steps v (σ 0) + steps v (σ 1))
  weight₀ := 0
  weight₁ := 1 / 2
  weight₂ := 0
  radius := ‖steps v (σ 0) + steps v (σ 1)‖ / 2
  center_eq := by simp
  center_norm := half_norm _
  first_contact := hx
  second_contact := by
    have hZ : steps v (σ 0) + steps v (σ 1) -
        (1 / 2 : ℝ) • (steps v (σ 0) + steps v (σ 1)) =
        (1 / 2 : ℝ) • (steps v (σ 0) + steps v (σ 1)) := by module
    rw [hZ]; exact half_norm _
  third_contact := hy
/-- A tetrahedron of a pair type has an order with four contacts at the cumulative radius. Its Crelle numerator is zero exactly for the type `pair true`. -/
theorem pair_row_numerator {v : Face → Point} (hv : AffineIndependent ℝ v)
    {zero : Bool} (h : Pair v zero) :
    ∃ r : FourContactRow v,
      r.radius = 3 * volume v * Rigidity.cumulativeRadius v ∧ 0 < r.radius ∧
      (signedCrelleNumerator v r.order = 0 ↔ zero = true) := by
  obtain ⟨σ, hx, hy, hz⟩ := h
  let X := steps v (σ 0)
  let Z := X + steps v (σ 1)
  let Y := -steps v (σ 2)
  let R := ‖Z‖ / 2
  let g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ σ) k) :=
    fun k => Classical.choice (row_exists (cumulativeOrdersOfSteps (steps v ∘ σ) k))
  have hI : AffineIndependent ℝ (![0, X, Z, Y] : Face → Point) := by
    simpa only [supportChart, X, Z, Y] using areaChart_independent v hv σ
  have hg0 : (g 0).radius = R := by
    have h := (midpoint_fields (X := X) (Z := Z) (Y := Y) hx.le hy.le (g 0)).1
    simpa only [R] using h
  have hg1 : (g 1).radius = R := by
    have hy' : ‖(Z - Y) - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2 := by
      have e : (Z - Y) - (1 / 2 : ℝ) • Z = -(Y - (1 / 2 : ℝ) • Z) := by module
      rw [e, norm_neg]
      exact hy
    have h := (midpoint_fields (X := X) (Z := Z) (Y := Z - Y) hx.le hy'.le (g 1)).1
    simpa only [R] using h
  have hg2 : (g 2).radius < R := by
    have hm2 : MinimumRadius (cumulativeOrders Z X Y 2) (g 2).radius := by
      simpa only [cumulativeOrdersOfSteps, Function.comp_apply, X, Z, Y] using (g 2).minimum
    have h := diameter_gap_physical PlanarComparison.diameter_comparison hI hx.le hy.le hm2
    simpa only [R] using h
  have hle : ∀ k, (g k).radius ≤ R := by
    intro k
    fin_cases k
    · exact hg0.le
    · exact hg1.le
    · exact hg2.le
  have hcum : 3 * volume v * Rigidity.cumulativeRadius v = R :=
    physicalRadius_eq_of_chart hv σ g hle ⟨0, hg0⟩
  have hZne : Z ≠ 0 := by
    intro hZ0
    have hZraw : steps v (σ 0) + steps v (σ 1) = 0 := by
      simpa only [Z, X] using hZ0
    have heq : supportChart (steps v) σ 0 = supportChart (steps v) σ 2 := by
      simp [supportChart, hZraw]
    exact (by decide : (0 : Face) ≠ 2) ((areaChart_independent v hv σ).injective heq)
  have hRpos : 0 < R := div_pos (norm_pos_iff.mpr hZne) (by norm_num)
  let r := pairContactRow v σ hx hy
  have hzero : signedCrelleNumerator v σ = 0 ↔ zero = true := by
    rw [signedCrelleNumerator_eq_numerator]
    simpa only [supportChart, X, Z, Y] using hz
  exact ⟨r, hcum.symm, hRpos, hzero⟩
private theorem incident_encloses {a b c : Point}
    (hb : excess a b ≤ 0) (hc : excess a c ≤ 0) :
    Encloses (adjacentRow a b c) ((1 / 2 : ℝ) • a) (‖a‖ / 2) := by
  intro i
  fin_cases i
  · change ‖(0 : Point) - (1 / 2 : ℝ) • a‖ ≤ ‖a‖ / 2
    simpa using (half_norm a).le
  · change ‖a - (1 / 2 : ℝ) • a‖ ≤ ‖a‖ / 2
    rw [show a - (1 / 2 : ℝ) • a = (1 / 2 : ℝ) • a by module]
    exact (half_norm a).le
  · change ‖a + b - (1 / 2 : ℝ) • a‖ ≤ ‖a‖ / 2
    exact (neighbor_excess a b).1.mpr hb
  · change ‖-c - (1 / 2 : ℝ) • a‖ ≤ ‖a‖ / 2
    exact (neighbor_excess a c).2.1.mpr hc
private def singletonContactRow (v : Face → Point) (σ : Equiv.Perm Face)
    (h1 : excess (steps v (σ 0)) (steps v (σ 1)) = 0)
    (h2 : excess (steps v (σ 0)) (steps v (σ 2)) = 0) : FourContactRow v where
  order := σ
  center := (1 / 2 : ℝ) • steps v (σ 0)
  weight₀ := 1 / 2
  weight₁ := 0
  weight₂ := 0
  radius := ‖steps v (σ 0)‖ / 2
  center_eq := by simp
  center_norm := half_norm _
  first_contact := by
    rw [show steps v (σ 0) - (1 / 2 : ℝ) • steps v (σ 0) =
      (1 / 2 : ℝ) • steps v (σ 0) by module]; exact half_norm _
  second_contact := (neighbor_excess (steps v (σ 0)) (steps v (σ 1))).2.2.1.mpr h1
  third_contact := (neighbor_excess (steps v (σ 0)) (steps v (σ 2))).2.2.2.mpr h2
private theorem singleton_signed_numerator_formula {v : Face → Point} {σ : Equiv.Perm Face}
    (h1 : excess (steps v (σ 0)) (steps v (σ 1)) = 0)
    (h2 : excess (steps v (σ 0)) (steps v (σ 2)) = 0) :
    signedCrelleNumerator v σ =
      -excess (steps v (σ 0)) (steps v (σ 3)) * ‖steps v (σ 0)‖ ^ 2 := by
  let a := steps v (σ 0)
  let b := steps v (σ 1)
  let c := steps v (σ 2)
  let d := steps v (σ 3)
  change signedCrelleNumerator v σ = -excess a d * ‖a‖ ^ 2
  have hbal : a + b + c + d = 0 := by
    simpa only [a, b, c, d] using relabel_balance v σ
  have h1' : excess a b = 0 := by simpa only [a, b] using h1
  have h2' : excess a c = 0 := by simpa only [a, c] using h2
  have hab : ⟪a, b⟫_ℝ = -‖b‖ ^ 2 := by
    have h := h1'
    unfold excess at h
    linarith
  have hac : ⟪a, c⟫_ℝ = -‖c‖ ^ 2 := by
    have h := h2'
    unfold excess at h
    linarith
  have hpb : ⟪b, c⟫_ℝ + ⟪b, d⟫_ℝ = 0 := by
    have h := congrArg (fun x : Point => ⟪b, x⟫_ℝ) hbal
    simp only [inner_add_right, inner_zero_right, real_inner_self_eq_norm_sq] at h
    have hba : ⟪b, a⟫_ℝ = ⟪a, b⟫_ℝ := real_inner_comm _ _
    rw [hba, hab] at h
    linarith
  have hpc : ⟪b, c⟫_ℝ + ⟪c, d⟫_ℝ = 0 := by
    have h := congrArg (fun x : Point => ⟪c, x⟫_ℝ) hbal
    simp only [inner_add_right, inner_zero_right, real_inner_self_eq_norm_sq] at h
    have hca : ⟪c, a⟫_ℝ = ⟪a, c⟫_ℝ := real_inner_comm _ _
    have hcb : ⟪c, b⟫_ℝ = ⟪b, c⟫_ℝ := real_inner_comm _ _
    rw [hca, hcb, hac] at h
    linarith
  have hbd : ⟪b, d⟫_ℝ = -⟪b, c⟫_ℝ := by linarith
  have hcd : ⟪c, d⟫_ℝ = -⟪b, c⟫_ℝ := by linarith
  have hbc_sd : ⟪b, c⟫_ℝ = excess a d / 2 := by
    have h := congrArg (fun x : Point => ⟪d, x⟫_ℝ) hbal
    simp only [inner_add_right, inner_zero_right, real_inner_self_eq_norm_sq] at h
    have hda : ⟪d, a⟫_ℝ = ⟪a, d⟫_ℝ := real_inner_comm _ _
    have hdb : ⟪d, b⟫_ℝ = ⟪b, d⟫_ℝ := real_inner_comm _ _
    have hdc : ⟪d, c⟫_ℝ = ⟪c, d⟫_ℝ := real_inner_comm _ _
    rw [hda, hdb, hdc, hbd, hcd] at h
    unfold excess
    linarith
  have h_ad : ⟪a, d⟫_ℝ = excess a d - ‖d‖ ^ 2 := by
    unfold excess
    ring
  have h_anorm : ‖a‖ ^ 2 = ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 - excess a d := by
    have h := congrArg (fun x : Point => ⟪a, x⟫_ℝ) hbal
    simp only [inner_add_right, inner_zero_right, real_inner_self_eq_norm_sq] at h
    rw [hab, hac, h_ad] at h
    linarith
  have hchart : signedCrelleNumerator v σ =
      2 * (⟪a, d⟫_ℝ * ⟪b, c⟫_ℝ - ⟪a, b⟫_ℝ * ⟪c, d⟫_ℝ -
        ⟪a, c⟫_ℝ * ⟪b, d⟫_ℝ) := by
    rw [signedCrelleNumerator_eq_numerator]
    have hd := numerator_chart_dots (a := a) (b := b) (c := c) (d := d) hbal
    simpa only [supportChart, a, b, c] using hd
  rw [hchart, hab, hac, hbd, hcd, h_ad, hbc_sd, h_anorm]
  ring
/-- A tetrahedron of a singleton type has an order with four contacts at the cumulative radius. Its Crelle numerator is zero exactly for the type `single true`. -/
theorem singleton_row_numerator {v : Face → Point} (hv : AffineIndependent ℝ v)
    {all : Bool} (h : Single v all) :
    ∃ r : FourContactRow v,
      r.radius = 3 * volume v * Rigidity.cumulativeRadius v ∧ 0 < r.radius ∧
      (signedCrelleNumerator v r.order = 0 ↔ all = true) := by
  obtain ⟨σ, hn, h1, h2, hAll⟩ := h
  have hs01 : Fin.succ (0 : Fin 3) = (1 : Face) := by decide
  have hs12 : Fin.succ (1 : Fin 3) = (2 : Face) := by decide
  have hs23 : Fin.succ (2 : Fin 3) = (3 : Face) := by decide
  have h1e : excess (steps v (σ 0)) (steps v (σ 1)) = 0 := by
    simpa only [excess, hs01] using h1
  have h2e : excess (steps v (σ 0)) (steps v (σ 2)) = 0 := by
    simpa only [excess, hs12] using h2
  have hAlle : (excess (steps v (σ 0)) (steps v (σ 3)) = 0) ↔ all = true := by
    simpa only [excess, hs23] using hAll
  let u := steps v ∘ σ
  let R := ‖steps v (σ 0)‖ / 2
  let g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ σ) k) :=
    fun k => Classical.choice (row_exists (cumulativeOrdersOfSteps (steps v ∘ σ) k))
  have hbal : u 0 + u 1 + u 2 + u 3 = 0 := by
    simpa only [u, Function.comp_apply] using relabel_balance v σ
  have hinc : (fun k => cumulativeOrdersOfSteps (steps v ∘ σ) k) = incidentRows u := by
    simpa only [u] using cumulative_incident u hbal
  have guard (i : Fin 3) : excess (u 0) (u i.succ) ≤ 0 := by
    simpa only [u, Function.comp_apply, excess] using hn i
  have guard0 : excess (u 0) (u 1) ≤ 0 := by simpa only [hs01] using guard 0
  have guard1 : excess (u 0) (u 2) ≤ 0 := by simpa only [hs12] using guard 1
  have guard2 : excess (u 0) (u 3) ≤ 0 := by simpa only [hs23] using guard 2
  let g'0 : Row (adjacentRow (u 0) (u 1) (u 2)) :=
    Classical.choice (row_exists (adjacentRow (u 0) (u 1) (u 2)))
  have hg'0 : g'0.radius = R := by
    have h := (adjacent_fields g'0 guard0 guard1).1
    simpa only [R, u, Function.comp_apply] using h
  have hg0 : (g 0).radius = R :=
    ((g 0).minimum.unique g'0.minimum).trans hg'0
  have hball (k : Fin 3) : Encloses (cumulativeOrdersOfSteps (steps v ∘ σ) k)
      ((1 / 2 : ℝ) • u 0) R := by
    rw [show cumulativeOrdersOfSteps (steps v ∘ σ) k = incidentRows u k from congrFun hinc k]
    fin_cases k
    · exact incident_encloses guard0 guard1
    · exact incident_encloses guard0 guard2
    · exact incident_encloses guard1 guard2
  have hle (k : Fin 3) : (g k).radius ≤ R :=
    (g k).minimum.2 ((1 / 2 : ℝ) • u 0) R (hball k)
  have hcum : 3 * volume v * Rigidity.cumulativeRadius v = R :=
    physicalRadius_eq_of_chart hv σ g hle ⟨0, hg0⟩
  have hane : steps v (σ 0) ≠ 0 := by
    intro h0
    have heq : supportChart (steps v) σ 0 = supportChart (steps v) σ 1 := by
      simp [supportChart, h0]
    exact (by decide : (0 : Face) ≠ 1) ((areaChart_independent v hv σ).injective heq)
  have hRpos : 0 < R := div_pos (norm_pos_iff.mpr hane) (by norm_num)
  let r := singletonContactRow v σ h1e h2e
  have hform := singleton_signed_numerator_formula (v := v) (σ := σ) h1e h2e
  have hiff : signedCrelleNumerator v σ = 0 ↔ all = true := by
    constructor
    · intro h0
      rw [hform] at h0
      have hsd : excess (steps v (σ 0)) (steps v (σ 3)) = 0 := by
        have hsq : ‖steps v (σ 0)‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.mpr hane)
        have hneg := (mul_eq_zero.mp h0).resolve_right hsq
        linarith
      exact hAlle.mp hsd
    · intro hall
      rw [hform, hAlle.mpr hall]
      ring
  exact ⟨r, hcum.symm, hRpos, hiff⟩
end HearingTetrahedra.HeatPairs
