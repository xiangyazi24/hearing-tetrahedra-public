import HearingTetrahedra.CumulativeOrders.ThirdOrderGap
import HearingTetrahedra.FirstActive.ProductEndpoint.Clock

/-!
# Nondiametral cumulative orders and first-active supply

The largest minimum radius is strictly larger than half every distance between cumulative
points.  This single condition supplies positive altitude slack and excludes simultaneous
nonnegative pairings on two opposite edges.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram CumulativeOrders
open ContactTypes WedgeBounds
open InnerProductGeometry WithLp
open scoped RealInnerProductSpace BigOperators

/-- The minimum radii of three cumulative orders have a strict common bound
above half every mutual distance of their four points. -/
def RadiusStrict (P : Fin 3 → Fin 4 → Point) : Prop :=
  ∃ r : Fin 3 → ℝ, (∀ k, MinimumRadius (P k) (r k)) ∧
    ∀ k i j, i ≠ j → ∃ l, ‖P k i - P k j‖ / 2 < r l

/-- A tetrahedron is nondiametral when every physical cumulative order has
its largest minimum radius strictly above every singleton or paired half
length.  Quantifying over face orders makes the condition label-invariant. -/
def NonDiametral (v : Face → Point) : Prop :=
  ∀ σ : Equiv.Perm Face, RadiusStrict (cumulativeOrdersOfSteps
    (fun i => toLp 2 (outwardGradient v (σ i))))

/-- Positive scaling preserves strict radius comparison. -/
theorem RadiusStrict.smul_pos {P : Fin 3 → Fin 4 → Point}
    (h : RadiusStrict P) {c : ℝ} (hc : 0 < c) :
    RadiusStrict (fun k j => c • P k j) := by
  obtain ⟨r, hr, hd⟩ := h
  refine ⟨fun k => c * r k, fun k => (hr k).smul_pos hc, ?_⟩
  intro k i j hij
  obtain ⟨l, hl⟩ := hd k i j hij
  refine ⟨l, ?_⟩
  rw [show c • P k i - c • P k j = c • (P k i - P k j) by module,
    norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  simpa only [mul_div_assoc] using mul_lt_mul_of_pos_left hl hc

/-- Nondiametral shape data gives positive slack at every altitude order. -/
theorem NonDiametral.pos_slack {v : Face → Point} (h : NonDiametral v)
    (σ : Equiv.Perm Face) :
    ∃ i : Fin 3, 0 < AltitudeOrders.normalSlack
      (fun j : Fin 3 => grad v (σ j.succ)) (-grad v (σ 0)) i := by
  obtain ⟨r, hr, hd⟩ := h σ
  have hs : -grad v (σ 0) = ∑ j : Fin 3, grad v (σ j.succ) := by
    have hb := (Equiv.sum_comp σ (grad v)).trans (grad_sum v)
    simp only [Fin.sum_univ_four] at hb
    rw [Fin.sum_univ_three]
    change -grad v (σ 0) = grad v (σ 1) + grad v (σ 2) + grad v (σ 3)
    calc
      -grad v (σ 0) = -grad v (σ 0) + 0 := (add_zero _).symm
      _ = -grad v (σ 0) +
        (grad v (σ 0) + grad v (σ 1) + grad v (σ 2) + grad v (σ 3)) := by rw [hb]
      _ = grad v (σ 1) + grad v (σ 2) + grad v (σ 3) := by abel
  have hr' : ∀ k, MinimumRadius (AltitudeOrders.rows
      (fun j : Fin 3 => grad v (σ j.succ)) (-grad v (σ 0)) k) (r k) := by
    change ∀ k, MinimumRadius (cumulativeOrdersOfSteps
      (![-grad v (σ 0), -grad v (σ (0 : Fin 3).succ),
        -grad v (σ (1 : Fin 3).succ), -grad v (σ (2 : Fin 3).succ)] : Face → Point) k) (r k)
    have he : (fun i => toLp 2 (outwardGradient v (σ i))) =
        (![-grad v (σ 0), -grad v (σ (0 : Fin 3).succ),
          -grad v (σ (1 : Fin 3).succ), -grad v (σ (2 : Fin 3).succ)] : Face → Point) := by
      funext i
      fin_cases i <;> rfl
    rw [← he]
    simpa only [outwardGradient, toLp_ofLp] using hr
  refine (AltitudeOrders.radius_gap_iff_pos_slack _ _ hs r hr').mp ?_
  obtain ⟨l, hl⟩ := hd 0 0 1 (by decide)
  refine ⟨l, ?_⟩
  simpa only [cumulativeOrdersOfSteps, cumulativeOrders, Matrix.cons_val,
    zero_sub, norm_neg, outwardGradient, toLp_ofLp] using hl

/-- The four-step physical frame is affinely independent after positive
scaling, in the order used by the diameter comparison. -/
private theorem scaled_returnFrame_independent {v : Face → Point}
    (hv : AffineIndependent ℝ v) (σ : Equiv.Perm Face) {c : ℝ} (hc : 0 < c) :
    AffineIndependent ℝ (![0,
      c • toLp 2 (outwardGradient v (σ 0)),
      c • (toLp 2 (outwardGradient v (σ 0)) + toLp 2 (outwardGradient v (σ 1))),
      -c • toLp 2 (outwardGradient v (σ 2))] : Fin 4 → Point) := by
  let F : Point →ₗ[ℝ] Point := c⁻¹ • LinearMap.id
  apply AffineIndependent.of_comp F.toAffineMap
  have h := returnFrame_affineIndependent v hv σ
  rw [show (F.toAffineMap ∘ ![0,
      c • toLp 2 (outwardGradient v (σ 0)),
      c • (toLp 2 (outwardGradient v (σ 0)) + toLp 2 (outwardGradient v (σ 1))),
      -c • toLp 2 (outwardGradient v (σ 2))]) =
      (![0, (returnFrame v σ).2.1, (returnFrame v σ).1,
        (returnFrame v σ).2.2] : Fin 4 → Point) from by
    funext i
    fin_cases i <;>
      simp [F, returnFrame, LinearMap.coe_toAffineMap, smul_smul, hc.ne']]
  exact h

/-- Two opposite pairs of outward normals cannot both be nonnegative on a
nondiametral tetrahedron. -/
theorem NonDiametral.not_opposite_nonneg {v : Face → Point}
    (hv : AffineIndependent ℝ v) (h : NonDiametral v) (σ : Equiv.Perm Face)
    (h01 : 0 ≤ ⟪toLp 2 (outwardGradient v (σ 0)), toLp 2 (outwardGradient v (σ 1))⟫)
    (h23 : 0 ≤ ⟪toLp 2 (outwardGradient v (σ 2)), toLp 2 (outwardGradient v (σ 3))⟫) :
    False := by
  let A : Face → Point := fun i => toLp 2 (outwardGradient v (σ i))
  let Z : Point := A 0 + A 1
  let X : Point := A 0
  let Y : Point := -A 2
  have hZ : 0 < ‖Z‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hi := returnFrame_affineIndependent v hv σ
    have hn := signedContent_ne_zero _ hi
    apply hn
    simp [signedContent, side, returnFrame, A, Z, hz]
  let c : ℝ := ‖Z‖⁻¹
  have hc : 0 < c := inv_pos.mpr hZ
  have hb : A 0 + A 1 + A 2 + A 3 = 0 := by
    have he := congrArg (toLp 2) (outwardGradient_balance v σ)
    simpa only [A, toLp_add, toLp_zero] using he
  have hx0 : ‖X - (1 / 2 : ℝ) • Z‖ ≤ ‖Z‖ / 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sub_sq_real, real_inner_smul_right]
    have hs : ⟪X, Z⟫ = ‖X‖ ^ 2 + ⟪A 0, A 1⟫ := by
      dsimp only [X, Z]
      rw [inner_add_right, real_inner_self_eq_norm_sq]
    rw [hs]
    have hzsq : ‖Z‖ ^ 2 = ‖X‖ ^ 2 + 2 * ⟪A 0, A 1⟫ + ‖A 1‖ ^ 2 := by
      dsimp only [Z, X]
      rw [norm_add_sq_real]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith [hzsq]
  have hy0 : ‖Y - (1 / 2 : ℝ) • Z‖ ≤ ‖Z‖ / 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sub_sq_real, real_inner_smul_right]
    have hinner : ⟪Y, Z⟫ = ‖Y‖ ^ 2 + ⟪A 2, A 3⟫ := by
      have h23' : ⟪A 2, A 0 + A 1 + A 2 + A 3⟫ = 0 := by rw [hb, inner_zero_right]
      rw [inner_add_right, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq] at h23'
      dsimp only [Y, Z]
      rw [norm_neg, inner_neg_left, inner_add_right]
      nlinarith
    rw [hinner, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith
  have hscaled := (h σ).smul_pos hc
  obtain ⟨r, hr, hd⟩ := hscaled
  have hrows : (fun k j => c • cumulativeOrdersOfSteps A k j) =
      cumulativeOrders (c • Z) (c • X) (c • Y) := by
    funext k j
    fin_cases k <;> fin_cases j <;>
      simp [cumulativeOrdersOfSteps, cumulativeOrders, Z, X, Y, smul_add, smul_neg]
  rw [hrows] at hr hd
  have hZu : ‖c • Z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      show c = ‖Z‖⁻¹ from rfl, inv_mul_cancel₀ hZ.ne']
  have hx : ‖c • X - (1 / 2 : ℝ) • (c • Z)‖ ≤ 1 / 2 := by
    rw [show c • X - (1 / 2 : ℝ) • (c • Z) = c • (X - (1 / 2 : ℝ) • Z) by module,
      norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    calc
      c * ‖X - (1 / 2 : ℝ) • Z‖ ≤ c * (‖Z‖ / 2) :=
        mul_le_mul_of_nonneg_left hx0 hc.le
      _ = 1 / 2 := by dsimp only [c]; field_simp
  have hy : ‖c • Y - (1 / 2 : ℝ) • (c • Z)‖ ≤ 1 / 2 := by
    rw [show c • Y - (1 / 2 : ℝ) • (c • Z) = c • (Y - (1 / 2 : ℝ) • Z) by module,
      norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    calc
      c * ‖Y - (1 / 2 : ℝ) • Z‖ ≤ c * (‖Z‖ / 2) :=
        mul_le_mul_of_nonneg_left hy0 hc.le
      _ = 1 / 2 := by dsimp only [c]; field_simp
  have hr' : ∀ k, MinimumRadius (cumulativeOrders (c • Z)
      (c • toLp 2 (outwardGradient v (σ 0)))
      (-c • toLp 2 (outwardGradient v (σ 2))) k) (r k) := by
    simpa only [X, Y, A, smul_neg, neg_smul] using hr
  have hgap := PlanarComparison.midpoint_order_radii hZu
    (scaled_returnFrame_independent hv σ hc) (by simpa only [X, A] using hx)
    (by simpa only [Y, A, smul_neg, neg_smul] using hy) r hr'
  obtain ⟨l, hl⟩ := hd 0 0 2 (by decide)
  have hdist : ‖cumulativeOrders (c • Z) (c • X) (c • Y) 0 0 -
      cumulativeOrders (c • Z) (c • X) (c • Y) 0 2‖ / 2 = 1 / 2 := by
    simp only [cumulativeOrders, Matrix.cons_val, zero_sub, norm_neg, hZu]
  rw [hdist] at hl
  fin_cases l
  · change (1 / 2 : ℝ) < r 0 at hl
    rw [hgap.1] at hl
    exact lt_irrefl _ hl
  · change (1 / 2 : ℝ) < r 1 at hl
    rw [hgap.2.1] at hl
    exact lt_irrefl _ hl
  · change (1 / 2 : ℝ) < r 2 at hl
    exact (not_lt_of_ge hgap.2.2.le hl)

/-- Complementary pairs of distinct face labels give a four-label scheme. -/
theorem four_of_compl_pair {a b c d : Face} (hab : a ≠ b) (hcd : c ≠ d)
    (h : ({a, b} : Finset Face)ᶜ = {c, d}) : Four a b c d := by
  refine ⟨hab, ?_, ?_, ?_, ?_, hcd⟩
  · intro he
    subst c
    have hm : a ∈ ({a, b} : Finset Face)ᶜ := by rw [h]; simp
    exact (Finset.mem_compl.mp hm) (by simp)
  · intro he
    subst d
    have hm : a ∈ ({a, b} : Finset Face)ᶜ := by rw [h]; simp
    exact (Finset.mem_compl.mp hm) (by simp)
  · intro he
    subst c
    have hm : b ∈ ({a, b} : Finset Face)ᶜ := by rw [h]; simp
    exact (Finset.mem_compl.mp hm) (by simp)
  · intro he
    subst d
    have hm : b ∈ ({a, b} : Finset Face)ᶜ := by rw [h]; simp
    exact (Finset.mem_compl.mp hm) (by simp)

/-- A shortest resultant with negative pairing gives an active dihedral
opening. -/
theorem activeEdge_of_short_resultant {v : Face → Point}
    (hv : AffineIndependent ℝ v) {a b : Face} (hab : a ≠ b)
    (hneg : ⟪grad v a, grad v b⟫ < 0)
    (ha : ‖grad v a‖ < ‖grad v a + grad v b‖)
    (hb : ‖grad v b‖ < ‖grad v a + grad v b‖) : ActiveEdge v a b := by
  apply activeEdge_of_cos_certificate hv hab (Or.inr ?_)
  have hA : 0 < ‖grad v a‖ := norm_pos_iff.mpr (grad_ne_zero hv a)
  have hB : 0 < ‖grad v b‖ := norm_pos_iff.mpr (grad_ne_zero hv b)
  have hC : 0 < ‖grad v a + grad v b‖ := hA.trans ha
  have hkey : ‖grad v a‖ ^ 2 + ‖grad v b‖ ^ 2 - ‖grad v a‖ * ‖grad v b‖ <
      ‖grad v a + grad v b‖ ^ 2 := by
    rcases le_total ‖grad v a‖ ‖grad v b‖ with hle | hle
    · have h₁ : ‖grad v a‖ ^ 2 ≤ ‖grad v a‖ * ‖grad v b‖ := by
        calc
          ‖grad v a‖ ^ 2 = ‖grad v a‖ * ‖grad v a‖ := pow_two _
          _ ≤ ‖grad v a‖ * ‖grad v b‖ :=
            mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      have h₂ : ‖grad v b‖ ^ 2 < ‖grad v a + grad v b‖ ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hb
      nlinarith
    · have h₁ : ‖grad v b‖ ^ 2 ≤ ‖grad v a‖ * ‖grad v b‖ := by
        calc
          ‖grad v b‖ ^ 2 = ‖grad v b‖ * ‖grad v b‖ := pow_two _
          _ ≤ ‖grad v a‖ * ‖grad v b‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      have h₂ : ‖grad v a‖ ^ 2 < ‖grad v a + grad v b‖ ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ha
      nlinarith
  have hsum := norm_add_sq_real (grad v a) (grad v b)
  rw [cos_dihedral_grad hv]
  constructor
  · exact div_pos (neg_pos.mpr hneg) (mul_pos hA hB)
  · apply (div_lt_iff₀ (mul_pos hA hB)).mpr
    nlinarith

/-- On a shortest opposite pair in the sector, nondiametral shape data makes
one of the two opposite edges active. -/
theorem activeEdge_or_opposite_of_width {v : Face → Point}
    (hv : AffineIndependent ℝ v) (h : NonDiametral v) (hs : Sector v)
    {a b c d : Face} (hf : Four a b c d)
    (hpw : pairWidth v a b = width v) : ActiveEdge v a b ∨ ActiveEdge v c d := by
  let σ : Equiv.Perm Face := Equiv.ofBijective ![a, b, c, d]
    (Finite.injective_iff_bijective.mp (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp_all [hf.ab, hf.ac, hf.ad, hf.bc, hf.bd, hf.cd,
        Ne.symm hf.ab, Ne.symm hf.ac, Ne.symm hf.ad, Ne.symm hf.bc,
        Ne.symm hf.bd, Ne.symm hf.cd]))
  have hnot := h.not_opposite_nonneg hv σ
  have hnorm (e : Face) : ‖grad v e‖ < ‖grad v a + grad v b‖ := by
    have hse := hs e
    rw [← hpw, pairWidth, altitude] at hse
    have hrec : ‖grad v a + grad v b‖⁻¹ < ‖grad v e‖⁻¹ := hse
    exact (inv_lt_inv₀ (inv_pos.mp (pairWidth_pos v hv a b hf.ab))
      (norm_pos_iff.mpr (grad_ne_zero hv e))).mp hrec
  have hA := hnorm a
  have hB := hnorm b
  by_cases hab : ⟪grad v a, grad v b⟫ < 0
  · exact Or.inl (activeEdge_of_short_resultant hv hf.ab hab hA hB)
  have hcd : ⟪grad v c, grad v d⟫ < 0 := by
    by_contra! hnon
    apply hnot
    · simpa only [σ, Equiv.ofBijective_apply, Matrix.cons_val, outwardGradient,
        toLp_ofLp, inner_neg_left, inner_neg_right, neg_neg] using le_of_not_gt hab
    · simpa only [σ, Equiv.ofBijective_apply, Matrix.cons_val, outwardGradient,
        toLp_ofLp, inner_neg_left, inner_neg_right, neg_neg] using hnon
  exact Or.inr (activeEdge_of_short_resultant hv hf.cd hcd (by
    have hsum : grad v c + grad v d = -(grad v a + grad v b) := by
      have hb := grad_sum v
      rw [sum_four_eq hf] at hb
      calc
        grad v c + grad v d =
            (grad v a + grad v b + grad v c + grad v d) - (grad v a + grad v b) := by abel
        _ = 0 - (grad v a + grad v b) := by rw [hb]
        _ = -(grad v a + grad v b) := by abel
    rw [hsum, norm_neg]
    exact hnorm c) (by
    have hsum : grad v c + grad v d = -(grad v a + grad v b) := by
      have hb := grad_sum v
      rw [sum_four_eq hf] at hb
      calc
        grad v c + grad v d =
            (grad v a + grad v b + grad v c + grad v d) - (grad v a + grad v b) := by abel
        _ = 0 - (grad v a + grad v b) := by rw [hb]
        _ = -(grad v a + grad v b) := by abel
    rw [hsum, norm_neg]
    exact hnorm d))

/-- A shortest opposite perpendicular in the sector bounds the first active
length by twice the width. -/
theorem firstActive_le_two_mul_width_of_nonDiametral {v : Face → Point}
    (hv : AffineIndependent ℝ v) (h : NonDiametral v) (hs : Sector v) :
    firstActive v ≤ ((2 * width v : ℝ) : WithTop ℝ) := by
  obtain ⟨X, Y, F⟩ := exists_opposite_feet hv hs
  obtain ⟨a, b, hab, hX⟩ := Finset.card_eq_two.mp F.pair
  obtain ⟨c, d, hcd, hcomp⟩ := opposite_pair hab
  have hY : faces v Y = {c, d} := by rw [F.opposite, hX, hcomp]
  have hf : Four a b c d := four_of_compl_pair hab hcd hcomp
  have hXe : X ∈ edgeLine v ({a, b} : Finset Face) := by
    intro i hi
    exact mem_faces.mp (hX ▸ hi)
  have hYe : Y ∈ edgeLine v ({c, d} : Finset Face) := by
    intro i hi
    exact mem_faces.mp (hY ▸ hi)
  have hle := (pairWidth_isLeast v hv a b hab).2
    ⟨X, hXe, Y, (show Y ∈ edgeLine v ({a, b} : Finset Face)ᶜ from by
      simpa only [hcomp] using hYe), F.distance⟩
  have hpw : pairWidth v a b = width v :=
    le_antisymm (by simpa only [F.distance] using hle) (width_le_pair v a b hab)
  rcases activeEdge_or_opposite_of_width hv h hs hf hpw with hact | hact
  · have ht : FeasibleTriangle v (X, Y, Y) := feasible_of_faces hf X Y Y hact
      F.inside_left F.inside_right F.inside_right
      (by rw [hX]; simp) (by rw [hX]; simp) (by rw [hY]; simp) (by rw [hY]; simp)
    apply firstActive_le_of_feasibleTriangle hv ht (2 * width v)
    simp only [trianglePerimeter, dist_self, add_zero, dist_comm, F.distance]
    simpa only [two_mul] using (le_refl (2 * width v))
  · have hf' : Four c d a b :=
      ⟨hf.cd, hf.ac.symm, hf.bc.symm, hf.ad.symm, hf.bd.symm, hf.ab⟩
    have ht : FeasibleTriangle v (Y, X, X) := feasible_of_faces hf' Y X X hact
      F.inside_right F.inside_left F.inside_left
      (by rw [hY]; simp) (by rw [hY]; simp) (by rw [hX]; simp) (by rw [hX]; simp)
    apply firstActive_le_of_feasibleTriangle hv ht (2 * width v)
    simp only [trianglePerimeter, dist_self, add_zero, dist_comm, F.distance]
    simpa only [two_mul] using (le_refl (2 * width v))

/-- In a balanced altitude frame, two right pairings and positive slack force
strictly negative pairing of the remaining two normals. -/
theorem planar_inner_neg_of_pos_slack {B : Fin 3 → Point} {n : Point}
    (hs : n = ∑ i, B i) (hpos : ∃ i, 0 < AltitudeOrders.normalSlack B n i)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hzij : ⟪B i, B j⟫ = 0) (hzik : ⟪B i, B k⟫ = 0) : ⟪B j, B k⟫ < 0 := by
  have hsum : n = B i + B j + B k := by
    rw [hs, ProductEndpoint.sum_fin3_of_distinct hij hik hjk]
  have hji : ⟪B j, B i⟫ = 0 := by rw [real_inner_comm, hzij]
  have hki : ⟪B k, B i⟫ = 0 := by rw [real_inner_comm, hzik]
  have hi : AltitudeOrders.normalSlack B n i = 0 := by
    simp only [AltitudeOrders.normalSlack, hsum, inner_add_left,
      real_inner_self_eq_norm_sq, hji, hki]
    ring
  have hj : AltitudeOrders.normalSlack B n j = -⟪B j, B k⟫ := by
    simp only [AltitudeOrders.normalSlack, hsum, inner_add_left,
      real_inner_self_eq_norm_sq, hzij, real_inner_comm (B k) (B j)]
    ring
  have hk : AltitudeOrders.normalSlack B n k = -⟪B j, B k⟫ := by
    simp only [AltitudeOrders.normalSlack, hsum, inner_add_left,
      real_inner_self_eq_norm_sq, hzik, real_inner_comm (B k) (B j)]
    ring
  by_contra! hnon
  obtain ⟨l, hl⟩ := hpos
  rcases ProductEndpoint.fin3_eq_one hij hik hjk (l := l) with hl' | hl' | hl' <;> subst l
  · rw [hi] at hl
    exact lt_irrefl _ hl
  · rw [hj] at hl
    have hle : -⟪B j, B k⟫ ≤ 0 := neg_nonpos.mpr hnon
    exact (not_lt_of_ge hle) hl
  · rw [hk] at hl
    have hle : -⟪B j, B k⟫ ≤ 0 := neg_nonpos.mpr hnon
    exact (not_lt_of_ge hle) hl

/-- Two right altitude pairings on a nondiametral shape produce the full
normalized product frame. -/
theorem exists_productGeometry_of_nonDiametral {v : Face → Point}
    (hv : AffineIndependent ℝ v) (h : NonDiametral v)
    (hh : altitude v 0 = 1) (hw : 1 ≤ width v)
    (hTwo : TwoRightDots (altitudeNormals v)) :
    Nonempty (ProductEndpoint.ProductGeometry v) := by
  apply ProductEndpoint.exists_productGeometry_of_twoRightDots hv hh hw hTwo
  intro i j k hij hik hjk hzij hzik
  apply planar_inner_neg_of_pos_slack (altitudeBaseNormal_eq_sum v)
    (by simpa only [normalSlack, AltitudeOrders.normalSlack,
        altitudeNormals, altitudeBaseNormal, Equiv.refl_apply] using
      h.pos_slack (Equiv.refl Face)) hij hik hjk hzij hzik

/-- At a unit minimum altitude, nondiametral shape data gives either a
strictly earlier active triangle or the normalized product bound. -/
theorem firstActive_le_two_of_altitude_nonDiametral {v : Face → Point}
    (hv : AffineIndependent ℝ v) (h : NonDiametral v)
    (hh : altitude v 0 = 1) (hw : 1 ≤ width v) : firstActive v ≤ 2 := by
  rcases firstActive_lt_two_or_twoRightDots hv hh hw
    (by simpa only [normalSlack, AltitudeOrders.normalSlack,
        altitudeNormals, altitudeBaseNormal, Equiv.refl_apply] using
      h.pos_slack (Equiv.refl Face)) with hlt | hTwo
  · exact hlt.le
  · obtain ⟨G⟩ := exists_productGeometry_of_nonDiametral hv h hh hw hTwo
    exact ProductEndpoint.firstActive_le_two_of_productGeometry G

end HearingTetrahedra.FirstActive
