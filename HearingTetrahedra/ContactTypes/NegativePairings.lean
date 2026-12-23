import HearingTetrahedra.StrictTie.CrelleSign
import HearingTetrahedra.ContactTypes.UniqueType

/-!
# Negative pairings on tied strict maximizing orders

The sign graph of four balanced area vectors is analysed through midpoint balls and the three
unoriented cumulative orders. Multiplicity at least two forces every distinct pair of outward
area normals to have strictly negative inner product.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths WithLp
open scoped BigOperators RealInnerProductSpace

/-- Positive barycentric weights cannot place the center of an affinely
independent four-point configuration at the midpoint of two of its vertices. -/
private theorem not_positiveBall_at_midpoint {p : Face → Point}
    (hi : AffineIndependent ℝ p) {O : Point} {r : ℝ}
    (h : CumulativeOrders.PositiveBall p O r) (hp : p 0 = 0) (hO : O = (1 / 2 : ℝ) • p 1) : False := by
  obtain ⟨-, w, hw, hs, hc⟩ := h
  let z : Face → ℝ := fun i => if i = 0 ∨ i = 1 then 1 / 2 else 0
  have hz : ∑ i, z i = 1 := by simp +decide [z, Fin.sum_univ_four]; norm_num
  have hm : ∑ i, z i • p i = O := by
    rw [Fin.sum_univ_four]
    simp +decide [z, hp]
    rw [hO]
    module
  have he := hi.eq_of_sum_eq_sum (s := Finset.univ) (hs.trans hz.symm)
    (hc.trans hm.symm) 2 (Finset.mem_univ 2)
  have hpos := hw 2
  rw [he] at hpos
  simp +decide [z] at hpos

/-- A positive minimum ball cannot be enclosed by the midpoint ball of its
first two vertices. -/
private theorem not_positiveBall_of_encloses_midpoint {p : Face → Point} {Z O : Point}
    {r : ℝ} (hi : AffineIndependent ℝ p) (h : CumulativeOrders.PositiveBall p O r)
    (hp0 : p 0 = 0) (hp1 : p 1 = Z)
    (he : CumulativeOrders.Encloses p ((1 / 2 : ℝ) • Z) (‖Z‖ / 2)) : False := by
  have hr := (CumulativeOrders.AltitudeOrders.min_of_positive h).2 _ _ he
  have h0 : ‖(0 : Point) - O‖ ≤ r := by simpa [hp0] using (h.1 0).le
  have h1 : ‖Z - O‖ ≤ r := by simpa [hp1] using (h.1 1).le
  obtain ⟨-, hO⟩ := antipodes_pin h0 h1 hr
  exact not_positiveBall_at_midpoint hi h hp0 (by simpa [hp1] using hO)

/-- Positive weights also exclude the midpoint of the origin and the
second cumulative point. -/
private theorem not_positiveBall_at_twoStep_midpoint {p : Face → Point} {Z O : Point}
    {r : ℝ} (hi : AffineIndependent ℝ p) (h : CumulativeOrders.PositiveBall p O r)
    (hp0 : p 0 = 0) (hp2 : p 2 = Z) (hO : O = (1 / 2 : ℝ) • Z) : False := by
  obtain ⟨-, w, hw, hs, hc⟩ := h
  let z : Face → ℝ := fun i => if i = 0 ∨ i = 2 then 1 / 2 else 0
  have hz : ∑ i, z i = 1 := by simp +decide [z, Fin.sum_univ_four]; norm_num
  have hm : ∑ i, z i • p i = O := by
    rw [Fin.sum_univ_four]
    simp +decide [z, hp0, hp2, hO]
  have he := hi.eq_of_sum_eq_sum (s := Finset.univ) (hs.trans hz.symm)
    (hc.trans hm.symm) 1 (Finset.mem_univ 1)
  have hpos := hw 1
  rw [he] at hpos
  simp +decide [z] at hpos

/-- A positive minimum ball cannot be enclosed by the midpoint ball from
its initial point to its second cumulative point. -/
private theorem not_positiveBall_of_encloses_twoStep_midpoint {p : Face → Point}
    {Z O : Point} {r : ℝ} (hi : AffineIndependent ℝ p) (h : CumulativeOrders.PositiveBall p O r)
    (hp0 : p 0 = 0) (hp2 : p 2 = Z)
    (he : CumulativeOrders.Encloses p ((1 / 2 : ℝ) • Z) (‖Z‖ / 2)) : False := by
  have hr := (CumulativeOrders.AltitudeOrders.min_of_positive h).2 _ _ he
  have h0 : ‖(0 : Point) - O‖ ≤ r := by simpa [hp0] using (h.1 0).le
  have h2 : ‖Z - O‖ ≤ r := by simpa [hp2] using (h.1 2).le
  obtain ⟨-, hO⟩ := antipodes_pin h0 h2 hr
  exact not_positiveBall_at_twoStep_midpoint hi h hp0 hp2 hO

/-- Membership in a closed midpoint ball is nonpositivity of its diameter slack. -/
private theorem mem_midpoint_of_slack {x z : Point}
    (h : ‖x‖ ^ 2 - ⟪x, z⟫ ≤ 0) : ‖x - (1 / 2 : ℝ) • z‖ ≤ ‖z‖ / 2 := by
  have he := norm_sub_sq_real x ((1 / 2 : ℝ) • z)
  rw [real_inner_smul_right, half_norm] at he
  by_contra! hgt
  have hp : 0 < ‖x - (1 / 2 : ℝ) • z‖ + ‖z‖ / 2 := by
    linarith [norm_nonneg x, norm_nonneg z]
  nlinarith [mul_pos (sub_pos.mpr hgt) hp]

/-- Two nonnegative complementary pairings put a cumulative row in the closed
ball on its two-step diagonal. -/
private theorem encloses_complementary_midpoint {a b c d : Point}
    (hbal : a + b + c + d = 0) (hab : 0 ≤ ⟪a, b⟫) (hcd : 0 ≤ ⟪c, d⟫) :
    CumulativeOrders.Encloses (![0, a, a + b, -c] : Face → Point) ((1 / 2 : ℝ) • (a + b))
      (‖a + b‖ / 2) := by
  have hd : d = -(a + b + c) := eq_neg_of_add_eq_zero_right hbal
  have he : a + b = -(c + d) := by rw [hd]; abel
  intro i
  fin_cases i
  · change ‖(0 : Point) - (1 / 2 : ℝ) • (a + b)‖ ≤ ‖a + b‖ / 2
    rw [zero_sub, norm_neg]
    exact (half_norm (a + b)).le
  · change ‖a - (1 / 2 : ℝ) • (a + b)‖ ≤ ‖a + b‖ / 2
    apply mem_midpoint_of_slack
    rw [inner_add_right, real_inner_self_eq_norm_sq]
    linarith
  · change ‖a + b - (1 / 2 : ℝ) • (a + b)‖ ≤ ‖a + b‖ / 2
    rw [show a + b - (1 / 2 : ℝ) • (a + b) = (1 / 2 : ℝ) • (a + b) by module]
    exact (half_norm (a + b)).le
  · change ‖-c - (1 / 2 : ℝ) • (a + b)‖ ≤ ‖a + b‖ / 2
    apply mem_midpoint_of_slack
    rw [he]
    simp only [inner_neg_left, inner_neg_right, norm_neg, inner_add_right,
      real_inner_self_eq_norm_sq, neg_add_rev]
    linarith

/-- Balance expresses a singleton midpoint excess as minus two neighboring dots. -/
private theorem excess_nonpos_of_balance {a b c d : Point}
    (hbal : a + b + c + d = 0) (hbc : 0 ≤ ⟪b, c⟫) (hbd : 0 ≤ ⟪b, d⟫) :
    excess a b ≤ 0 := by
  have hb : a + (b + c + d) = 0 := by calc
    a + (b + c + d) = a + b + c + d := by abel
    _ = 0 := hbal
  have ha : a = -(b + c + d) := eq_neg_of_add_eq_zero_left hb
  rw [excess, ha, inner_neg_left, inner_add_left, inner_add_left]
  simp only [real_inner_self_eq_norm_sq, real_inner_comm] at hbc hbd ⊢
  linarith

/-- Nonnegative pairings among the three nonbase steps put every cumulative
row in the closed ball on the base step. -/
private theorem encloses_singleton_midpoint {u : Face → Point}
    (hbal : u 0 + u 1 + u 2 + u 3 = 0)
    (h12 : 0 ≤ ⟪u 1, u 2⟫) (h13 : 0 ≤ ⟪u 1, u 3⟫) (h23 : 0 ≤ ⟪u 2, u 3⟫)
    (k : Fin 3) :
    CumulativeOrders.Encloses (CumulativeOrders.cumulativeOrdersOfSteps u k) ((1 / 2 : ℝ) • u 0) (‖u 0‖ / 2) := by
  have hbal2 : u 0 + u 2 + u 1 + u 3 = 0 := by calc
    u 0 + u 2 + u 1 + u 3 = u 0 + u 1 + u 2 + u 3 := by abel
    _ = 0 := hbal
  have hbal3 : u 0 + u 3 + u 1 + u 2 = 0 := by calc
    u 0 + u 3 + u 1 + u 2 = u 0 + u 1 + u 2 + u 3 := by abel
    _ = 0 := hbal
  have e1 : excess (u 0) (u 1) ≤ 0 :=
    excess_nonpos_of_balance (a := u 0) (b := u 1) (c := u 2) (d := u 3) hbal h12 h13
  have e2 : excess (u 0) (u 2) ≤ 0 :=
    excess_nonpos_of_balance (a := u 0) (b := u 2) (c := u 1) (d := u 3) hbal2
      (by simpa only [real_inner_comm] using h12) h23
  have e3 : excess (u 0) (u 3) ≤ 0 :=
    excess_nonpos_of_balance (a := u 0) (b := u 3) (c := u 1) (d := u 2) hbal3
      (by simpa only [real_inner_comm] using h13)
      (by simpa only [real_inner_comm] using h23)
  rw [cumulative_incident u hbal]
  fin_cases k
  · change CumulativeOrders.Encloses (adjacentRow (u 0) (u 1) (u 2)) ((1 / 2 : ℝ) • u 0) (‖u 0‖ / 2)
    intro j
    fin_cases j
    · change ‖(0 : Point) - (1 / 2 : ℝ) • u 0‖ ≤ ‖u 0‖ / 2
      rw [zero_sub, norm_neg]
      exact (half_norm (u 0)).le
    · change ‖u 0 - (1 / 2 : ℝ) • u 0‖ ≤ ‖u 0‖ / 2
      rw [show u 0 - (1 / 2 : ℝ) • u 0 = (1 / 2 : ℝ) • u 0 by module]
      exact (half_norm (u 0)).le
    · exact (neighbor_excess (u 0) (u 1)).1.mpr e1
    · exact (neighbor_excess (u 0) (u 2)).2.1.mpr e2
  · change CumulativeOrders.Encloses (adjacentRow (u 0) (u 1) (u 3)) ((1 / 2 : ℝ) • u 0) (‖u 0‖ / 2)
    intro j
    fin_cases j
    · change ‖(0 : Point) - (1 / 2 : ℝ) • u 0‖ ≤ ‖u 0‖ / 2
      rw [zero_sub, norm_neg]
      exact (half_norm (u 0)).le
    · change ‖u 0 - (1 / 2 : ℝ) • u 0‖ ≤ ‖u 0‖ / 2
      rw [show u 0 - (1 / 2 : ℝ) • u 0 = (1 / 2 : ℝ) • u 0 by module]
      exact (half_norm (u 0)).le
    · exact (neighbor_excess (u 0) (u 1)).1.mpr e1
    · exact (neighbor_excess (u 0) (u 3)).2.1.mpr e3
  · change CumulativeOrders.Encloses (adjacentRow (u 0) (u 2) (u 3)) ((1 / 2 : ℝ) • u 0) (‖u 0‖ / 2)
    intro j
    fin_cases j
    · change ‖(0 : Point) - (1 / 2 : ℝ) • u 0‖ ≤ ‖u 0‖ / 2
      rw [zero_sub, norm_neg]
      exact (half_norm (u 0)).le
    · change ‖u 0 - (1 / 2 : ℝ) • u 0‖ ≤ ‖u 0‖ / 2
      rw [show u 0 - (1 / 2 : ℝ) • u 0 = (1 / 2 : ℝ) • u 0 by module]
      exact (half_norm (u 0)).le
    · exact (neighbor_excess (u 0) (u 2)).1.mpr e2
    · exact (neighbor_excess (u 0) (u 3)).2.1.mpr e3

/-- Signed Euclidean transports retain the positive barycentric certificate. -/
theorem positiveBall_signed {P Q : Face → Point} {O t : Point} {r e : ℝ}
    (h : CumulativeOrders.PositiveBall P O r) (he : |e| = 1) (τ : Equiv.Perm Face)
    (hQ : ∀ i, Q i = e • P (τ i) + t) : CumulativeOrders.PositiveBall Q (e • O + t) r := by
  obtain ⟨hs, w, hw, hsum, hc⟩ := h
  have hnorm (x y : Point) : ‖(e • x + t) - (e • y + t)‖ = ‖x - y‖ := by
    rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, he, one_mul]
  refine ⟨fun i => by rw [hQ, hnorm]; exact hs (τ i), w ∘ τ,
    fun i => hw (τ i), (Equiv.sum_comp τ w).trans hsum, ?_⟩
  calc
    ∑ i, (w ∘ τ) i • Q i = ∑ i, w (τ i) • (e • P (τ i) + t) :=
      Finset.sum_congr rfl (fun i _ => by simp only [Function.comp_apply, hQ])
    _ = ∑ i, w i • (e • P i + t) := Equiv.sum_comp τ (fun i => w i • (e • P i + t))
    _ = (∑ i, e • (w i • P i)) + ∑ i, w i • t := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by rw [smul_add, smul_comm (w i) e])
    _ = e • O + t := by
      rw [← Finset.smul_sum, hc, ← Finset.sum_smul, hsum, one_smul]

/-- The fourth-point power is negative in the acute path-chart case. -/
private theorem path_power_neg {b u p q R C d : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hR : 0 < R) (hC : 0 < C) (hCR : C < R)
    (hd : d < p) (hb : b - u = -(p + q)) :
    (b - u) + (C / R) * d < 0 := by
  have hpos : 0 < C / R := div_pos hC hR
  have hlt : C / R < 1 := (div_lt_one hR).mpr hCR
  by_cases hd0 : 0 < d
  · have hprod : (C / R) * d < d := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hlt hd0
    linarith
  · have hdle : d ≤ 0 := le_of_not_gt hd0
    by_cases hp0 : p = 0
    · have hdneg : d < 0 := by simpa only [hp0] using hd
      have hprod : (C / R) * d < 0 := mul_neg_of_pos_of_neg hpos hdneg
      linarith
    · have hpgt : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      have hprod : (C / R) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le hdle
      linarith

/-- Equal and opposite contact powers give equality of distances to the center. -/
private theorem norm_sub_eq_of_contact {p c : Point}
    (h : 2 * ⟪c, p⟫ = ‖p‖ ^ 2) : ‖p - c‖ = ‖c‖ := by
  have he := norm_sub_sq_real p c
  have hcomm : ⟪p, c⟫ = ⟪c, p⟫ := real_inner_comm _ _
  rw [hcomm] at he
  have hs : ‖p - c‖ ^ 2 = ‖c‖ ^ 2 := by linarith
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (show 2 ≠ 0 by decide)).mp hs

/-- A strictly negative contact power puts a point strictly inside the sphere. -/
private theorem norm_sub_lt_of_power_neg {p c : Point}
    (h : ‖p‖ ^ 2 - 2 * ⟪c, p⟫ < 0) : ‖p - c‖ < ‖c‖ := by
  have he := norm_sub_sq_real p c
  have hcomm : ⟪p, c⟫ = ⟪c, p⟫ := real_inner_comm _ _
  rw [hcomm] at he
  nlinarith [norm_nonneg (p - c), norm_nonneg c]

/-- The two-edge path chart is not a positive four-contact configuration. The diameter subcase
and the explicit circumcenter subcase are the two parts of the path argument. -/
theorem not_positiveBall_path_chart {a x y z O : Point} {r : ℝ}
    (hi : AffineIndependent ℝ (![0, a, a + y, -x] : Face → Point))
    (hbal : a + x + y + z = 0) (hax : ⟪a, x⟫ < 0) (hay : ⟪a, y⟫ < 0)
    (haz : ⟪a, z⟫ < 0) (hxy : 0 ≤ ⟪x, y⟫) (hxz : 0 ≤ ⟪x, z⟫)
    (h : CumulativeOrders.PositiveBall (![0, a, a + y, -x] : Face → Point) O r) : False := by
  let A := ‖a‖ ^ 2
  let u₁ := -⟪a, x⟫
  let u₂ := -⟪a, y⟫
  let u₃ := -⟪a, z⟫
  let b₁ := ‖x‖ ^ 2
  let b₂ := ‖y‖ ^ 2
  let p := ⟪x, y⟫
  let q := ⟪x, z⟫
  have ha : a ≠ 0 := by
    intro he
    have hh := CumulativeOrders.PlanarComparison.independent_coeff hi 1 0 0 (by simp [he])
    linarith [hh.1]
  have hA : 0 < A := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hu₁ : 0 < u₁ := by dsimp [u₁]; linarith
  have hu₂ : 0 < u₂ := by dsimp [u₂]; linarith
  have hu₃ : 0 < u₃ := by dsimp [u₃]; linarith
  have hu : u₁ + u₂ + u₃ = A := by
    have he := congrArg (fun v : Point => ⟪a, v⟫) hbal
    simp only [inner_add_right, inner_zero_right, real_inner_self_eq_norm_sq] at he
    dsimp [u₁, u₂, u₃, A]
    linarith
  have hu₂A : u₂ < A := by linarith
  have hp : 0 ≤ p := hxy
  have hq : 0 ≤ q := hxz
  have hb₁ : b₁ - u₁ = -(p + q) := by
    have he := congrArg (fun v : Point => ⟪x, v⟫) hbal
    simp only [inner_add_right, inner_zero_right, real_inner_self_eq_norm_sq] at he
    dsimp [b₁, u₁, p, q]
    simp only [real_inner_comm] at he ⊢
    linarith
  let C₂ := b₂ - u₂
  by_cases hC : 0 < C₂
  · let w := y + (u₂ / A) • a
    have hw : w ≠ 0 := by
      intro he
      have hz : (u₂ / A - 1) • a + (1 : ℝ) • (a + y) + (0 : ℝ) • (-x) = 0 := by
        calc
          _ = w := by dsimp [w]; module
          _ = 0 := he
      have hh := CumulativeOrders.PlanarComparison.independent_coeff hi (u₂ / A - 1) 1 0 hz
      linarith [hh.2.1]
    let R₂ := ‖w‖ ^ 2
    have hR : 0 < R₂ := sq_pos_of_pos (norm_pos_iff.mpr hw)
    have hR₂ : R₂ = b₂ - u₂ ^ 2 / A := by
      dsimp [R₂, w, b₂, u₂, A]
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      rw [show ⟪y, a⟫ = ⟪a, y⟫ from real_inner_comm _ _]
      field_simp [ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr ha))]
      ring
    have huA : u₂ ^ 2 / A < u₂ := (div_lt_iff₀ hA).mpr (by
      nlinarith [mul_pos hu₂ (sub_pos.mpr hu₂A)])
    have hCR : C₂ < R₂ := by
      rw [hR₂]
      dsimp [C₂]
      linarith
    have hwA : ⟪w, a⟫ = 0 := by
      dsimp [w, u₂, A]
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [real_inner_comm]
      field_simp [ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr ha))]
      ring
    have hwZ : ⟪w, a + y⟫ = R₂ := by
      rw [inner_add_right, hwA, zero_add, hR₂]
      dsimp [w, b₂, u₂, A]
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr ha))]
      ring
    let t := C₂ / (2 * R₂)
    let c := (1 / 2 : ℝ) • a + t • w
    have hcA : 2 * ⟪c, a⟫ = ‖a‖ ^ 2 := by
      dsimp [c, A]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hwA,
        real_inner_self_eq_norm_sq]
      ring
    have hZnorm : ‖a + y‖ ^ 2 = A - 2 * u₂ + b₂ := by
      dsimp [A, u₂, b₂]
      rw [norm_add_sq_real]
      ring
    have hcZ : 2 * ⟪c, a + y⟫ = ‖a + y‖ ^ 2 := by
      have he : ⟪c, a + y⟫ = (1 / 2) * (A - u₂) + t * R₂ := by
        dsimp [c]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          inner_add_right, real_inner_self_eq_norm_sq, hwZ]
        dsimp [A, u₂]
        ring
      rw [he, hZnorm]
      dsimp [t, C₂]
      field_simp [ne_of_gt hR]
      ring
    let d := p - u₁ * u₂ / A
    have hwx : ⟪w, x⟫ = d := by
      dsimp [w, d, p, u₁, u₂, A]
      rw [inner_add_left, real_inner_smul_left]
      simp only [real_inner_comm]
      ring
    have hpower : ‖-x‖ ^ 2 + 2 * ⟪c, x⟫ = (b₁ - u₁) + (C₂ / R₂) * d := by
      have hax' : ⟪a, x⟫ = -u₁ := by dsimp [u₁]; ring
      dsimp [c, t, b₁]
      rw [norm_neg, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hax', hwx]
      field_simp [ne_of_gt hR]
      ring
    have hd : d < p := by
      have hp' : 0 < u₁ * u₂ / A := div_pos (mul_pos hu₁ hu₂) hA
      dsimp [d]
      linarith
    have hneg := path_power_neg hp hq hR hC hCR hd hb₁
    have hinside : ‖-x - c‖ < ‖c‖ := by
      apply norm_sub_lt_of_power_neg
      simp only [inner_neg_right, mul_neg, sub_neg_eq_add]
      rw [hpower]
      exact hneg
    have he : CumulativeOrders.Encloses (![0, a, a + y, -x] : Face → Point) c ‖c‖ := by
      intro i
      fin_cases i
      · change ‖(0 : Point) - c‖ ≤ ‖c‖
        rw [zero_sub, norm_neg]
      · exact (norm_sub_eq_of_contact hcA).le
      · exact (norm_sub_eq_of_contact hcZ).le
      · exact hinside.le
    have hO0 : ‖O‖ = r := by simpa using h.1 0
    have hOa : 2 * ⟪O, a⟫ = ‖a‖ ^ 2 := by
      have he := norm_sub_sq_real a O
      rw [show ‖a - O‖ = r from h.1 1, hO0, real_inner_comm] at he
      linarith
    have hOZ : 2 * ⟪O, a + y⟫ = ‖a + y‖ ^ 2 := by
      have he := norm_sub_sq_real (a + y) O
      rw [show ‖a + y - O‖ = r from h.1 2, hO0, real_inner_comm] at he
      linarith
    have hDa : ⟪O - c, a⟫ = 0 := by rw [inner_sub_left]; linarith
    have hDZ : ⟪O - c, a + y⟫ = 0 := by rw [inner_sub_left]; linarith
    have hcspan : c = (1 / 2 - t * (1 - u₂ / A)) • a + t • (a + y) := by
      dsimp [c, w]
      module
    have hDc : ⟪O - c, c⟫ = 0 := by
      calc
        ⟪O - c, c⟫ = ⟪O - c, (1 / 2 - t * (1 - u₂ / A)) • a + t • (a + y)⟫ := by
          rw [← hcspan]
        _ = 0 := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hDa, hDZ]
          ring
    have hcd : ⟪c, O - c⟫ = 0 := by rw [real_inner_comm]; exact hDc
    have hnorm := norm_add_sq_real c (O - c)
    have hco : c + (O - c) = O := by abel
    rw [hco, hcd] at hnorm
    have hle_sq : ‖c‖ ^ 2 ≤ ‖O‖ ^ 2 := by
      nlinarith only [hnorm, sq_nonneg ‖O - c‖]
    have hle0 : ‖c‖ ≤ ‖O‖ := (sq_le_sq₀ (norm_nonneg c) (norm_nonneg O)).mp hle_sq
    have hle : ‖c‖ ≤ r := by simpa only [hO0] using hle0
    have hrl : r ≤ ‖c‖ := (CumulativeOrders.AltitudeOrders.min_of_positive h).2 c ‖c‖ he
    have heq : ‖c‖ = r := le_antisymm hle hrl
    have hs : ‖c‖ ^ 2 = ‖O‖ ^ 2 := by rw [hO0, heq]
    have hzero : ‖O - c‖ ^ 2 = 0 := by nlinarith only [hnorm, hs]
    have hOc : O = c := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
    have hx := h.1 3
    rw [hOc, ← heq] at hx
    exact (ne_of_lt hinside) hx
  · have hCle : C₂ ≤ 0 := le_of_not_gt hC
    have he : CumulativeOrders.Encloses (![0, a, a + y, -x] : Face → Point)
        ((1 / 2 : ℝ) • a) (‖a‖ / 2) := by
      intro i
      fin_cases i
      · change ‖(0 : Point) - (1 / 2 : ℝ) • a‖ ≤ ‖a‖ / 2
        rw [zero_sub, norm_neg]
        exact (half_norm a).le
      · change ‖a - (1 / 2 : ℝ) • a‖ ≤ ‖a‖ / 2
        rw [show a - (1 / 2 : ℝ) • a = (1 / 2 : ℝ) • a by module]
        exact (half_norm a).le
      · change ‖a + y - (1 / 2 : ℝ) • a‖ ≤ ‖a‖ / 2
        apply mem_midpoint_of_slack
        have hz : ‖a + y‖ ^ 2 - ⟪a + y, a⟫ = C₂ := by
          dsimp [C₂, A, u₂, b₂]
          rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq]
          simp only [real_inner_comm]
          ring
        linarith
      · change ‖-x - (1 / 2 : ℝ) • a‖ ≤ ‖a‖ / 2
        apply mem_midpoint_of_slack
        rw [norm_neg, inner_neg_left]
        have hb := hb₁
        dsimp [u₁] at hb
        simp only [real_inner_comm] at hb ⊢
        linarith
    exact not_positiveBall_of_encloses_midpoint hi h rfl rfl he

/-- A strict four-contact row cannot have two nonnegative complementary dots. -/
theorem not_positiveBall_complementary {a b c d O : Point} {r : ℝ}
    (hi : AffineIndependent ℝ (![0, a, a + b, -c] : Face → Point))
    (hbal : a + b + c + d = 0) (hab : 0 ≤ ⟪a, b⟫) (hcd : 0 ≤ ⟪c, d⟫)
    (h : CumulativeOrders.PositiveBall (![0, a, a + b, -c] : Face → Point) O r) : False := by
  exact not_positiveBall_of_encloses_twoStep_midpoint hi h rfl rfl
    (encloses_complementary_midpoint hbal hab hcd)

/-- Nonnegative dots among the three nonbase steps exclude a strict row in
any of the three unoriented orders. -/
theorem not_positiveBall_singleton {u : Face → Point} {O : Point} {r : ℝ}
    (hi : ∀ k, AffineIndependent ℝ (CumulativeOrders.cumulativeOrdersOfSteps u k))
    (hbal : u 0 + u 1 + u 2 + u 3 = 0)
    (h12 : 0 ≤ ⟪u 1, u 2⟫) (h13 : 0 ≤ ⟪u 1, u 3⟫) (h23 : 0 ≤ ⟪u 2, u 3⟫)
    (k : Fin 3) (h : CumulativeOrders.PositiveBall (CumulativeOrders.cumulativeOrdersOfSteps u k) O r) : False := by
  have hp0 (j : Fin 3) : CumulativeOrders.cumulativeOrdersOfSteps u j 0 = 0 := by fin_cases j <;> rfl
  have hp1 (j : Fin 3) : CumulativeOrders.cumulativeOrdersOfSteps u j 1 = u 0 := by fin_cases j <;> rfl
  exact not_positiveBall_of_encloses_midpoint (hi k) h (hp0 k) (hp1 k) (by
    simpa only [hp1 k] using encloses_singleton_midpoint hbal h12 h13 h23 k)

end HearingTetrahedra.ContactTypes
