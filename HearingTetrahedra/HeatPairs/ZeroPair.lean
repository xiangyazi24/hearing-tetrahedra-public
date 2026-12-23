import HearingTetrahedra.HeatPairs.Radius
import HearingTetrahedra.AreaNormals.PairedGram
import HearingTetrahedra.ContactTypes.UniqueType
import HearingTetrahedra.AreaNormals.CrelleRelation
import HearingTetrahedra.StrictTie.OutwardGram
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inversion on the zero-defect partition sector

A saturated complementary partition has two orthogonal within-pair Gram entries.  Vanishing of
its Crelle numerator makes the two transverse vectors orthogonal as well.  Volume, surface area,
and the common diameter then recover the two pairs of face areas, including their internal
order, and hence the outward Gram matrix.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open TetraGram CumulativeOrders ContactTypes WithLp
open scoped BigOperators RealInnerProductSpace

/-- The scalar Gram matrix of a zero-defect complementary partition. -/
def pairGram (t A B C D : ℝ) : Face → Face → ℝ :=
  ![![A ^ 2, 0, -A ^ 2 * C ^ 2 / t ^ 2, -A ^ 2 * D ^ 2 / t ^ 2],
    ![0, B ^ 2, -B ^ 2 * C ^ 2 / t ^ 2, -B ^ 2 * D ^ 2 / t ^ 2],
    ![-A ^ 2 * C ^ 2 / t ^ 2, -B ^ 2 * C ^ 2 / t ^ 2, C ^ 2, 0],
    ![-A ^ 2 * D ^ 2 / t ^ 2, -B ^ 2 * D ^ 2 / t ^ 2, 0, D ^ 2]]

/-- The identities for the area vectors of a tetrahedron of type `pair true`. -/
structure PairChart (v : Face → Point) (σ : Equiv.Perm Face) : Prop where
  /-- The complementary diameter is twice the common cumulative radius. -/
  radius : rawMaximum v = ‖steps v (σ 0) + steps v (σ 1)‖ / 2
  /-- The first complementary pair is orthogonal. -/
  within_first : inner ℝ (steps v (σ 0)) (steps v (σ 1)) = 0
  /-- The second complementary pair is orthogonal. -/
  within_second : inner ℝ (steps v (σ 2)) (steps v (σ 3)) = 0
  /-- The first transverse cross entry is fixed by the two face areas. -/
  cross_first : inner ℝ (steps v (σ 0)) (steps v (σ 2)) =
    -(faceArea v (σ 0)) ^ 2 * (faceArea v (σ 2)) ^ 2 /
      ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2
  /-- The second transverse cross entry is fixed by the two face areas. -/
  cross_second : inner ℝ (steps v (σ 0)) (steps v (σ 3)) =
    -(faceArea v (σ 0)) ^ 2 * (faceArea v (σ 3)) ^ 2 /
      ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2
  /-- The third transverse cross entry is fixed by the two face areas. -/
  cross_third : inner ℝ (steps v (σ 1)) (steps v (σ 2)) =
    -(faceArea v (σ 1)) ^ 2 * (faceArea v (σ 2)) ^ 2 /
      ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2
  /-- The fourth transverse cross entry is fixed by the two face areas. -/
  cross_fourth : inner ℝ (steps v (σ 1)) (steps v (σ 3)) =
    -(faceArea v (σ 1)) ^ 2 * (faceArea v (σ 3)) ^ 2 /
      ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2
  /-- The diameter is the hypotenuse of the first pair. -/
  diameter_first : ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2 =
    faceArea v (σ 0) ^ 2 + faceArea v (σ 1) ^ 2
  /-- The diameter is also the hypotenuse of the second pair. -/
  diameter_second : ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2 =
    faceArea v (σ 2) ^ 2 + faceArea v (σ 3) ^ 2
  /-- The determinant fixes the product of all four face areas. -/
  area_product : faceArea v (σ 0) * faceArea v (σ 1) * faceArea v (σ 2) * faceArea v (σ 3) =
    ‖steps v (σ 0) + steps v (σ 1)‖ * (9 * volume v ^ 2 / 2)

/-- If three attained radii are bounded by `R` and one attains it, their maximum
is `R`. -/
theorem cumulative_max_eq_of_bounds (v : Face → Point) (R : ℝ)
    (hle : ∀ k, (certificate v k).radius ≤ R)
    (hex : ∃ k, (certificate v k).radius = R) :
    max (certificate v 0).radius (max (certificate v 1).radius (certificate v 2).radius) = R := by
  apply le_antisymm
  · exact max_le (hle 0) (max_le (hle 1) (hle 2))
  obtain ⟨k, hk⟩ := hex
  fin_cases k
  · have hk0 : (certificate v 0).radius = R := by simpa using hk
    rw [hk0]
    exact le_max_left _ _
  · have hk1 : (certificate v 1).radius = R := by simpa using hk
    rw [hk1]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · have hk2 : (certificate v 2).radius = R := by simpa using hk
    rw [hk2]
    exact (le_max_right _ _).trans (le_max_right _ _)

/-- The two grouped partition rows attain the diameter radius and the third has
strictly smaller radius. -/
theorem cumulativeRadius_of_pair {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face)
    (hx : ‖steps v (σ 0) - (1 / 2 : ℝ) • (steps v (σ 0) + steps v (σ 1))‖ =
      ‖steps v (σ 0) + steps v (σ 1)‖ / 2)
    (hy : ‖-steps v (σ 2) - (1 / 2 : ℝ) • (steps v (σ 0) + steps v (σ 1))‖ =
      ‖steps v (σ 0) + steps v (σ 1)‖ / 2) :
    rawMaximum v = ‖steps v (σ 0) + steps v (σ 1)‖ / 2 := by
  classical
  let u := steps v ∘ σ
  let X := u 0
  let Z := u 0 + u 1
  let Y := -u 2
  let P := cumulativeOrdersOfSteps u
  let g : ∀ k, Row (P k) := fun k => Classical.choice (row_exists _)
  obtain ⟨π, H⟩ := chart_fields v hv σ g
  have hi : AffineIndependent ℝ (cumulativeOrders Z X Y 0) := chart_indep_rows v hv σ 0
  have hy' : ‖Z - Y - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2 := by
    rw [show Z - Y - (1 / 2 : ℝ) • Z = -(Y - (1 / 2 : ℝ) • Z) by module, norm_neg]
    exact hy
  have hr0 : (g 0).radius = ‖Z‖ / 2 := (midpoint_fields hx.le hy.le (g 0)).1
  have hr1 : (g 1).radius = ‖Z‖ / 2 := (midpoint_fields hx.le hy'.le (g 1)).1
  have hr2 : (g 2).radius < ‖Z‖ / 2 :=
    diameter_gap_physical PlanarComparison.diameter_comparison hi hx.le hy.le (g 2).minimum
  have hc (j : Fin 3) : (certificate v j).radius ≤ ‖Z‖ / 2 := by
    obtain ⟨k, rfl⟩ := π.surjective j
    rw [← (H k).choose_spec.1]
    fin_cases k <;> linarith
  have hm : max (certificate v 0).radius
      (max (certificate v 1).radius (certificate v 2).radius) = ‖Z‖ / 2 := by
    apply cumulative_max_eq_of_bounds
    · exact hc
    refine ⟨π 0, ?_⟩
    rw [← (H 0).choose_spec.1, hr0]
  exact hm

/-- The zero-defect partition type supplies its transverse Gram chart. -/
theorem pairChart_of_pair {v : Face → Point} (hv : AffineIndependent ℝ v)
    (h : Pair v true) : ∃ σ : Equiv.Perm Face, PairChart v σ := by
  obtain ⟨σ, hx, hy, hzero⟩ := h
  let a := steps v (σ 0)
  let b := steps v (σ 1)
  let c := steps v (σ 2)
  let d := steps v (σ 3)
  let Z := a + b
  have hb : a + b + c + d = 0 := relabel_balance v σ
  have hcdsum : c + d = -Z := by
    apply eq_neg_of_add_eq_zero_right
    dsimp [Z]
    rw [← hb]
    abel
  have hnum : numerator (![0, a, Z, -c] : Face → Point) = 0 := hzero.mpr rfl
  have hformula := saturated_pair_formula a b c d hb hx hy
  have hab : inner ℝ a b = 0 := hformula.1
  have hcd : inner ℝ c d = 0 := hformula.2.1
  have haZ : inner ℝ a Z = ‖a‖ ^ 2 := midpoint_dot hx
  have hcZ : inner ℝ c Z = -‖c‖ ^ 2 := by
    have hY := midpoint_dot hy
    change inner ℝ (-c) Z = ‖-c‖ ^ 2 at hY
    simpa only [inner_neg_left, norm_neg, neg_eq_iff_eq_neg] using hY
  have ht0 : transversePair Z a (-c) = 0 := by
    have hn := numerator_saturated hx hy
    rw [hnum] at hn
    linarith
  have htAB : ‖Z‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    dsimp [Z]
    rw [norm_add_sq_real, hab]
    ring
  have htCD : ‖Z‖ ^ 2 = ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
    have hZcd : Z = -(c + d) := by rw [hcdsum, neg_neg]
    rw [hZcd, norm_neg, norm_add_sq_real, hcd]
    ring
  have ht : 0 < ‖Z‖ := by
    have ha : 0 < ‖a‖ := by
      rw [show ‖a‖ = faceArea v (σ 0) from StrictTie.Outward.outward_norm v (σ 0)]
      exact faceArea_pos v hv (σ 0)
    nlinarith [norm_nonneg Z, sq_nonneg ‖b‖]
  let x := ‖a‖ ^ 2 / ‖Z‖ ^ 2
  let y := ‖c‖ ^ 2 / ‖Z‖ ^ 2
  let p := a - x • Z
  let q := c + y • Z
  have hpZ : inner ℝ p Z = 0 := by
    simp only [p, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, haZ]
    dsimp [x]
    field_simp [ht.ne']
    ring
  have hqZ : inner ℝ q Z = 0 := by
    simp only [q, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hcZ]
    dsimp [y]
    field_simp [ht.ne']
    ring
  have hac_expand : inner ℝ a (-c) = x * y * ‖Z‖ ^ 2 - inner ℝ p q := by
    have ha : a = x • Z + p := by dsimp [p]; module
    have hc : -c = y • Z - q := by dsimp [q]; module
    rw [ha, hc]
    simp only [inner_add_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [show inner ℝ Z q = 0 from (real_inner_comm q Z).trans hqZ,
      show inner ℝ p Z = 0 from hpZ]
    ring
  have hpq : inner ℝ p q = 0 := by
    have he : transversePair Z a (-c) = -‖Z‖ ^ 2 * inner ℝ p q := by
      unfold transversePair
      rw [hac_expand, haZ]
      have hY : inner ℝ (-c) Z = ‖c‖ ^ 2 := by
        rw [inner_neg_left, hcZ, neg_neg]
      rw [hY]
      dsimp [x, y]
      field_simp [ht.ne']
      ring
    rw [ht0] at he
    have ht2 : ‖Z‖ ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
    exact (mul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr ht2)
  have hac : inner ℝ a c = -‖a‖ ^ 2 * ‖c‖ ^ 2 / ‖Z‖ ^ 2 := by
    have he := hac_expand
    rw [hpq, sub_zero, inner_neg_right] at he
    have hac0 : inner ℝ a c = -x * y * ‖Z‖ ^ 2 := by linarith
    dsimp [x, y] at hac0
    field_simp [ht.ne'] at hac0 ⊢
    nlinarith only [hac0]
  have had : inner ℝ a d = -‖a‖ ^ 2 * ‖d‖ ^ 2 / ‖Z‖ ^ 2 := by
    have he : inner ℝ a c + inner ℝ a d = -‖a‖ ^ 2 := by
      rw [← inner_add_right, hcdsum, inner_neg_right, haZ]
    have hd2 : ‖d‖ ^ 2 = ‖Z‖ ^ 2 - ‖c‖ ^ 2 := by linarith
    rw [hd2]
    field_simp [ht.ne'] at hac ⊢
    nlinarith only [he, hac, hd2]
  have hbc : inner ℝ b c = -‖b‖ ^ 2 * ‖c‖ ^ 2 / ‖Z‖ ^ 2 := by
    have he : inner ℝ a c + inner ℝ b c = -‖c‖ ^ 2 := by
      rw [← inner_add_left]
      rw [show inner ℝ (a + b) c = inner ℝ c (a + b) from real_inner_comm c (a + b)]
      exact hcZ
    have hb2 : ‖b‖ ^ 2 = ‖Z‖ ^ 2 - ‖a‖ ^ 2 := by linarith
    rw [hb2]
    field_simp [ht.ne'] at hac ⊢
    nlinarith only [he, hac, hb2]
  have hbd : inner ℝ b d = -‖b‖ ^ 2 * ‖d‖ ^ 2 / ‖Z‖ ^ 2 := by
    have he : inner ℝ b c + inner ℝ b d = -‖b‖ ^ 2 := by
      rw [← inner_add_right, hcdsum, inner_neg_right]
      have hbZ : inner ℝ b Z = ‖b‖ ^ 2 := by
        dsimp [Z]
        rw [inner_add_right, show inner ℝ b a = 0 from (real_inner_comm a b).trans hab,
          real_inner_self_eq_norm_sq, zero_add]
      rw [hbZ]
    have hb2 : ‖b‖ ^ 2 = ‖Z‖ ^ 2 - ‖a‖ ^ 2 := by linarith
    have hd2 : ‖d‖ ^ 2 = ‖Z‖ ^ 2 - ‖c‖ ^ 2 := by linarith
    rw [hb2, hd2]
    field_simp [ht.ne'] at hbc ⊢
    nlinarith only [he, hbc, hb2, hd2]
  have harea (i : Face) : ‖steps v (σ i)‖ = faceArea v (σ i) :=
    StrictTie.Outward.outward_norm v (σ i)
  have hr : rawMaximum v = ‖Z‖ / 2 :=
    cumulativeRadius_of_pair hv σ hx hy
  have hdet := AreaNormals.CrelleRelation.physical_det v σ
  have hminor := AreaNormals.CrelleRelation.point_minors a Z (-c)
  have haZ' : inner ℝ a Z = faceArea v (σ 0) ^ 2 := by simpa only [a, harea] using haZ
  have hZc : inner ℝ Z (-c) = faceArea v (σ 2) ^ 2 := by
    rw [inner_neg_right, show inner ℝ Z c = inner ℝ c Z from real_inner_comm c Z, hcZ, harea]
    ring
  have hac' : inner ℝ a (-c) = faceArea v (σ 0) ^ 2 * faceArea v (σ 2) ^ 2 / ‖Z‖ ^ 2 := by
    rw [inner_neg_right, hac, harea, harea]
    ring
  have htA : ‖Z‖ ^ 2 = faceArea v (σ 0) ^ 2 + faceArea v (σ 1) ^ 2 := by
    simpa only [a, b, harea] using htAB
  have htC : ‖Z‖ ^ 2 = faceArea v (σ 2) ^ 2 + faceArea v (σ 3) ^ 2 := by
    simpa only [c, d, harea] using htCD
  simp only [a, c, harea, norm_neg, haZ', hZc, hac'] at hminor
  have hm : AreaNormals.CrelleRelation.minors (faceArea v (σ 0) ^ 2) (‖Z‖ ^ 2)
      (faceArea v (σ 2) ^ 2) (faceArea v (σ 0) ^ 2)
      (faceArea v (σ 0) ^ 2 * faceArea v (σ 2) ^ 2 / ‖Z‖ ^ 2)
      (faceArea v (σ 2) ^ 2) =
      (faceArea v (σ 0) * faceArea v (σ 1) * faceArea v (σ 2) * faceArea v (σ 3) / ‖Z‖) ^ 2 := by
    have hB : faceArea v (σ 1) ^ 2 = ‖Z‖ ^ 2 - faceArea v (σ 0) ^ 2 := by linarith
    have hD : faceArea v (σ 3) ^ 2 = ‖Z‖ ^ 2 - faceArea v (σ 2) ^ 2 := by linarith
    unfold AreaNormals.CrelleRelation.minors
    field_simp [ht.ne']
    rw [hB, hD, show ‖Z‖ ^ 4 = (‖Z‖ ^ 2) ^ 2 by ring, htA]
    ring
  rw [hm] at hminor
  have hprod_sq : (9 * volume v ^ 2 / 2) ^ 2 =
      (faceArea v (σ 0) * faceArea v (σ 1) * faceArea v (σ 2) * faceArea v (σ 3) / ‖Z‖) ^ 2 := by
    rw [← hdet]
    exact hminor.symm
  have hN : 9 * volume v ^ 2 / 2 =
      faceArea v (σ 0) * faceArea v (σ 1) * faceArea v (σ 2) * faceArea v (σ 3) / ‖Z‖ :=
    AreaNormals.PairedGram.positive_root_eq _ _ (by have := volume_pos v hv; positivity)
      (by
        apply div_pos _ ht
        have h0 := faceArea_pos v hv (σ 0)
        have h1 := faceArea_pos v hv (σ 1)
        have h2 := faceArea_pos v hv (σ 2)
        have h3 := faceArea_pos v hv (σ 3)
        positivity) hprod_sq
  have hprod : faceArea v (σ 0) * faceArea v (σ 1) * faceArea v (σ 2) * faceArea v (σ 3) =
      ‖Z‖ * (9 * volume v ^ 2 / 2) := by
    have hp := (div_eq_iff ht.ne').mp hN.symm
    rw [hp]
    ring
  refine ⟨σ, hr, hab, hcd, ?_, ?_, ?_, ?_, htA, htC, hprod⟩
  · simpa only [a, c, Z, harea] using hac
  · simpa only [a, d, Z, harea] using had
  · simpa only [b, c, Z, harea] using hbc
  · simpa only [b, d, Z, harea] using hbd

/-- Every Gram entry in the partition chart has the stated scalar formula. -/
theorem PairChart.gram {v : Face → Point} {σ : Equiv.Perm Face}
    (C : PairChart v σ) (k l : Face) :
    inner ℝ (steps v (σ k)) (steps v (σ l)) =
      pairGram ‖steps v (σ 0) + steps v (σ 1)‖ (faceArea v (σ 0))
        (faceArea v (σ 1)) (faceArea v (σ 2)) (faceArea v (σ 3)) k l := by
  have hn (i : Face) : inner ℝ (steps v (σ i)) (steps v (σ i)) = faceArea v (σ i) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, steps, StrictTie.Outward.outward_norm]
  have h10 : inner ℝ (steps v (σ 1)) (steps v (σ 0)) = 0 :=
    (real_inner_comm (steps v (σ 0)) (steps v (σ 1))).trans C.within_first
  have h32 : inner ℝ (steps v (σ 3)) (steps v (σ 2)) = 0 :=
    (real_inner_comm (steps v (σ 2)) (steps v (σ 3))).trans C.within_second
  have h20 : inner ℝ (steps v (σ 2)) (steps v (σ 0)) =
      -(faceArea v (σ 0)) ^ 2 * (faceArea v (σ 2)) ^ 2 /
        ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2 :=
    (real_inner_comm (steps v (σ 0)) (steps v (σ 2))).trans C.cross_first
  have h30 : inner ℝ (steps v (σ 3)) (steps v (σ 0)) =
      -(faceArea v (σ 0)) ^ 2 * (faceArea v (σ 3)) ^ 2 /
        ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2 :=
    (real_inner_comm (steps v (σ 0)) (steps v (σ 3))).trans C.cross_second
  have h21 : inner ℝ (steps v (σ 2)) (steps v (σ 1)) =
      -(faceArea v (σ 1)) ^ 2 * (faceArea v (σ 2)) ^ 2 /
        ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2 :=
    (real_inner_comm (steps v (σ 1)) (steps v (σ 2))).trans C.cross_third
  have h31 : inner ℝ (steps v (σ 3)) (steps v (σ 1)) =
      -(faceArea v (σ 1)) ^ 2 * (faceArea v (σ 3)) ^ 2 /
        ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2 :=
    (real_inner_comm (steps v (σ 1)) (steps v (σ 3))).trans C.cross_fourth
  fin_cases k <;> fin_cases l <;> simp only [pairGram] <;>
    first
    | apply hn
    | exact C.within_first | exact C.within_second | exact h10 | exact h32
    | exact C.cross_first | exact C.cross_second | exact C.cross_third | exact C.cross_fourth
    | exact h20 | exact h30 | exact h21 | exact h31

/-- A pair of positive areas is recovered from its sum and product. -/
theorem pair_sum_sqrt {t A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ht : t ^ 2 = A ^ 2 + B ^ 2) : A + B = Real.sqrt (t ^ 2 + 2 * (A * B)) := by
  have hs : (A + B) ^ 2 = t ^ 2 + 2 * (A * B) := by nlinarith
  rw [← hs, Real.sqrt_sq (by positivity)]

/-- At a fixed product, the sum of these two square roots determines the sum of
the two pair products. -/
theorem pair_sum_of_radicals {t p q r s : ℝ} (ht : 0 < t)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (hprod : p * q = r * s)
    (h : Real.sqrt (t ^ 2 + 2 * p) + Real.sqrt (t ^ 2 + 2 * q) =
      Real.sqrt (t ^ 2 + 2 * r) + Real.sqrt (t ^ 2 + 2 * s)) : p + q = r + s := by
  let F := fun K x => 2 * t ^ 2 + 2 * x + 2 * Real.sqrt (t ^ 4 + 2 * t ^ 2 * x + 4 * K)
  have hsquare (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      (Real.sqrt (t ^ 2 + 2 * x) + Real.sqrt (t ^ 2 + 2 * y)) ^ 2 = F (x * y) (x + y) := by
    have hx' := Real.sq_sqrt (show 0 ≤ t ^ 2 + 2 * x by positivity)
    have hy' := Real.sq_sqrt (show 0 ≤ t ^ 2 + 2 * y by positivity)
    have hm : Real.sqrt (t ^ 2 + 2 * x) * Real.sqrt (t ^ 2 + 2 * y) =
        Real.sqrt ((t ^ 2 + 2 * x) * (t ^ 2 + 2 * y)) :=
      (Real.sqrt_mul (by positivity) _).symm
    rw [add_sq, hx', hy', show 2 * Real.sqrt (t ^ 2 + 2 * x) * Real.sqrt (t ^ 2 + 2 * y) =
      2 * (Real.sqrt (t ^ 2 + 2 * x) * Real.sqrt (t ^ 2 + 2 * y)) by ring, hm]
    have he : (t ^ 2 + 2 * x) * (t ^ 2 + 2 * y) =
        t ^ 4 + 2 * t ^ 2 * (x + y) + 4 * (x * y) := by ring
    rw [he]
    dsimp [F]
    ring
  have hF : F (p * q) (p + q) = F (p * q) (r + s) := by
    have he := congrArg (fun z : ℝ => z ^ 2) h
    rw [hsquare p q hp hq, hsquare r s hr hs, ← hprod] at he
    exact he
  have hlt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : F (p * q) x < F (p * q) y := by
    have ha : 0 ≤ t ^ 4 + 2 * t ^ 2 * x + 4 * (p * q) := by positivity
    have harg : t ^ 4 + 2 * t ^ 2 * x + 4 * (p * q) <
        t ^ 4 + 2 * t ^ 2 * y + 4 * (p * q) := by nlinarith [sq_pos_of_pos ht]
    have hroot := Real.sqrt_lt_sqrt ha harg
    dsimp [F]
    nlinarith
  rcases lt_trichotomy (p + q) (r + s) with hlt' | heq | hgt'
  · exact False.elim ((ne_of_lt (hlt (by positivity) hlt')) hF)
  · exact heq
  · exact False.elim ((ne_of_gt (hlt (by positivity) hgt')) hF)

/-- Common diameter and surface data determine the two within-pair products,
up to exchanging the complementary pairs. -/
theorem pair_products_match {t A B C D E F G H : ℝ}
    (ht : 0 < t) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hE : 0 < E) (hF : 0 < F) (hG : 0 < G) (hH : 0 < H)
    (ht₁ : t ^ 2 = A ^ 2 + B ^ 2) (ht₂ : t ^ 2 = C ^ 2 + D ^ 2)
    (ht₃ : t ^ 2 = E ^ 2 + F ^ 2) (ht₄ : t ^ 2 = G ^ 2 + H ^ 2)
    (hprod : A * B * C * D = E * F * G * H) (hsum : A + B + C + D = E + F + G + H) :
    (A * B = E * F ∧ C * D = G * H) ∨ (A * B = G * H ∧ C * D = E * F) := by
  have hp : 0 < A * B := mul_pos hA hB
  have hq : 0 < C * D := mul_pos hC hD
  have hr : 0 < E * F := mul_pos hE hF
  have hs : 0 < G * H := mul_pos hG hH
  have hpq : A * B * (C * D) = E * F * (G * H) := by nlinarith [hprod]
  have hrads : Real.sqrt (t ^ 2 + 2 * (A * B)) + Real.sqrt (t ^ 2 + 2 * (C * D)) =
      Real.sqrt (t ^ 2 + 2 * (E * F)) + Real.sqrt (t ^ 2 + 2 * (G * H)) := by
    rw [← pair_sum_sqrt hA hB ht₁, ← pair_sum_sqrt hC hD ht₂,
      ← pair_sum_sqrt hE hF ht₃, ← pair_sum_sqrt hG hH ht₄]
    nlinarith
  have hsumprod := pair_sum_of_radicals ht hp hq hr hs hpq hrads
  exact AreaNormals.PairedGram.same_sum_product _ _ _ _ hsumprod hpq

/-- Interchange the two complementary pairs. -/
def exchangePairs : Equiv.Perm Face := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

/-- The scalar partition Gram matrices agree after the appropriate pair and
within-pair permutations. -/
theorem pairGram_match {t A B C D E F G H : ℝ}
    (ht : 0 < t) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hE : 0 < E) (hF : 0 < F) (hG : 0 < G) (hH : 0 < H)
    (ht₁ : t ^ 2 = A ^ 2 + B ^ 2) (ht₂ : t ^ 2 = C ^ 2 + D ^ 2)
    (ht₃ : t ^ 2 = E ^ 2 + F ^ 2) (ht₄ : t ^ 2 = G ^ 2 + H ^ 2)
    (hprod : A * B * C * D = E * F * G * H) (hsum : A + B + C + D = E + F + G + H) :
    ∃ ρ : Equiv.Perm Face, ∀ i j,
      pairGram t A B C D i j = pairGram t E F G H (ρ i) (ρ j) := by
  rcases pair_products_match ht hA hB hC hD hE hF hG hH ht₁ ht₂ ht₃ ht₄ hprod hsum with
    ⟨hAB, hCD⟩ | ⟨hAB, hCD⟩
  · have hsAB : A + B = E + F := by
      rw [pair_sum_sqrt hA hB ht₁, pair_sum_sqrt hE hF ht₃, hAB]
    have hsCD : C + D = G + H := by
      rw [pair_sum_sqrt hC hD ht₂, pair_sum_sqrt hG hH ht₄, hCD]
    rcases AreaNormals.PairedGram.same_sum_product A B E F hsAB hAB with ⟨hA', hB'⟩ | ⟨hA', hB'⟩ <;>
      rcases AreaNormals.PairedGram.same_sum_product C D G H hsCD hCD with ⟨hC', hD'⟩ | ⟨hC', hD'⟩
    · refine ⟨Equiv.refl _, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [pairGram, hA', hB', hC', hD']
    · refine ⟨Equiv.swap 2 3, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [pairGram, Equiv.swap_apply_def, hA', hB', hC', hD']
    · refine ⟨Equiv.swap 0 1, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [pairGram, Equiv.swap_apply_def, hA', hB', hC', hD']
    · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3), fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [pairGram, Equiv.swap_apply_def, hA', hB', hC', hD']
  · have hsAB : A + B = G + H := by
      rw [pair_sum_sqrt hA hB ht₁, pair_sum_sqrt hG hH ht₄, hAB]
    have hsCD : C + D = E + F := by
      rw [pair_sum_sqrt hC hD ht₂, pair_sum_sqrt hE hF ht₃, hCD]
    rcases AreaNormals.PairedGram.same_sum_product A B G H hsAB hAB with ⟨hA', hB'⟩ | ⟨hA', hB'⟩ <;>
      rcases AreaNormals.PairedGram.same_sum_product C D E F hsCD hCD with ⟨hC', hD'⟩ | ⟨hC', hD'⟩
    · refine ⟨exchangePairs, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp [pairGram, exchangePairs, Equiv.swap_apply_def, hA', hB', hC', hD'] <;> ring
    · refine ⟨(Equiv.swap 2 3).trans exchangePairs, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp [pairGram, exchangePairs, Equiv.swap_apply_def, hA', hB', hC', hD'] <;> ring
    · refine ⟨(Equiv.swap 0 1).trans exchangePairs, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp [pairGram, exchangePairs, Equiv.swap_apply_def, hA', hB', hC', hD'] <;> ring
    · refine ⟨(Equiv.swap 0 1).trans ((Equiv.swap 2 3).trans exchangePairs), fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp [pairGram, exchangePairs, Equiv.swap_apply_def, hA', hB', hC', hD'] <;> ring

/-- Common volume, surface area, and cumulative radius recover the outward area Gram of two
zero-defect partition tetrahedra. -/
theorem zeroPair_gram {v w : Face → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) (hvP : Pair v true) (hwP : Pair w true)
    (hV : volume v = volume w) (hS : surfaceArea v = surfaceArea w)
    (hR : rawMaximum v = rawMaximum w) :
    ∃ ρ : Equiv.Perm Face, ∀ i j,
      inner ℝ (steps v i) (steps v j) = inner ℝ (steps w (ρ i)) (steps w (ρ j)) := by
  obtain ⟨σ, C⟩ := pairChart_of_pair hv hvP
  obtain ⟨τ, D⟩ := pairChart_of_pair hw hwP
  have ht : ‖steps v (σ 0) + steps v (σ 1)‖ = ‖steps w (τ 0) + steps w (τ 1)‖ := by
    have h₁ := C.radius
    have h₂ := D.radius
    rw [hR] at h₁
    have hp₁ : 0 < ‖steps v (σ 0) + steps v (σ 1)‖ := by
      have hpos := faceArea_pos v hv (σ 0)
      have hsq := C.diameter_first
      have hnorm : ‖steps v (σ 0)‖ = faceArea v (σ 0) := StrictTie.Outward.outward_norm v (σ 0)
      nlinarith [norm_nonneg (steps v (σ 0) + steps v (σ 1))]
    nlinarith
  have ht₁ : ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2 =
      faceArea v (σ 0) ^ 2 + faceArea v (σ 1) ^ 2 := C.diameter_first
  have ht₂ : ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2 =
      faceArea v (σ 2) ^ 2 + faceArea v (σ 3) ^ 2 := C.diameter_second
  have ht₃ : ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2 =
      faceArea w (τ 0) ^ 2 + faceArea w (τ 1) ^ 2 := by rw [ht, D.diameter_first]
  have ht₄ : ‖steps v (σ 0) + steps v (σ 1)‖ ^ 2 =
      faceArea w (τ 2) ^ 2 + faceArea w (τ 3) ^ 2 := by rw [ht, D.diameter_second]
  have hprod : faceArea v (σ 0) * faceArea v (σ 1) * faceArea v (σ 2) * faceArea v (σ 3) =
      faceArea w (τ 0) * faceArea w (τ 1) * faceArea w (τ 2) * faceArea w (τ 3) := by
    rw [C.area_product, D.area_product, ht, hV]
  have hsum : faceArea v (σ 0) + faceArea v (σ 1) + faceArea v (σ 2) + faceArea v (σ 3) =
      faceArea w (τ 0) + faceArea w (τ 1) + faceArea w (τ 2) + faceArea w (τ 3) := by
    have h₁ := Equiv.sum_comp σ (faceArea v)
    have h₂ := Equiv.sum_comp τ (faceArea w)
    simp only [Fin.sum_univ_four] at h₁ h₂
    calc
      _ = surfaceArea v := by simpa only [surfaceArea, Fin.sum_univ_four] using h₁
      _ = surfaceArea w := hS
      _ = _ := by simpa only [surfaceArea, Fin.sum_univ_four] using h₂.symm
  have htpos : 0 < ‖steps v (σ 0) + steps v (σ 1)‖ := by
    have hp := faceArea_pos v hv (σ 0)
    have hn := StrictTie.Outward.outward_norm v (σ 0)
    nlinarith [norm_nonneg (steps v (σ 0) + steps v (σ 1))]
  obtain ⟨ρ, hρ⟩ := pairGram_match htpos
    (faceArea_pos v hv (σ 0)) (faceArea_pos v hv (σ 1))
    (faceArea_pos v hv (σ 2)) (faceArea_pos v hv (σ 3))
    (faceArea_pos w hw (τ 0)) (faceArea_pos w hw (τ 1))
    (faceArea_pos w hw (τ 2)) (faceArea_pos w hw (τ 3))
    ht₁ ht₂ ht₃ ht₄ hprod hsum
  refine ⟨σ.symm.trans (ρ.trans τ), fun i j => ?_⟩
  change inner ℝ (steps v i) (steps v j) =
    inner ℝ (steps w (τ (ρ (σ.symm i)))) (steps w (τ (ρ (σ.symm j))))
  calc
    inner ℝ (steps v i) (steps v j) =
        pairGram ‖steps v (σ 0) + steps v (σ 1)‖ (faceArea v (σ 0))
          (faceArea v (σ 1)) (faceArea v (σ 2)) (faceArea v (σ 3)) (σ.symm i) (σ.symm j) := by
      simpa using C.gram (σ.symm i) (σ.symm j)
    _ = pairGram ‖steps v (σ 0) + steps v (σ 1)‖ (faceArea w (τ 0))
        (faceArea w (τ 1)) (faceArea w (τ 2)) (faceArea w (τ 3))
        (ρ (σ.symm i)) (ρ (σ.symm j)) := hρ _ _
    _ = pairGram ‖steps w (τ 0) + steps w (τ 1)‖ (faceArea w (τ 0))
        (faceArea w (τ 1)) (faceArea w (τ 2)) (faceArea w (τ 3))
        (ρ (σ.symm i)) (ρ (σ.symm j)) := by rw [ht]
    _ = inner ℝ (steps w (τ (ρ (σ.symm i)))) (steps w (τ (ρ (σ.symm j)))) :=
      (D.gram _ _).symm

end HearingTetrahedra.HeatPairs
