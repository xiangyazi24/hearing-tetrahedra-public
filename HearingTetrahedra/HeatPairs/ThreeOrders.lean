import HearingTetrahedra.HeatPairs.Crelle
import HearingTetrahedra.HeatPairs.Radius
import HearingTetrahedra.ContactTypes.UniqueType
import HearingTetrahedra.StrictTie.CrelleSign
import HearingTetrahedra.ContactTypes.IntrinsicSupport

/-!
# Tetrahedra with three strict maximizing orders

Three strict maximizing cumulative orders have a common attained radius. Their
paired Crelle numerators are equal and negative. In complementary Gram
coordinates this makes the three opposite-pair products equal and positive,
so every off-diagonal area-vector inner product is negative. The resulting
strict-tie weights give the principal-minor and Crelle identities in physical
area units, with the maximal certificate radius as the enclosing radius.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open TetraGram CumulativeOrders ContactTypes StrictTie Matrix WithLp
open scoped RealInnerProductSpace BigOperators InnerProductSpace

/-- Affine independence of `0,X,Z,Y` gives linear independence of `X,Z,Y`. -/
private theorem linearIndependent_of_affine_zero {X Z Y : Point}
    (h : AffineIndependent ℝ (![0, X, Z, Y] : Face → Point)) :
    LinearIndependent ℝ (![X, Z, Y] : Fin 3 → Point) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  let p : Face → Point := ![0, X, Z, Y]
  let c : Face → ℝ := ![-∑ i, a i, a 0, a 1, a 2]
  have hs : ∑ i, c i = ∑ _i : Face, (0 : ℝ) := by
    simp [c, Fin.sum_univ_four, Fin.sum_univ_three]
    ring
  have ha' : a 0 • X + a 1 • Z + a 2 • Y = 0 := by
    simpa [Fin.sum_univ_three] using ha
  have hm : ∑ i, c i • p i = ∑ i, (0 : ℝ) • p i := by
    simpa [c, p, Fin.sum_univ_four, Fin.sum_univ_three] using ha'
  have hp : AffineIndependent ℝ p := h
  have hc := hp.eq_of_sum_eq_sum (s := Finset.univ) hs hm j.succ (Finset.mem_univ _)
  fin_cases j <;> simpa [c] using hc

/-- Three strict winners have positive four-contact balls at one common
attained radius. -/
private theorem common_positiveBalls {P : Fin 3 → Face → Point}
    (h : AltitudeOrders.StrictMaxCount P 3) :
    ∃ r : ℝ, (∀ k, MinimumRadius (P k) r) ∧
      ∀ k, ∃ O : Point, PositiveBall (P k) O r := by
  obtain ⟨r, I, hr, hcard, hwin, hpos⟩ := h
  have hI : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hcard)
  have hmem (k : Fin 3) : k ∈ I := hI.symm ▸ Finset.mem_univ k
  have heq (j k : Fin 3) : r j = r k :=
    le_antisymm ((hwin k).mp (hmem k) j) ((hwin j).mp (hmem j) k)
  refine ⟨r 0, fun k => ?_, fun k => ?_⟩
  · simpa only [heq k 0] using hr k
  · obtain ⟨O, hO⟩ := hpos k (hmem k)
    exact ⟨O, by simpa only [heq k 0] using hO⟩

/-- The first two strict orders have equal negative numerators, and their
swapped fourth contacts give a strictly negative opposite-face dot. -/
private theorem tied_pair_data (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face)
    (h : AltitudeOrders.StrictMaxCount
      (cumulativeOrdersOfSteps (steps v ∘ σ)) 3) :
    numerator (cumulativeOrdersOfSteps (steps v ∘ σ) 0) =
        numerator (cumulativeOrdersOfSteps (steps v ∘ σ) 1) ∧
      numerator (cumulativeOrdersOfSteps (steps v ∘ σ) 0) < 0 ∧
      ⟪(steps v ∘ σ) 2, (steps v ∘ σ) 3⟫_ℝ < 0 := by
  let u : Face → Point := steps v ∘ σ
  obtain ⟨r, _, hb⟩ := common_positiveBalls h
  obtain ⟨O, hO⟩ := hb 0
  obtain ⟨U, hU⟩ := hb 1
  change PositiveBall (![0, u 0, u 0 + u 1, -u 2] : Face → Point) O r at hO
  change PositiveBall (![0, u 0, u 0 + u 1, (u 0 + u 1) - -u 2] : Face → Point) U r at hU
  have hi : AffineIndependent ℝ (![0, u 0, u 0 + u 1, -u 2] : Face → Point) :=
    chart_indep_rows v hv σ 0
  have hind := linearIndependent_of_affine_zero hi
  have hn := Outward.swapped_numerator_eq_neg (u 0) (u 0 + u 1) (-u 2) O U r hO hU hind
  have hd := Outward.swapped_dot_neg (u 0) (u 0 + u 1) (-u 2) O U r r hO hU hind
  have hbal : u 0 + u 1 + u 2 + u 3 = 0 := relabel_balance v σ
  have hlast : u 3 = -(u 0 + u 1 + u 2) := eq_neg_of_add_eq_zero_right hbal
  have hfourth : -u 2 - (u 0 + u 1) = u 3 := by rw [hlast]; abel
  rw [hfourth] at hd
  refine ⟨?_, ?_, ?_⟩
  · exact hn.1
  · exact hn.2
  · simpa only [neg_neg, real_inner_comm] using hd

/-- The first numerator is twice the third complementary product less the
first two. -/
private theorem numerator_zero_formula {u : Face → Point}
    (hbal : u 0 + u 1 + u 2 + u 3 = 0) :
    numerator (cumulativeOrdersOfSteps u 0) =
      2 * (⟪u 0, u 3⟫_ℝ * ⟪u 1, u 2⟫_ℝ -
        ⟪u 0, u 1⟫_ℝ * ⟪u 2, u 3⟫_ℝ -
        ⟪u 0, u 2⟫_ℝ * ⟪u 1, u 3⟫_ℝ) := by
  have hlast : u 3 = -(u 0 + u 1 + u 2) := eq_neg_of_add_eq_zero_right hbal
  rw [hlast]
  simp [numerator, cumulativeOrdersOfSteps, cumulativeOrders,
    norm_add_sq_real, inner_add_left, inner_add_right, inner_neg_left,
    inner_neg_right, real_inner_comm] ; ring

/-- The second numerator is twice the second complementary product less the
first and third. -/
private theorem numerator_one_formula {u : Face → Point}
    (hbal : u 0 + u 1 + u 2 + u 3 = 0) :
    numerator (cumulativeOrdersOfSteps u 1) =
      2 * (⟪u 0, u 2⟫_ℝ * ⟪u 1, u 3⟫_ℝ -
        ⟪u 0, u 1⟫_ℝ * ⟪u 2, u 3⟫_ℝ -
        ⟪u 0, u 3⟫_ℝ * ⟪u 1, u 2⟫_ℝ) := by
  have hlast : u 3 = -(u 0 + u 1 + u 2) := eq_neg_of_add_eq_zero_right hbal
  rw [hlast]
  simp [numerator, cumulativeOrdersOfSteps, cumulativeOrders, norm_sub_sq_real,
    norm_add_sq_real, inner_add_left, inner_add_right, inner_neg_left,
    inner_neg_right, real_inner_comm] ; ring

/-- Equality of the first two numerators equates the second and third
complementary products. -/
private theorem pairing_eq_of_numerator_eq {u : Face → Point}
    (hbal : u 0 + u 1 + u 2 + u 3 = 0)
    (h : numerator (cumulativeOrdersOfSteps u 0) =
      numerator (cumulativeOrdersOfSteps u 1)) :
    ⟪u 0, u 2⟫_ℝ * ⟪u 1, u 3⟫_ℝ =
      ⟪u 0, u 3⟫_ℝ * ⟪u 1, u 2⟫_ℝ := by
  rw [numerator_zero_formula hbal, numerator_one_formula hbal] at h
  linarith

/-- A positive product with negative right factor has negative left factor. -/
private theorem neg_left_of_mul_pos_of_neg_right {a b : ℝ}
    (h : 0 < a * b) (hb : b < 0) : a < 0 := by
  by_contra! ha
  have hn := mul_nonpos_of_nonneg_of_nonpos ha hb.le
  linarith

/-- A positive product with negative left factor has negative right factor. -/
private theorem neg_right_of_mul_pos_of_neg_left {a b : ℝ}
    (h : 0 < a * b) (ha : a < 0) : b < 0 := by
  rw [mul_comm] at h
  exact neg_left_of_mul_pos_of_neg_right h ha

/-- The determinant of three area vectors is the squared sum of the weights of the strict tie times
their product. -/
private theorem determinant_eq_weight (v : Face → Point)
    (S : StrictTieShape (E := Point))
    (hS : ∀ i, S.areaVector i = steps v i) :
    (9 * volume v ^ 2 / 2) ^ 2 = S.weightSum ^ 2 * S.weightProduct := by
  have hn (i : Face) : ‖steps v i‖ ^ 2 = S.weight i * (S.weightSum - S.weight i) := by
    rw [← hS i, S.norm_sq]
  have ho (i j : Face) (hij : i ≠ j) :
      ⟪steps v i, steps v j⟫_ℝ = -S.weight i * S.weight j := by
    rw [← hS i, ← hS j, S.off_diagonal i j hij]
  have hweights : AreaNormals.CrelleRelation.minors (‖steps v 0‖ ^ 2) (‖steps v 1‖ ^ 2)
      (‖steps v 2‖ ^ 2) ⟪steps v 0, steps v 1⟫_ℝ ⟪steps v 0, steps v 2⟫_ℝ
      ⟪steps v 1, steps v 2⟫_ℝ = S.weightSum ^ 2 * S.weightProduct := by
    rw [hn 0, hn 1, hn 2, ho 0 1 (by decide), ho 0 2 (by decide), ho 1 2 (by decide)]
    have h := Outward.principal_minor (S.weight 0) (S.weight 1) (S.weight 2) (S.weight 3)
    simpa [AreaNormals.CrelleRelation.minors, StrictTieShape.weightSum, StrictTieShape.weightProduct,
      Fin.sum_univ_four, Fin.prod_univ_four] using h
  have hminor : AreaNormals.CrelleRelation.minors (‖steps v 0‖ ^ 2) (‖steps v 1‖ ^ 2)
      (‖steps v 2‖ ^ 2) ⟪steps v 0, steps v 1⟫_ℝ ⟪steps v 0, steps v 2⟫_ℝ
      ⟪steps v 1, steps v 2⟫_ℝ = (9 * volume v ^ 2 / 2) ^ 2 := by
    rw [AreaNormals.CrelleRelation.point_minors]
    have h := AreaNormals.CrelleRelation.physical_det v (Equiv.refl Face)
    have h' : (AreaNormals.outwardAreaVector v 0 ⬝ᵥ
        (AreaNormals.outwardAreaVector v 2 ⨯₃ AreaNormals.outwardAreaVector v 1)) ^ 2 =
        (9 * volume v ^ 2 / 2) ^ 2 := by
      simpa [steps, LinearMap.map_add₂, map_neg, dotProduct_add, dotProduct_neg,
        dot_self_cross, zero_add] using h
    simp only [steps, ofLp_toLp]
    have hc : AreaNormals.outwardAreaVector v 1 ⨯₃ AreaNormals.outwardAreaVector v 2 =
        -(AreaNormals.outwardAreaVector v 2 ⨯₃ AreaNormals.outwardAreaVector v 1) := by
      have hneg := congrArg Neg.neg (cross_anticomm (AreaNormals.outwardAreaVector v 1)
        (AreaNormals.outwardAreaVector v 2))
      simpa only [neg_neg] using hneg
    rw [hc, dotProduct_neg, neg_sq]
    exact h'
  exact hminor.symm.trans hweights

/-- If all three orders are strict maximizers, then the area vectors are given by the three weights
of a strict tie, and the volume and the cumulative radius are the stated functions of the weights.
-/
theorem threeOrders_presentation (v : Face → Point) (hv : AffineIndependent ℝ v)
    (hstrict : Interior v 3) :
    ∃ S : StrictTieShape (E := Point),
      (∀ i, S.areaVector i = toLp 2 (AreaNormals.outwardAreaVector v i)) ∧
      (9 * volume v ^ 2 / 2) ^ 2 = S.weightSum ^ 2 * S.weightProduct ∧
      CrelleEquation (faceAreaProduct v) ((9 * volume v ^ 2 / 2) ^ 2)
        (rawMaximum v) (-2 * S.weightProduct) := by
  have hs := (strict_iff_shapeStrictMaxCount hv 3).mp hstrict
  obtain ⟨r, hr, hb⟩ := common_positiveBalls hs
  have hpair₀ := tied_pair_data v hv (Equiv.refl Face) (hs.at_order (Equiv.refl Face))
  have hpair₁ := tied_pair_data v hv (Equiv.swap 1 2) (hs.at_order (Equiv.swap 1 2))
  have hpair₂ := tied_pair_data v hv (Equiv.swap 0 2) (hs.at_order (Equiv.swap 0 2))
  have hbal : steps v 0 + steps v 1 + steps v 2 + steps v 3 = 0 :=
    relabel_balance v (Equiv.refl Face)
  have hq : ⟪steps v 0, steps v 2⟫_ℝ * ⟪steps v 1, steps v 3⟫_ℝ =
      ⟪steps v 0, steps v 3⟫_ℝ * ⟪steps v 1, steps v 2⟫_ℝ := by
    apply pairing_eq_of_numerator_eq hbal
    simpa only [Function.comp_def, Equiv.refl_apply] using hpair₀.1
  have hp : ⟪steps v 0, steps v 1⟫_ℝ * ⟪steps v 2, steps v 3⟫_ℝ =
      ⟪steps v 0, steps v 2⟫_ℝ * ⟪steps v 1, steps v 3⟫_ℝ := by
    have he := pairing_eq_of_numerator_eq (u := steps v ∘ Equiv.swap 0 2)
      (relabel_balance v (Equiv.swap 0 2)) hpair₂.1
    simp [Function.comp_apply, Equiv.swap_apply_def] at he
    rw [show ⟪steps v 2, steps v 0⟫_ℝ = ⟪steps v 0, steps v 2⟫_ℝ from real_inner_comm _ _,
      show ⟪steps v 1, steps v 0⟫_ℝ = ⟪steps v 0, steps v 1⟫_ℝ from real_inner_comm _ _] at he
    linear_combination -he
  have hA : 0 < ⟪steps v 0, steps v 1⟫_ℝ * ⟪steps v 2, steps v 3⟫_ℝ := by
    have hn : numerator (cumulativeOrdersOfSteps (steps v) 0) < 0 := by
      simpa only [Function.comp_def, Equiv.refl_apply] using hpair₀.2.1
    rw [numerator_zero_formula hbal] at hn
    nlinarith
  have hB : 0 < ⟪steps v 0, steps v 2⟫_ℝ * ⟪steps v 1, steps v 3⟫_ℝ := hp ▸ hA
  have hC : 0 < ⟪steps v 0, steps v 3⟫_ℝ * ⟪steps v 1, steps v 2⟫_ℝ := hq ▸ hB
  have h23 : ⟪steps v 2, steps v 3⟫_ℝ < 0 := by
    simpa only [Function.comp_apply, Equiv.refl_apply] using hpair₀.2.2
  have h13 : ⟪steps v 1, steps v 3⟫_ℝ < 0 := by
    simpa [Function.comp_apply, Equiv.swap_apply_def, Matrix.cons_val] using hpair₁.2.2
  have h03 : ⟪steps v 0, steps v 3⟫_ℝ < 0 := by
    simpa [Function.comp_apply, Equiv.swap_apply_def, Matrix.cons_val] using hpair₂.2.2
  have h01 := neg_left_of_mul_pos_of_neg_right hA h23
  have h02 := neg_left_of_mul_pos_of_neg_right hB h13
  have h12 := neg_right_of_mul_pos_of_neg_left hC h03
  have hneg : ∀ i j, i ≠ j → ⟪steps v i, steps v j⟫_ℝ < 0 := by
    apply on_distinct_faces
    · intro i j hji
      simpa only [real_inner_comm (steps v j) (steps v i)] using hji
    · exact h01
    · exact h02
    · exact h03
    · exact h12
    · exact h13
    · exact h23
  let S := Outward.shapeOfPairings (steps v) hbal hneg hp hq
  have hS : ∀ i, S.areaVector i = steps v i := fun _ => rfl
  have hSD := determinant_eq_weight v S hS
  have hweight₀ : ⟪steps v 0, steps v 1⟫_ℝ * ⟪steps v 2, steps v 3⟫_ℝ =
      S.weightProduct := by
    rw [show ⟪steps v 0, steps v 1⟫_ℝ = -S.weight 0 * S.weight 1 by
      rw [← hS 0, ← hS 1, S.off_diagonal 0 1 (by decide)]]
    rw [show ⟪steps v 2, steps v 3⟫_ℝ = -S.weight 2 * S.weight 3 by
      rw [← hS 2, ← hS 3, S.off_diagonal 2 3 (by decide)]]
    simp [StrictTieShape.weightProduct, Fin.prod_univ_four]
    ring
  have hweight₁ : ⟪steps v 0, steps v 2⟫_ℝ * ⟪steps v 1, steps v 3⟫_ℝ =
      S.weightProduct := hp.symm.trans hweight₀
  have hweight₂ : ⟪steps v 0, steps v 3⟫_ℝ * ⟪steps v 1, steps v 2⟫_ℝ =
      S.weightProduct := hq.symm.trans hweight₁
  have hnum : numerator (cumulativeOrdersOfSteps (steps v) 0) = -2 * S.weightProduct := by
    rw [numerator_zero_formula hbal, hweight₀, hweight₁, hweight₂]
    ring
  obtain ⟨O, hO⟩ := hb 0
  obtain ⟨ho, wo, _, _, hmo⟩ := hO
  have hcenter : wo 1 • steps v 0 + wo 2 • (steps v 0 + steps v 1) +
      wo 3 • (-steps v 2) = O := by
    simpa [steps, cumulativeOrdersOfSteps, cumulativeOrders, Fin.sum_univ_four] using hmo
  have hO0 : ‖O‖ = r := by
    have h := ho 0
    simpa [steps, cumulativeOrdersOfSteps, cumulativeOrders] using h
  have hX : ‖steps v 0 - O‖ = r := by
    have h := ho 1
    simpa [steps, cumulativeOrdersOfSteps, cumulativeOrders] using h
  have hZ : ‖steps v 0 + steps v 1 - O‖ = r := by
    have h := ho 2
    simpa [steps, cumulativeOrdersOfSteps, cumulativeOrders] using h
  have hY : ‖-steps v 2 - O‖ = r := by
    have h := ho 3
    simpa [steps, cumulativeOrdersOfSteps, cumulativeOrders] using h
  have hCrelle := AreaNormals.CrelleRelation.physical_row v (Equiv.refl Face) O
    (wo 1) (wo 2) (wo 3) r hcenter.symm hO0 hX hZ hY
  have hprod := return_length_product v (Equiv.refl Face)
  simp only [steps] at hprod
  rw [hprod] at hCrelle
  have hsigned : signedCrelleNumerator v (Equiv.refl Face) =
      numerator (cumulativeOrdersOfSteps (steps v) 0) := by
    simp only [signedCrelleNumerator, numerator, cumulativeOrdersOfSteps,
      cumulativeOrders, Equiv.refl_apply, Matrix.cons_val, zero_sub, norm_neg, norm_sub_rev]
  change CrelleEquation (faceAreaProduct v) ((9 * volume v ^ 2 / 2) ^ 2) r
    (signedCrelleNumerator v (Equiv.refl Face)) at hCrelle
  rw [hsigned, hnum] at hCrelle
  have hrad (k : Fin 3) : (certificate v k).radius = r :=
    (certificate v k).minimum.unique (hr k)
  have hcum : rawMaximum v = r := by
    simp only [rawMaximum, hrad 0, hrad 1, hrad 2, max_self]
  exact ⟨S, hS, hSD, by simpa only [hcum] using hCrelle⟩

end HearingTetrahedra.HeatPairs
