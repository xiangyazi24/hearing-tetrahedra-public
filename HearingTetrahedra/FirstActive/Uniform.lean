import HearingTetrahedra.FirstActive.Scale

/-!
# The uniform nondiametral first-active bound

After choosing a minimizing altitude label, the width sector gives an active doubled
perpendicular.  Otherwise the least altitude is normalized to one and the nonproduct/product
alternative applies.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram CumulativeOrders
open InnerProductGeometry WithLp
open scoped RealInnerProductSpace BigOperators

/-- Nondiametral tetrahedra have first active time at most twice the minimum
of their least altitude and least opposite-edge width. -/
theorem firstActive_le_two_mul_min_of_nonDiametral {v : Face → Point}
    (hv : AffineIndependent ℝ v) (h : NonDiametral v) :
    firstActive v ≤ ((2 * min (minAltitude v) (width v) : ℝ) : WithTop ℝ) := by
  obtain ⟨i, hi⟩ := exists_altitude_eq_minAltitude v
  let ρ := Equiv.swap 0 i
  let w : Face → Point := v ∘ ρ
  have hvw : AffineIndependent ℝ w := hv.comp_embedding ρ.toEmbedding
  have hnw : NonDiametral w := (nonDiametral_permute v hv ρ).mpr h
  have hzero : altitude w 0 = minAltitude w := by
    rw [altitude_permute v hv ρ, minAltitude_permute v hv ρ]
    simpa only [w, ρ, Equiv.swap_apply_left] using hi
  by_cases hs : Sector w
  · have hb := firstActive_le_two_mul_width_of_nonDiametral hvw hnw hs
    have hle : width w < minAltitude w := (Finset.lt_inf'_iff _).mpr (fun j _ => hs j)
    dsimp only [w] at hb hle
    have hle' : width v < minAltitude v := by
      simpa only [width_permute v hv ρ, minAltitude_permute v hv ρ] using hle
    rw [firstActive_permute v hv ρ, width_permute v hv ρ] at hb
    rw [min_eq_right hle'.le]
    exact hb
  · have hle : minAltitude w ≤ width w := by
      by_contra! hlt
      exact hs (fun j => hlt.trans_le (Finset.inf'_le _ (Finset.mem_univ j)))
    have hp : 0 < minAltitude w := by
      rw [← hzero, altitude]
      exact inv_pos.mpr (norm_pos_iff.mpr (grad_ne_zero hvw 0))
    let c : ℝ := (minAltitude w)⁻¹
    have hc : 0 < c := inv_pos.mpr hp
    let u : Face → Point := c • w
    have hu : AffineIndependent ℝ u := affineIndependent_smul w hvw hc
    have hnu : NonDiametral u := (nonDiametral_smul w hvw hc).mpr hnw
    have hone : altitude u 0 = 1 := by
      rw [altitude_smul w hvw hc, hzero, show c = (minAltitude w)⁻¹ from rfl,
      inv_mul_cancel₀ hp.ne']
    have hwu : 1 ≤ width u := by
      rw [width_smul w hvw hc]
      calc
        1 = c * minAltitude w := by
          rw [show c = (minAltitude w)⁻¹ from rfl, inv_mul_cancel₀ hp.ne']
        _ ≤ c * width w := mul_le_mul_of_nonneg_left hle hc.le
    have hb := firstActive_le_two_of_altitude_nonDiametral hu hnu hone hwu
    have hne : {t | FeasibleTriangle w t}.Nonempty := by
      have hpos := hnu.pos_slack (Equiv.refl Face)
      have hvar := exists_active_signedVariationOr_twoRightDots hu hone hwu
        (by simpa only [normalSlack, AltitudeOrders.normalSlack,
          altitudeNormals, altitudeBaseNormal, Equiv.refl_apply] using hpos)
      rcases hvar with ⟨i', j', k', hcv, hact⟩ | hTwo
      · obtain ⟨t, ht, _⟩ := exists_feasibleTriangle_lt_two_of_signedVariation
          hu hone hwu hcv hact
        dsimp only [u] at ht
        refine ⟨c⁻¹ • t, (feasibleTriangle_smul w hvw hc (c⁻¹ • t)).mp ?_⟩
        simpa only [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] using ht
      · obtain ⟨G⟩ := exists_productGeometry_of_nonDiametral hu hnu hone hwu hTwo
        obtain ⟨t, ht, _⟩ := ProductEndpoint.exists_product_triangle_eq_two G
        dsimp only [u] at ht
        refine ⟨c⁻¹ • t, (feasibleTriangle_smul w hvw hc (c⁻¹ • t)).mp ?_⟩
        simpa only [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] using ht
    rw [firstActive_smul w hvw hc hne] at hb
    obtain ⟨m, hm, he, _⟩ := exists_firstActive_minimizer hvw hne
    rw [he] at hb
    have hb' : ((c * trianglePerimeter m : ℝ) : WithTop ℝ) ≤ 2 := by
      simpa only [WithTop.coe_mul] using hb
    have hbreal : c * trianglePerimeter m ≤ 2 := WithTop.coe_le_coe.mp hb'
    have hreal : trianglePerimeter m ≤ 2 * minAltitude w := by
      apply (mul_le_mul_iff_of_pos_left hc).mp
      calc
        c * trianglePerimeter m ≤ 2 := hbreal
        _ = c * (2 * minAltitude w) := by
          dsimp only [c]
          field_simp [hp.ne']
    have hfinal : firstActive w ≤ ((2 * minAltitude w : ℝ) : WithTop ℝ) := by
      rw [he]
      exact WithTop.coe_le_coe.mpr hreal
    dsimp only [w] at hfinal hle
    have hle' : minAltitude v ≤ width v := by
      simpa only [width_permute v hv ρ, minAltitude_permute v hv ρ] using hle
    rw [firstActive_permute v hv ρ, minAltitude_permute v hv ρ] at hfinal
    rw [min_eq_left hle']
    exact hfinal

end HearingTetrahedra.FirstActive
