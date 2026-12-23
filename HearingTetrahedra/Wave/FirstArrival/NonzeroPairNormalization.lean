import HearingTetrahedra.Wave.FirstArrival.NonzeroPairRadius

/-! # The physical comparison domain supplies the normalized P chart -/

noncomputable section

open HearingTetrahedra.FourFacePaths HearingTetrahedra.TetraGram
open HearingTetrahedra.CumulativeOrders HearingTetrahedra.ContactTypes
open HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open InnerProductGeometry WithLp Matrix
open scoped BigOperators Pointwise RealInnerProductSpace

namespace HearingTetrahedra.Wave.FirstArrival.NonzeroPairTransport

private def n2 (w : Face → Point) (i : Face) : ℝ := ‖grad w i‖^2
private def dot (w : Face → Point) (i j : Face) : ℝ := ⟪grad w i, grad w j⟫
private def mix (w : Face → Point) (σ : Equiv.Perm Face) : ℝ :=
  dot w (σ 0) (σ 2) + n2 w (σ 0)*n2 w (σ 2)

private theorem n2_pos (w : Face → Point) (hw : AffineIndependent ℝ w) (i : Face) :
    0 < n2 w i := by
  have hz : grad w i ≠ 0 := by
    obtain ⟨j, hj⟩ := exists_ne i
    have he := bary_sub w i (w i) (w j)
    rw [bary_vertex w hw, bary_vertex w hw, if_pos rfl, if_neg hj.symm, sub_zero] at he
    intro h
    rw [h, inner_zero_left] at he
    exact one_ne_zero he
  exact pow_pos (norm_pos_iff.mpr hz) 2

private theorem balance (w : Face → Point) (σ : Equiv.Perm Face) :
    grad w (σ 0)+grad w (σ 1)+grad w (σ 2)+grad w (σ 3)=0 := by
  have he := (Equiv.sum_comp σ (grad w)).trans (grad_sum w)
  simpa only [Fin.sum_univ_four, Function.comp_apply] using he

private theorem normalizedDots (w : Face → Point) (σ : Equiv.Perm Face)
    (hab : dot w (σ 0) (σ 1) = 0) (hcd : dot w (σ 2) (σ 3) = 0)
    (hu : ‖grad w (σ 0)+grad w (σ 1)‖^2 = 1) :
    n2 w (σ 1) = 1 - n2 w (σ 0) ∧ n2 w (σ 3) = 1 - n2 w (σ 2) ∧
    dot w (σ 0) (σ 3) = - n2 w (σ 0) - dot w (σ 0) (σ 2) ∧
    dot w (σ 1) (σ 2) = - n2 w (σ 2) - dot w (σ 0) (σ 2) ∧
    dot w (σ 1) (σ 3) = - n2 w (σ 1) + n2 w (σ 2) + dot w (σ 0) (σ 2) := by
  let a := grad w (σ 0)
  let b := grad w (σ 1)
  let c := grad w (σ 2)
  let d := grad w (σ 3)
  have hs : a+b+c+d=0 := balance w σ
  have he : c+d=-(a+b) := by
    apply eq_neg_of_add_eq_zero_left
    rwa [show (c+d)+(a+b)=a+b+c+d by abel]
  change ⟪a,b⟫ = 0 at hab
  change ⟪c,d⟫ = 0 at hcd
  change ‖a+b‖^2=1 at hu
  have hcu : ‖c+d‖^2=1 := by rw [he, norm_neg, hu]
  rw [norm_add_sq_real, hab] at hu
  rw [norm_add_sq_real, hcd] at hcu
  have ha := congrArg (fun p : Point => ⟪a,p⟫) he
  have hc := congrArg (fun p : Point => ⟪p,c⟫) he
  have hb := congrArg (fun p : Point => ⟪b,p⟫) he
  simp only [inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq, hab] at ha
  simp only [inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq,
    real_inner_comm c d, hcd] at hc
  simp only [inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq,
    real_inner_comm a b, hab] at hb
  change ‖b‖^2=1-‖a‖^2 ∧ ‖d‖^2=1-‖c‖^2 ∧
    ⟪a,d⟫ = -‖a‖^2-⟪a,c⟫ ∧ ⟪b,c⟫ = -‖c‖^2-⟪a,c⟫ ∧
    ⟪b,d⟫ = -‖b‖^2+‖c‖^2+⟪a,c⟫
  exact ⟨by linarith only [hu], by linarith only [hcu], by linarith only [ha],
    by linarith only [hc], by linarith only [hb,hc]⟩

private theorem outwardLength (w : Face → Point) (i : Face) :
    SkewLines.length (outwardGradient w i) = ‖grad w i‖ := by
  unfold outwardGradient
  rw [SkewLines.length_eq_norm, toLp_ofLp, norm_neg]

private theorem outwardDot (w : Face → Point) (i j : Face) :
    outwardGradient w i ⬝ᵥ outwardGradient w j = dot w i j := by
  simp only [outwardGradient, dot, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    ofLp_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  exact dotProduct_comm _ _

private theorem determinant_identity (w : Face → Point) (hw : AffineIndependent ℝ w)
    (σ : Equiv.Perm Face)
    (hab : dot w (σ 0) (σ 1) = 0) (hcd : dot w (σ 2) (σ 3) = 0)
    (hu : ‖grad w (σ 0)+grad w (σ 1)‖^2 = 1) :
    n2 w (σ 0)*n2 w (σ 2)*n2 w (σ 1)*n2 w (σ 3) - mix w σ ^ 2 =
    normalizedKeyScale w ^ 2 * (n2 w (σ 0)*n2 w (σ 2)*n2 w (σ 1)*n2 w (σ 3)) := by
  let a := outwardGradient w (σ 0)
  let b := outwardGradient w (σ 1)
  let c := outwardGradient w (σ 2)
  have hab' : a ⬝ᵥ b = 0 := (outwardDot w (σ 0) (σ 1)).trans hab
  have he := detSq_of_right (c := c) hab'
  change (a ⬝ᵥ (b ⨯₃ c))^2 =
    (a ⬝ᵥ a)*(b ⬝ᵥ b)*(c ⬝ᵥ c) - (b ⬝ᵥ b)*(a ⬝ᵥ c)^2 -
      (a ⬝ᵥ a)*(b ⬝ᵥ c)^2 at he
  obtain ⟨hx,hy,_,hbc,_⟩ := normalizedDots w σ hab hcd hu
  have hGram : (a ⬝ᵥ (b ⨯₃ c))^2 =
      n2 w (σ 0)*n2 w (σ 2)*n2 w (σ 1)*n2 w (σ 3) - mix w σ ^ 2 := by
    rw [he]
    have hself (i : Face) : dot w i i = n2 w i := real_inner_self_eq_norm_sq _
    simp only [a,b,c,outwardDot,hself]
    rw [hbc, hx, hy]
    unfold mix
    ring
  have hscale := heatScale_eq_gradient_ratio w hw σ
  rw [← normalizedKeyScale_eq_heatScale] at hscale
  have hp : (∏ i, SkewLines.length (outwardGradient w i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [outwardLength]
    exact fun hi => (n2_pos w hw i).ne' (by simp [n2, hi])
  have hr : |a ⬝ᵥ (b ⨯₃ c)| = normalizedKeyScale w * (∏ i, SkewLines.length (outwardGradient w i)) :=
    (div_eq_iff hp).mp hscale
  have hsq := congrArg (fun x : ℝ => x^2) hr
  rw [sq_abs, hGram, mul_pow] at hsq
  have hprod : (∏ i, SkewLines.length (outwardGradient w i)) ^ 2 =
      n2 w (σ 0)*n2 w (σ 2)*n2 w (σ 1)*n2 w (σ 3) := by
    rw [← Equiv.prod_comp σ (fun i => SkewLines.length (outwardGradient w i))]
    simp only [Fin.prod_univ_four, outwardLength, n2]
    ring
  rwa [hprod] at hsq

private theorem scalarBounds (w : Face → Point) (hw : AffineIndependent ℝ w)
    (σ : Equiv.Perm Face)
    (hab : dot w (σ 0) (σ 1) = 0) (hcd : dot w (σ 2) (σ 3) = 0)
    (hu : ‖grad w (σ 0)+grad w (σ 1)‖^2 = 1)
    (hc : normalizedKeyScale w ^ 2 ≤ 1/2) :
    let P := n2 w (σ 0)*n2 w (σ 2)*n2 w (σ 1)*n2 w (σ 3)
    mix w σ ^ 2 < P ∧ (1/2 : ℝ)*P ≤ mix w σ ^ 2 ∧ mix w σ ≠ 0 := by
  dsimp only
  have hpos : 0 < n2 w (σ 0)*n2 w (σ 2)*n2 w (σ 1)*n2 w (σ 3) := by
    exact mul_pos (mul_pos (mul_pos (n2_pos w hw _) (n2_pos w hw _)) (n2_pos w hw _))
      (n2_pos w hw _)
  have hk : 0 < normalizedKeyScale w := by
    rw [normalizedKeyScale_eq_heatScale]
    exact heatScale_pos w hw
  have hid := determinant_identity w hw σ hab hcd hu
  have h₁ := mul_pos (pow_pos hk 2) hpos
  have h₂ := mul_le_mul_of_nonneg_right hc hpos.le
  have h₃ : (1/2 : ℝ)*(n2 w (σ 0)*n2 w (σ 2)*n2 w (σ 1)*n2 w (σ 3)) ≤ mix w σ ^ 2 :=
    by linarith only [hid,h₂]
  refine ⟨by linarith only [hid,h₁], h₃, ?_⟩
  intro e
  rw [e, zero_pow (by decide)] at h₃
  exact (not_le_of_gt (mul_pos (by norm_num) hpos)) h₃

private def swapBack : Equiv.Perm Face := Equiv.swap 2 3
private def swapBoth : Equiv.Perm Face := (Equiv.swap 0 1).trans (Equiv.swap 2 3)

private theorem swapBack_values :
    swapBack 0 = 0 ∧ swapBack 1 = 1 ∧ swapBack 2 = 3 ∧ swapBack 3 = 2 := by decide

private theorem swapBoth_values :
    swapBoth 0 = 1 ∧ swapBoth 1 = 0 ∧ swapBoth 2 = 3 ∧ swapBoth 3 = 2 := by decide

/-- Orient the transverse pairing and the two axial coordinates independently. -/
private theorem orient (w : Face → Point) (hw : AffineIndependent ℝ w) (σ : Equiv.Perm Face)
    (hab : dot w (σ 0) (σ 1) = 0) (hcd : dot w (σ 2) (σ 3) = 0)
    (hu : ‖grad w (σ 0)+grad w (σ 1)‖^2 = 1) (hc : normalizedKeyScale w ^ 2 ≤ 1/2) :
    ∃ τ : Equiv.Perm Face, dot w (τ 0) (τ 1) = 0 ∧ dot w (τ 2) (τ 3) = 0 ∧
      ‖grad w (τ 0)+grad w (τ 1)‖^2 = 1 ∧ 0 < mix w τ ∧
      1 ≤ n2 w (τ 0)+n2 w (τ 2) := by
  have hsym (i j : Face) : dot w i j = dot w j i := real_inner_comm _ _
  have hflip (ρ : Equiv.Perm Face)
      (ha : dot w (ρ 0) (ρ 1) = 0) (hb : dot w (ρ 2) (ρ 3) = 0)
      (hL : ‖grad w (ρ 0)+grad w (ρ 1)‖^2 = 1) :
      mix w (swapBack.trans ρ) = -mix w ρ := by
    obtain ⟨_,hy,had,_,_⟩ := normalizedDots w ρ ha hb hL
    obtain ⟨e0,_,e2,_⟩ := swapBack_values
    simp only [mix, Equiv.trans_apply, e0, e2]
    rw [hy,had]
    ring
  have hkeep (ρ : Equiv.Perm Face)
      (ha : dot w (ρ 0) (ρ 1) = 0) (hb : dot w (ρ 2) (ρ 3) = 0)
      (hL : ‖grad w (ρ 0)+grad w (ρ 1)‖^2 = 1) :
      mix w (swapBoth.trans ρ) = mix w ρ := by
    obtain ⟨hx,hy,_,_,hbd⟩ := normalizedDots w ρ ha hb hL
    obtain ⟨e0,_,e2,_⟩ := swapBoth_values
    simp only [mix, Equiv.trans_apply, e0, e2]
    rw [hbd,hx,hy]
    ring
  have hsign : ∃ ρ : Equiv.Perm Face, dot w (ρ 0) (ρ 1) = 0 ∧ dot w (ρ 2) (ρ 3) = 0 ∧
      ‖grad w (ρ 0)+grad w (ρ 1)‖^2=1 ∧ 0 < mix w ρ := by
    rcases lt_or_gt_of_ne (scalarBounds w hw σ hab hcd hu hc).2.2 with hn | hp
    · refine ⟨swapBack.trans σ, ?_, ?_, ?_, ?_⟩
      · obtain ⟨e0,e1,_,_⟩ := swapBack_values
        simpa only [Equiv.trans_apply, e0, e1] using hab
      · obtain ⟨_,_,e2,e3⟩ := swapBack_values
        simp only [Equiv.trans_apply, e2, e3]
        rw [hsym]; exact hcd
      · obtain ⟨e0,e1,_,_⟩ := swapBack_values
        simpa only [Equiv.trans_apply, e0, e1] using hu
      · rw [hflip σ hab hcd hu]; linarith only [hn]
    · exact ⟨σ,hab,hcd,hu,hp⟩
  obtain ⟨ρ,ha,hb,hL,hp⟩ := hsign
  by_cases hh : 1 ≤ n2 w (ρ 0)+n2 w (ρ 2)
  · exact ⟨ρ,ha,hb,hL,hp,hh⟩
  · have hd := normalizedDots w ρ ha hb hL
    refine ⟨swapBoth.trans ρ, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨e0,e1,_,_⟩ := swapBoth_values
      simp only [Equiv.trans_apply, e0, e1]
      rw [hsym]; exact ha
    · obtain ⟨_,_,e2,e3⟩ := swapBoth_values
      simp only [Equiv.trans_apply, e2, e3]
      rw [hsym]; exact hb
    · obtain ⟨e0,e1,_,_⟩ := swapBoth_values
      simp only [Equiv.trans_apply, e0, e1]
      rw [add_comm]; exact hL
    · rw [hkeep ρ ha hb hL]; exact hp
    · obtain ⟨e0,_,e2,_⟩ := swapBoth_values
      simp only [Equiv.trans_apply, e0, e2]
      rw [hd.1, hd.2.1]
      linarith only [lt_of_not_ge hh]

/-- Every tetrahedron of type `pair false` that satisfies the comparison condition has the normalized chart after a positive dilation. The face permutation is
carried by the output chart, not fixed in advance. -/
theorem nonzeroPairChartTransport (v : Face → Point) (hv : AffineIndependent ℝ v)
    (h : Pair v false) (hc : NonzeroPairComparisonDomain v) :
    ∃ s : ℝ, 0 < s ∧ Nonempty (NonzeroPairChart (s • v)) := by
  obtain ⟨σ,hab,hcd⟩ := rightPairs hv h
  let s := ‖grad v (σ 0)+grad v (σ 1)‖
  obtain ⟨hs,hu⟩ := normalizedPair v hv σ hab
  let w : Face → Point := s • v
  have hw : AffineIndependent ℝ w := affineIndependent_smul v hv hs
  have hp : 0 < normalizedKeyScale v := by
    rw [normalizedKeyScale_eq_heatScale]
    exact heatScale_pos v hv
  have hn : normalizedKeyScale w ^ 2 ≤ 1/2 := by
    change normalizedKeyScale (Rigidity.dilate s v)^2 ≤ 1/2
    rw [normalizedKeyScale_dilate hs]
    exact (pow_le_pow_left₀ (mul_nonneg hs.le hp.le)
      (mul_le_mul_of_nonneg_right (resultant_le_radius v hv σ) hp.le) 2).trans hc
  have ha : dot w (σ 0) (σ 1)=0 := by
    change ⟪grad (s • v) (σ 0), grad (s • v) (σ 1)⟫ = 0
    have hs' : 0 < s := hs
    rw [grad_smul v hv hs', grad_smul v hv hs', real_inner_smul_left, real_inner_smul_right,
      hab, mul_zero, mul_zero]
  have hb : dot w (σ 2) (σ 3)=0 := by
    change ⟪grad (s • v) (σ 2), grad (s • v) (σ 3)⟫ = 0
    have hs' : 0 < s := hs
    rw [grad_smul v hv hs', grad_smul v hv hs', real_inner_smul_left, real_inner_smul_right,
      hcd, mul_zero, mul_zero]
  obtain ⟨τ,hta,htb,htu,htp,htxy⟩ := orient w hw σ ha hb hu hn
  obtain ⟨hd,hc',_⟩ := scalarBounds w hw τ hta htb htu hn
  refine ⟨s,hs,⟨NonzeroPairChart.ofNormalizedPair hw τ hta htb htu (n2_pos w hw _)
    (n2_pos w hw _) (n2_pos w hw _) (n2_pos w hw _) htxy htp hd ?_⟩⟩
  change (1/2 : ℝ)*n2 w (τ 0)*n2 w (τ 2)*n2 w (τ 1)*n2 w (τ 3) ≤ mix w τ ^ 2
  simpa only [mul_assoc] using hc'

end HearingTetrahedra.Wave.FirstArrival.NonzeroPairTransport
