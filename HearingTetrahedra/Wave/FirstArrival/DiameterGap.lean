import HearingTetrahedra.Rigidity.Statements
import HearingTetrahedra.FirstActive.NonDiametral
import HearingTetrahedra.CumulativeOrders.BallsArea

/-! # From the support signature to a strict diameter gap

A maximizing cumulative row whose support has at least three points
cannot be diametral: at equality the enclosing center is the midpoint
of the two endpoints, and affine independence identifies the optimal weights with the two endpoint weights. Signed permutations of
the rows and positive rescaling to the gradient units preserve the
strict gap. This supplies the nondiametral input for the strict types
and the triangle type, but does not classify their billiard minimizers.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace BigOperators

namespace HearingTetrahedra.Wave.ForbiddenArc

open TetraGram FourFacePaths CumulativeOrders
open ContactTypes FirstActive
open InnerProductGeometry WithLp

private theorem half_pair_le {p : Face → Point} (g : Row p) (i j : Face) :
    ‖p i - p j‖ / 2 ≤ g.radius := by
  let c := mean p g.weight
  have H := (norm_sub_le (p i - c) (p j - c)).trans (add_le_add (g.encloses i) (g.encloses j))
  have he : (p i - c) - (p j - c) = p i - p j := by abel
  rw [he] at H
  linarith only [H]

private theorem diametral_weights_support {p : Face → Point} (hp : AffineIndependent ℝ p)
    (g : Row p) {i j : Face} (hij : i ≠ j) (hd : ‖p i - p j‖ / 2 = g.radius) :
    posCount g ≤ 2 := by
  classical
  let c := mean p g.weight
  let x := p i - c
  let y := p j - c
  have hx : ‖x‖ ≤ g.radius := g.encloses i
  have hy : ‖y‖ ≤ g.radius := g.encloses j
  have hxy : x - y = p i - p j := by dsimp [x,y]; abel
  have hd' : ‖x-y‖ = 2*g.radius := by rw [hxy]; linarith only [hd]
  have hxs := pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hys := pow_le_pow_left₀ (norm_nonneg y) hy 2
  have hzero : x+y = 0 := by
    apply norm_eq_zero.mp
    have hpar := norm_add_sq_real x y
    have hpar' := norm_sub_sq_real x y
    rw [hd'] at hpar'
    by_contra hn
    have hp' : 0 < ‖x+y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    nlinarith only [hpar,hpar',hxs,hys,sq_pos_of_pos hp']
  have hyx : y = -x := eq_neg_of_add_eq_zero_right hzero
  have hnorm : ‖y‖ = ‖x‖ := by rw [hyx,norm_neg]
  have hi_norm : ‖p i - c‖ = g.radius := by
    change ‖x‖ = g.radius
    have hle := norm_sub_le x y
    rw [hd',hnorm] at hle
    linarith only [hle,hx]
  have hj_norm : ‖p j - c‖ = g.radius := hnorm.trans hi_norm
  have hc : (1/2 : ℝ) • p i + (1/2 : ℝ) • p j = c := by
    change (p i - c) + (p j - c) = 0 at hzero
    calc
      _ = (1/2 : ℝ) • ((p i-c)+(p j-c)) + c := by module
      _ = c := by rw [hzero, smul_zero, zero_add]
  let w (k : Face) : ℝ := (if k = i then 1/2 else 0) + (if k = j then 1/2 else 0)
  have hn (k : Face) : 0 ≤ w k := by
    unfold w
    split_ifs <;> norm_num
  have hs : ∑ k, w k = 1 := by
    norm_num [w, Finset.sum_add_distrib]
  have hm : mean p w = c := by
    have H (k : Face) :
        w k • p k = (if k=i then (1/2 : ℝ) • p k else 0) +
                     (if k=j then (1/2 : ℝ) • p k else 0) := by
      unfold w
      rw [add_smul]
      by_cases hi : k=i <;> by_cases hj : k=j <;> simp [hi,hj]
    simpa [mean,H,Finset.sum_add_distrib] using hc
  let g₀ : Row p := {
    weight := w
    simplex := ⟨hn,hs⟩
    radius := g.radius
    encloses := fun k => by rw [hm]; exact g.encloses k
    touches := fun k hk => by
      change 0 < w k at hk
      rw [hm]
      by_cases hi : k=i
      · simpa [hi] using hi_norm
      · by_cases hj : k=j
        · simpa [hj] using hj_norm
        · simp [w,hi,hj] at hk }
  have hw : g.weight = w := g.weight_eq hp g₀
  have hsub : posSet g ⊆ ({i,j} : Finset Face) := by
    intro k hk
    by_contra hb
    have hi : k ≠ i := fun h => hb (by simp [h])
    have hj : k ≠ j := fun h => hb (by simp [h])
    simp [posSet,hw,w,hi,hj] at hk
  exact (Finset.card_le_card hsub).trans (by simp [hij])

/-- A maximal attained certificate with three or more positive weights puts
every pair of all rows strictly below that common maximum radius. -/
theorem strict_radius_of_winner_support {P : Fin 3 → Face → Point}
    (g : ∀ k, Row (P k)) (hi : ∀ k, AffineIndependent ℝ (P k))
    (hw : ∀ k ∈ winSet P g, 3 ≤ posCount (g k)) : RadiusStrict P := by
  refine ⟨fun k => (g k).radius,fun k => (g k).minimum,?_⟩
  intro k i j hij
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun k => (g k).radius) Finset.univ_nonempty
  have hmax (a : Fin 3) : (g a).radius ≤ (g l).radius := hl a (Finset.mem_univ a)
  refine ⟨l,?_⟩
  have hp := half_pair_le (g k) i j
  rcases lt_or_eq_of_le (hp.trans (hmax k)) with H | H
  · exact H
  · have hback : (g l).radius ≤ (g k).radius := H ▸ hp
    have hr : (g k).radius = (g l).radius := le_antisymm (hmax k) hback
    have hm : k ∈ winSet P g := mem_winSet.mpr fun a => (hmax a).trans hr.ge
    have H' : ‖P k i-P k j‖/2 = (g k).radius := H.trans hr.symm
    have hb := diametral_weights_support (hi k) (g k) hij H'
    have hthree := hw k hm
    omega

/-- Transfer the intrinsic counts to any relabeling, then from area-vector
units to barycentric-gradient units. -/
theorem nonDiametral_of_signature {v : Face → Point} (hv : AffineIndependent ℝ v)
    {t m n : ℕ} (hs : Sig (points v) (certificate v) t m n) (ht : 3 ≤ t) :
    NonDiametral v := by
  classical
  intro σ
  let P := cumulativeOrdersOfSteps (steps v ∘ σ)
  let g : ∀ k, Row (P k) := fun k => Classical.choice (row_exists (P k))
  obtain ⟨π, H⟩ := chart_fields v hv σ g
  have rad (k : Fin 3) : (g k).radius = (certificate v (π k)).radius := (H k).choose_spec.1
  have hcounts (k : Fin 3) (hk : k ∈ winSet P g) : 3 ≤ posCount (g k) := by
    have hw : π k ∈ winSet (points v) (certificate v) := by
      apply mem_winSet.mpr
      intro l
      have ha := (mem_winSet.mp hk) (π.symm l)
      rwa [rad,rad,π.apply_symm_apply] at ha
    obtain ⟨τ,_,he,_⟩ := H k
    have heq : (posSet (g k)).map τ.toEmbedding = posSet (certificate v (π k)) := by
      ext i
      rw [Finset.mem_map]
      constructor
      · rintro ⟨j,hj,rfl⟩
        simpa [posSet,he] using hj
      · intro hi
        refine ⟨τ.symm i, ?_, τ.apply_symm_apply i⟩
        simpa [posSet,he] using hi
    have hcard : posCount (g k) = posCount (certificate v (π k)) := by
      unfold posCount
      rw [← heq,Finset.card_map]
    rw [hcard,hs.1 _ hw]
    exact ht
  have hd := strict_radius_of_winner_support g (chart_indep_rows v hv σ) hcounts
  let u : ℝ := (3 * volume v)⁻¹
  have hu : 0 < u := inv_pos.mpr (mul_pos (by norm_num) (volume_pos v hv))
  have e (i : Face) : toLp 2 (outwardGradient v (σ i)) = u • (steps v ∘ σ) i := by
    rw [outwardGradient_eq_outwardArea v hv,toLp_smul]
    rfl
  have ep : cumulativeOrdersOfSteps (fun i => toLp 2 (outwardGradient v (σ i))) =
      fun k j => u • P k j := by
    rw [funext e]
    funext k j
    fin_cases k <;> fin_cases j <;>
      simp [P,cumulativeOrdersOfSteps,cumulativeOrders,smul_add,smul_neg]
  rw [ep]
  exact hd.smul_pos hu

/-- The three types `interior 0`, `interior 1` and `interior 2` have this geometry. -/
theorem strict_label_nonDiametral {v : Face → Point} (hv : AffineIndependent ℝ v)
    (k : Fin 3) (hs : (SupportLabel.interior k).Holds v) : NonDiametral v :=
  nonDiametral_of_signature hv ((SupportLabel.interior k).signature v hv hs)
    (by fin_cases k <;> decide)

/-- The type `triangle true` also has strict radius separation. -/
theorem triangle_label_nonDiametral {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hs : (SupportLabel.triangle true).Holds v) : NonDiametral v :=
  nonDiametral_of_signature hv ((SupportLabel.triangle true).signature v hv hs) (by decide)

end HearingTetrahedra.Wave.ForbiddenArc
