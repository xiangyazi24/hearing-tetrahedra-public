import HearingTetrahedra.LowContactGerm.WallReading

/-!
# Reading the two profiles of complementary pairs

The numerator at the nearest wall determines the bisector constant of the
opposite pair, or the sum of the two constants when both walls are nearest.
The value of the circle mean at the origin gives the product of the two
factors there, and so the remaining constant.
-/

noncomputable section

namespace HearingTetrahedra.LowContactGerm

open HearingTetrahedra.HeatPairs (wedgeKernel)
open TetraGram CumulativeOrders ContactTypes LowContact Filter Set
open scoped RealInnerProductSpace Topology Real

/-- A wall profile is not constant. -/
theorem realProfile_not_const {T : Template} (hT : T.Admissible) (C : ℝ) :
    ¬ ∀ᶠ t : ℝ in 𝓝 0, T.realProfile t = C := by
  intro h
  have h' : ∀ᶠ t : ℝ in 𝓝 0, (0 : ℝ) - ∑ _i : Unit, 1 * T.realProfile t =
      1 * (-C - ∑ i : Empty, (0 : ℝ) * (Empty.elim i : Template).realProfile t) := by
    filter_upwards [h] with t ht
    simp [ht]
  have e := mixture_complex (S := fun _ : Unit => T) (S' := fun i : Empty => Empty.elim i)
    (fun _ => hT) (fun i => i.elim) h'
  obtain ⟨j, -⟩ := template_occurs (fun _ => one_pos) (fun _ => hT) (fun i => i.elim) e ()
    (fun _ => le_rfl) (fun i => i.elim) (fun _ _ _ => le_rfl) (fun i => i.elim)
  exact j.elim

/-- The constant and the scale of an affine function of a wall profile. -/
theorem affine_profile_unique {T : Template} (hT : T.Admissible) {a b C C' : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 0, C - a * T.realProfile t = C' - b * T.realProfile t) :
    a = b ∧ C = C' := by
  have hab : a = b := by
    by_contra hne
    refine realProfile_not_const hT ((C - C') / (a - b)) ?_
    filter_upwards [h] with t ht
    rw [eq_div_iff (sub_ne_zero.mpr hne)]
    linarith
  refine ⟨hab, ?_⟩
  have := h.self_of_nhds
  rw [hab] at this
  linarith

variable {v w : Face → Point}

/-- The circle mean at the origin is the product of the two factors. -/
theorem pairMean_zero (v : Face → Point) (σ : Equiv.Perm Face) : pairMean v σ 0 =
    (pairGamma v σ 0 - wedgeKernel (pairNu v σ 0) 0) *
      (pairGamma v σ 1 - wedgeKernel (pairNu v σ 1) 0) := by
  unfold pairMean
  simp only [zero_mul]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
  rfl

open Classical in
/-- The numerator when only the first wall is nearest, and when both walls are nearest. -/
private theorem pairNumerator_cases (hv : AffineIndependent ℝ v) {σ : Equiv.Perm Face}
    (P : PairChart v σ) (t : ℝ) : pairNumerator (pairNu v σ) (pairGamma v σ)
      (pairWall (steps v (σ 0)) (steps v (σ 1))) (skewAngle v σ) t =
    (1 + pairWall (steps v (σ 0)) (steps v (σ 1)) ^ 2) *
      ((if pairNu v σ 0 = pairNu v σ 1 then pairGamma v σ 0 else 0) + pairGamma v σ 1 -
        (if pairNu v σ 0 = pairNu v σ 1 then 2 else 1) *
          (keyTemplate (pairWallKey v σ)).realProfile t) := by
  have hiff : wedgePole (pairNu v σ 1) = pairWall (steps v (σ 0)) (steps v (σ 1)) ↔
      pairNu v σ 0 = pairNu v σ 1 := by
    rw [← pairPole_zero hv]
    exact ⟨fun h => pole_injective (pairNu_mem hv P 0).1 (pairNu_mem hv P 0).2
      (pairNu_mem hv P 1).1 (pairNu_mem hv P 1).2 h.symm, fun h => by rw [h]⟩
  have hz := pairPole_zero hv σ
  rw [pairNumerator_eq hv P, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [← Finset.sum_subtype (Finset.univ.filter fun j : Fin 2 =>
      wedgePole (pairNu v σ j) = pairWall (steps v (σ 0)) (steps v (σ 1))) (by simp)
    (fun j => (1 + pairWall (steps v (σ 0)) (steps v (σ 1)) ^ 2) / 2 *
        (pairGamma v σ (1 - j) - (keyTemplate (pairWallKey v σ)).realProfile t) +
      (1 + pairWall (steps v (σ 0)) (steps v (σ 1)) ^ 2) / 2 *
        (pairGamma v σ (1 - j) - (keyTemplate (pairWallKey v σ)).realProfile t)),
    Finset.sum_filter, Fin.sum_univ_two, if_pos hz]
  simp only [hiff]
  split_ifs
  · rw [sub_self, sub_zero]
    ring
  · rw [sub_zero]
    ring

/-- **The radius and the germ determine the unordered pair of profiles.** -/
theorem profileKey_unique (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    {σ τ : Equiv.Perm Face} (P : PairChart.Nearest v σ) (Q : PairChart.Nearest w τ) {R : ℝ}
    (hR : 0 < R) {c : ℕ → ℝ} (h : MeanGerm R c (pairMean v σ)) (h' : MeanGerm R c (pairMean w τ)) :
    profileKey v σ = profileKey w τ := by
  classical
  have hK := wallVisible_unique hR (pair_wallVisible hv P h) (pair_wallVisible hw Q h')
  have hT := pairTemplate_admissible hv P
  have hd : pairWall (steps v (σ 0)) (steps v (σ 1)) = pairWall (steps w (τ 0)) (steps w (τ 1)) :=
    congrArg WallKey.distance hK
  have n1 : pairNu v σ 1 = pairNu w τ 1 := congrArg WallKey.nu hK
  have n0 : pairNu v σ 0 = pairNu w τ 0 :=
    pole_injective (pairNu_mem hv P.1 0).1 (pairNu_mem hv P.1 0).2 (pairNu_mem hw Q.1 0).1
      (pairNu_mem hw Q.1 0).2 (by rw [pairPole_zero hv, pairPole_zero hw, hd])
  obtain ⟨-, μ, hμ, hm, hE⟩ :=
    wallGerm_unique hR (pairChart_hasWallGerm hv P h) (pairChart_hasWallGerm hw Q h')
  rw [pairMean_zero, pairMean_zero, ← n0, ← n1] at hm
  simp only [pairNumerator_cases hv P.1, pairNumerator_cases hw Q.1] at hE
  simp only [← hd, ← hK, ← n0, ← n1] at hE
  have hs : (1 + pairWall (steps v (σ 0)) (steps v (σ 1)) ^ 2) ≠ 0 := by positivity
  have aff := affine_profile_unique hT (C := (if pairNu v σ 0 = pairNu v σ 1 then
      pairGamma v σ 0 else 0) + pairGamma v σ 1) (a := if pairNu v σ 0 = pairNu v σ 1 then 2 else 1)
    (C' := μ * ((if pairNu v σ 0 = pairNu v σ 1 then pairGamma w τ 0 else 0) + pairGamma w τ 1))
    (b := μ * if pairNu v σ 0 = pairNu v σ 1 then 2 else 1) (by
      filter_upwards [hE] with t ht
      apply mul_left_cancel₀ hs
      rw [ht]
      ring)
  obtain ⟨a1, a2⟩ := aff
  have hμ1 : μ = 1 := by
    split_ifs at a1 <;> linarith
  rw [hμ1, one_mul] at a2 hm
  have neg (j : Fin 2) : 0 < pairGamma v σ j - wedgeKernel (pairNu v σ j) 0 := by
    have m := pairNu_mem hv P.1 j
    have := wedgeKernel_neg_of_abs_lt (y := 0) m.1 m.2 (by rw [abs_zero]; exact pole_pos m.1 m.2)
    linarith [pairGamma_pos hv P.1 j]
  change s((pairNu v σ 0, pairGamma v σ 0), (pairNu v σ 1, pairGamma v σ 1)) =
    s((pairNu w τ 0, pairGamma w τ 0), (pairNu w τ 1, pairGamma w τ 1))
  rw [← n0, ← n1]
  by_cases ht : pairNu v σ 0 = pairNu v σ 1
  · rw [if_pos ht, if_pos ht] at a2
    rw [← ht] at hm ⊢
    have hz : (pairGamma v σ 0 - pairGamma w τ 0) * (pairGamma v σ 0 - pairGamma w τ 1) = 0 := by
      linear_combination (pairGamma v σ 0 - wedgeKernel (pairNu v σ 0) 0) * a2 - hm
    rcases mul_eq_zero.mp hz with e | e
    · rw [sub_eq_zero.mp e, show pairGamma v σ 1 = pairGamma w τ 1 by linarith]
    · rw [sub_eq_zero.mp e, show pairGamma v σ 1 = pairGamma w τ 0 by linarith]
      exact Sym2.eq_swap
  · rw [if_neg ht, if_neg ht, zero_add, zero_add] at a2
    rw [← a2] at hm ⊢
    have := mul_right_cancel₀ (neg 1).ne' hm
    rw [sub_left_inj.mp this]

/-- **The profile reader.** The coefficient formula for complementary pairs gives one reader of
the unordered pair of profiles. -/
theorem profileGermReading_of_formula (hP : PairMeanFormula) : LowContact.ProfileGermReading := by
  classical
  let Q (R : ℝ) (c : ℕ → ℝ) (K : Sym2 (ℝ × ℝ)) : Prop :=
    ∃ (w : Face → Point) (τ : Equiv.Perm Face), AffineIndependent ℝ w ∧ PairChart.Nearest w τ ∧
      MeanGerm R c (pairMean w τ) ∧ profileKey w τ = K
  refine ⟨fun R c => if h : ∃ K, Q R c K then h.choose else s((0, 0), (0, 0)),
    fun v c σ hv h4 hc P => ?_⟩
  obtain ⟨σ', N, e⟩ := exists_nearest_pair P
  have g := hP v c σ' hv h4 hc N.1
  have hex : ∃ K, Q (Rigidity.cumulativeRadius v) c K := ⟨_, v, σ', hv, N, g, rfl⟩
  refine (dif_pos hex).trans ?_
  obtain ⟨w, τ, hw, M, g', e'⟩ := hex.choose_spec
  rw [← e', ← e]
  exact profileKey_unique hw hv M N (radius_pos_of_pair hv P) g' g

end HearingTetrahedra.LowContactGerm
