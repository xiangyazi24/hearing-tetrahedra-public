import HearingTetrahedra.LowContactGerm.SingletonGerm

/-!
# Reading the residue data at the nearest wall

The radius and the germ determine the distance of the first wall and the
numerator along it, up to one positive factor. The numerator is a constant
minus a positive mixture of wall profiles, and the first template of the
mixture is unique. This gives one reader for both two-contact geometries.
-/

noncomputable section

namespace HearingTetrahedra.LowContactGerm

open TetraGram CumulativeOrders ContactTypes LowContact Filter Set HeatPairs
open scoped RealInnerProductSpace Topology Real

/-- Analytic functions which agree at real arguments agree at complex arguments. -/
private theorem complex_of_real {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : ∀ᶠ t : ℝ in 𝓝 0, f t = g t) : ∀ᶠ z in 𝓝 (0 : ℂ), f z = g z := by
  refine (hf.frequently_eq_iff_eventually_eq hg).mp ?_
  have hcast : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  exact hcast.frequently (h.filter_mono nhdsWithin_le_nhds).frequently

/-- Proportional real mixtures of profiles give an identity of complex mixtures. -/
theorem mixture_complex {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ι → ℝ} {n : κ → ℝ}
    {S : ι → Template} {S' : κ → Template} {C C' μ : ℝ} (hS : ∀ i, (S i).Admissible)
    (hS' : ∀ i, (S' i).Admissible)
    (h : ∀ᶠ t : ℝ in 𝓝 0, C - ∑ i, m i * (S i).realProfile t =
      μ * (C' - ∑ i, n i * (S' i).realProfile t)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), (C : ℂ) - ∑ i, m i * (S i).profile t =
      (μ * C' : ℝ) - ∑ i, ((μ * n i : ℝ) : ℂ) * (S' i).profile t := by
  refine complex_of_real
    (f := fun t => (C : ℂ) - ∑ i, m i * (S i).profile t)
    (g := fun t => ((μ * C' : ℝ) : ℂ) - ∑ i, ((μ * n i : ℝ) : ℂ) * (S' i).profile t)
    (analyticAt_const.sub (Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (Template.profile_analyticAt_zero (hS i))))
    (analyticAt_const.sub (Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (Template.profile_analyticAt_zero (hS' i)))) ?_
  filter_upwards [h] with t ht
  simp only [Template.profile_ofReal]
  have h' := congrArg (fun x : ℝ => (x : ℂ)) ht
  push_cast at h' ⊢
  rw [h', mul_sub, Finset.mul_sum]
  simp only [mul_assoc]

/-- A wall key is visible in the germ: it is the first template of the numerator at the first
wall. -/
def WallVisible (R : ℝ) (c : ℕ → ℝ) (K : WallKey) : Prop :=
  0 ≤ K.offsetSq ∧ 0 ≤ K.slopeSq ∧
    ∃ (ι : Type) (_ : Fintype ι) (C m₀ : ℝ) (m : ι → ℝ) (S : ι → Template) (i₀ : ι),
      HasWallGerm R c K.distance m₀ (fun t => C - ∑ i, m i * (S i).realProfile t) ∧
      (∀ i, 0 < m i) ∧ (∀ i, (S i).Admissible) ∧ (∀ i, (S i₀).rank ≤ (S i).rank) ∧
      S i₀ = keyTemplate K

/-- The radius and the germ determine the visible wall key. -/
theorem wallVisible_unique {R : ℝ} (hR : 0 < R) {c : ℕ → ℝ} {K L : WallKey}
    (H : WallVisible R c K) (H' : WallVisible R c L) : K = L := by
  obtain ⟨k1, k2, ι, _, C, m₀, m, S, i₀, g, hm, hS, hi, e⟩ := H
  obtain ⟨l1, l2, κ, _, C', n₀, n, S', j₀, g', hn, hS', hj, e'⟩ := H'
  obtain ⟨hd, μ, hμ, -, h⟩ := wallGerm_unique hR g g'
  have key : keyTemplate K = keyTemplate L := by
    rw [← e, ← e']
    exact first_template_unique hm (fun i => mul_pos hμ (hn i)) hS hS'
      (mixture_complex hS hS' h) hi hj
  have h1 : √K.offsetSq = √L.offsetSq := congrArg Template.offset key
  have h2 : √K.slopeSq = √L.slopeSq := congrArg Template.scale key
  have h3 : K.nu = L.nu := congrArg Template.nu key
  exact WallKey.ext hd ((Real.sqrt_inj k1 l1).mp h1) ((Real.sqrt_inj k2 l2).mp h2) h3

variable {v : Face → Point}

private theorem radius_pos_of_raw (hv : AffineIndependent ℝ v) (h : 0 < rawMaximum v) :
    0 < Rigidity.cumulativeRadius v := by
  unfold Rigidity.cumulativeRadius
  exact div_pos h (mul_pos three_pos (volume_pos v hv))

/-- The normalized radius is positive for two complementary pairs. -/
theorem radius_pos_of_pair (hv : AffineIndependent ℝ v) {σ : Equiv.Perm Face}
    (P : LowContact.PairChart v σ) : 0 < Rigidity.cumulativeRadius v := by
  refine radius_pos_of_raw hv ?_
  have h := rawMaximum_of_pair hv σ P.first.le P.second.le
  have hne : steps v (σ 0) + steps v (σ 1) ≠ 0 := by
    intro h'
    have := P.first
    rw [eq_neg_of_add_eq_zero_left h', inner_neg_left] at this
    linarith [real_inner_self_nonneg (F := Point) (x := steps v (σ 1))]
  linarith [norm_pos_iff.mpr hne]

/-- The normalized radius is positive for a singleton diameter. -/
theorem radius_pos_of_singleton (hv : AffineIndependent ℝ v) {σ : Equiv.Perm Face}
    (P : SingletonChart v σ) : 0 < Rigidity.cumulativeRadius v := by
  refine radius_pos_of_raw hv ?_
  have h := rawMaximum_of_singleton hv σ fun i => (P i).le
  linarith [norm_pos_iff.mpr (steps_ne_zero hv (σ 0))]

/-! ### Two complementary pairs -/

/-- The reciprocal openings of the two pairs. -/
def pairNu (v : Face → Point) (σ : Equiv.Perm Face) : Fin 2 → ℝ :=
  ![reciprocalOpening (steps v (σ 0)) (steps v (σ 1)),
    reciprocalOpening (steps v (σ 2)) (steps v (σ 3))]

/-- The bisector constants of the two pairs. -/
def pairGamma (v : Face → Point) (σ : Equiv.Perm Face) : Fin 2 → ℝ :=
  ![bisectorConstant (steps v (σ 0)) (steps v (σ 1)),
    bisectorConstant (steps v (σ 2)) (steps v (σ 3))]

theorem pairMean_eq (v : Face → Point) (σ : Equiv.Perm Face) :
    pairMean v σ = circleMean (pairProduct (pairNu v σ) (pairGamma v σ) (skewAngle v σ)) := by
  funext w
  unfold pairMean circleMean
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  unfold pairProduct
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, wallFactor_ofReal, wallFactor_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

theorem pairNu_mem (hv : AffineIndependent ℝ v) {σ : Equiv.Perm Face} (P : LowContact.PairChart v σ)
    (j : Fin 2) : 1 < pairNu v σ j ∧ pairNu v σ j < 2 := by
  have m := (steps_angle_mem hv (σ.injective.ne (by decide : (0 : Face) ≠ 1))).1
  have n := (steps_angle_mem hv (σ.injective.ne (by decide : (2 : Face) ≠ 3))).1
  fin_cases j
  · exact opening_mem P.first m
  · exact opening_mem P.second n

theorem pairGamma_pos (hv : AffineIndependent ℝ v) {σ : Equiv.Perm Face} (P : LowContact.PairChart v σ)
    (j : Fin 2) : 0 < pairGamma v σ j := by
  have m := (steps_angle_mem hv (σ.injective.ne (by decide : (0 : Face) ≠ 1))).1
  have n := (steps_angle_mem hv (σ.injective.ne (by decide : (2 : Face) ≠ 3))).1
  fin_cases j
  · exact bisectorConstant_pos P.first m
  · exact bisectorConstant_pos P.second n

theorem pairPole_zero (hv : AffineIndependent ℝ v) (σ : Equiv.Perm Face) :
    wedgePole (pairNu v σ 0) = pairWall (steps v (σ 0)) (steps v (σ 1)) :=
  wedgePole_reciprocalOpening
    (minor_steps_pos hv (σ.injective.ne (by decide : (0 : Face) ≠ 1)))

theorem pairPole_one (hv : AffineIndependent ℝ v) (σ : Equiv.Perm Face) :
    wedgePole (pairNu v σ 1) = pairWall (steps v (σ 2)) (steps v (σ 3)) :=
  wedgePole_reciprocalOpening
    (minor_steps_pos hv (σ.injective.ne (by decide : (2 : Face) ≠ 3)))

theorem cos_skewAngle (v : Face → Point) (σ : Equiv.Perm Face) : Real.cos (skewAngle v σ) =
    √(skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3))) := by
  have h1 := skewCosSq_le_one (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3))
  unfold skewAngle
  generalize skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3)) = x at *
  exact Real.cos_arccos (by linarith [Real.sqrt_nonneg x]) (Real.sqrt_le_one.mpr h1)

theorem sin_skewAngle (v : Face → Point) (σ : Equiv.Perm Face) : Real.sin (skewAngle v σ) =
    √(1 - skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3))) := by
  unfold skewAngle
  rw [Real.sin_arccos, Real.sq_sqrt (skewCosSq_nonneg _ _ _ _)]

theorem sin_skewAngle_pos (hv : AffineIndependent ℝ v) (σ : Equiv.Perm Face) :
    0 < Real.sin (skewAngle v σ) := by
  rw [sin_skewAngle]
  exact Real.sqrt_pos.mpr (sub_pos.mpr (skewCosSq_lt_one hv σ))

/-- The germ at the nearest wall of two complementary pairs. -/
theorem pairChart_hasWallGerm (hv : AffineIndependent ℝ v) {σ : Equiv.Perm Face}
    (P : PairChart.Nearest v σ) {R : ℝ} {c : ℕ → ℝ} (h : MeanGerm R c (pairMean v σ)) :
    HasWallGerm R c (pairWall (steps v (σ 0)) (steps v (σ 1))) (pairMean v σ 0)
      (pairNumerator (pairNu v σ) (pairGamma v σ) (pairWall (steps v (σ 0)) (steps v (σ 1)))
        (skewAngle v σ)) := by
  have hd := pole_pos (pairNu_mem hv P.1 0).1 (pairNu_mem hv P.1 0).2
  rw [pairPole_zero hv] at hd
  rw [pairMean_eq] at h ⊢
  refine pair_hasWallGerm (fun j => (pairNu_mem hv P.1 j).1) (fun j => (pairNu_mem hv P.1 j).2)
    (pairGamma_pos hv P.1) (sin_skewAngle_pos hv σ) hd (pairPole_zero hv σ) (fun j => ?_) h
  fin_cases j
  · exact (pairPole_zero hv σ).ge
  · exact P.2.trans (pairPole_one hv σ).ge

/-- The template at a nearest wall is the template of the wall key. -/
theorem pairTemplate_eq (hv : AffineIndependent ℝ v) {σ : Equiv.Perm Face} (P : LowContact.PairChart v σ)
    {j : Fin 2} (hj : wedgePole (pairNu v σ j) = pairWall (steps v (σ 0)) (steps v (σ 1))) :
    pairTemplate (pairNu v σ) (pairWall (steps v (σ 0)) (steps v (σ 1))) (skewAngle v σ) j =
      keyTemplate (pairWallKey v σ) := by
  have hd := pole_pos (pairNu_mem hv P 0).1 (pairNu_mem hv P 0).2
  rw [pairPole_zero hv] at hd
  have hν : pairNu v σ (1 - j) = pairNu v σ 1 := by
    have h2 : j = 0 ∨ j = 1 := by omega
    rcases h2 with rfl | rfl
    · rfl
    · exact pole_injective (pairNu_mem hv P 0).1 (pairNu_mem hv P 0).2 (pairNu_mem hv P 1).1
        (pairNu_mem hv P 1).2 ((pairPole_zero hv σ).trans hj.symm)
  refine Template.ext ?_ ?_ hν
  · change _ * Real.cos _ = √(_ ^ 2 * _)
    rw [cos_skewAngle, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]
  · exact sin_skewAngle v σ

theorem pairTemplate_admissible (hv : AffineIndependent ℝ v) {σ : Equiv.Perm Face}
    (P : PairChart.Nearest v σ) : (keyTemplate (pairWallKey v σ)).Admissible := by
  have hd := pole_pos (pairNu_mem hv P.1 0).1 (pairNu_mem hv P.1 0).2
  have hs := sin_skewAngle_pos hv σ
  refine ⟨(pairNu_mem hv P.1 1).1, (pairNu_mem hv P.1 1).2, Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [sin_skewAngle] at hs
    exact hs
  · rw [← pairTemplate_eq hv P.1 (pairPole_zero hv σ)]
    change _ * Real.cos (skewAngle v σ) < wedgePole (pairNu v σ 1)
    rw [pairPole_one hv]
    rw [pairPole_zero hv] at hd
    have := Real.sin_sq_add_cos_sq (skewAngle v σ)
    have hc : Real.cos (skewAngle v σ) < 1 := by nlinarith
    have := mul_lt_mul_of_pos_left hc hd
    linarith [P.2]

/-- The numerator of two complementary pairs, as a multiple of one profile. -/
theorem pairNumerator_eq (hv : AffineIndependent ℝ v) {σ : Equiv.Perm Face} (P : LowContact.PairChart v σ)
    (t : ℝ) : pairNumerator (pairNu v σ) (pairGamma v σ)
      (pairWall (steps v (σ 0)) (steps v (σ 1))) (skewAngle v σ) t =
    ∑ i : Tangency (pairNu v σ) (pairWall (steps v (σ 0)) (steps v (σ 1))),
      (1 + pairWall (steps v (σ 0)) (steps v (σ 1)) ^ 2) / 2 *
        (pairGamma v σ (1 - i.1) - (keyTemplate (pairWallKey v σ)).realProfile t) := by
  unfold pairNumerator
  refine Finset.sum_congr (by congr) fun i _ => ?_
  rw [pairTemplate_eq hv P i.1.2]

/-- The wall key of two complementary pairs is visible in the germ. -/
theorem pair_wallVisible (hv : AffineIndependent ℝ v) {σ : Equiv.Perm Face}
    (P : PairChart.Nearest v σ) {R : ℝ} {c : ℕ → ℝ} (h : MeanGerm R c (pairMean v σ)) :
    WallVisible R c (pairWallKey v σ) := by
  classical
  have hd := pole_pos (pairNu_mem hv P.1 0).1 (pairNu_mem hv P.1 0).2
  have g := pairChart_hasWallGerm hv P h
  rw [funext (pairNumerator_eq hv P.1)] at g
  simp only [mul_sub, Finset.sum_sub_distrib] at g
  refine ⟨mul_nonneg (sq_nonneg _) (skewCosSq_nonneg _ _ _ _),
    (sub_pos.mpr (skewCosSq_lt_one hv σ)).le, _, _, _, _, _,
    fun _ => keyTemplate (pairWallKey v σ), ⟨⟨0, pairPole_zero hv σ⟩, true⟩, g,
    fun _ => by positivity, fun _ => pairTemplate_admissible hv P, fun _ => le_rfl, rfl⟩

/-! ### A singleton diameter -/

/-- Moving a nearest wall to the active position gives a nearest chart. -/
theorem wallChart_nearest {σ : Equiv.Perm Face} (P : SingletonChart v σ) {i : Fin 3}
    (hmin : ∀ j, wallDistance v σ i ≤ wallDistance v σ j) :
    SingletonChart.Nearest v (wallChart σ i) := by
  have h0 : wallChart σ i 0 = σ 0 := by
    unfold wallChart
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have h1 : wallChart σ i 1 = σ i.succ := by
    unfold wallChart
    rw [Equiv.trans_apply, Equiv.swap_apply_left]
  have hall : ∀ i j : Fin 3, ∃ k : Fin 3, Equiv.swap (1 : Face) i.succ j.succ = k.succ := by
    decide
  have h2 (j : Fin 3) : ∃ k : Fin 3, wallChart σ i j.succ = σ k.succ := by
    obtain ⟨k, hk⟩ := hall i j
    exact ⟨k, congrArg σ hk⟩
  refine ⟨fun j => ?_, fun j => ?_⟩
  · obtain ⟨k, hk⟩ := h2 j
    rw [h0, hk]
    exact P k
  · obtain ⟨k, hk⟩ := h2 j
    rw [h0, h1, hk]
    exact hmin k

theorem wallDistance_eq (v : Face → Point) (σ : Equiv.Perm Face) (i : Fin 3) :
    (singletonWallKey v (wallChart σ i)).distance = wallDistance v σ i := by
  change singletonWall (steps v (wallChart σ i 0)) (steps v (wallChart σ i 1)) = _
  unfold wallChart wallDistance
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]

/-- One nearest wall key of a singleton diameter is visible in the germ. -/
theorem singleton_wallVisible (hv : AffineIndependent ℝ v) {σ : Equiv.Perm Face}
    (P : SingletonChart v σ) {R : ℝ} {c : ℕ → ℝ} {H : ℂ × ℂ → ℂ} {α ε : Fin 3 → ℝ}
    (S : SingletonDensity v σ H α ε) (h : MeanGerm R c (densityMean H)) :
    ∃ τ, SingletonChart.Nearest v τ ∧ WallVisible R c (singletonWallKey v τ) := by
  classical
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ (wallDistance v σ)
    ⟨0, Finset.mem_univ _⟩
  replace hmin := fun j => hmin j (Finset.mem_univ j)
  have near (i : Fin 3) (hi : wallDistance v σ i = wallDistance v σ i₀) :=
    wallChart_nearest P (i := i) fun j => hi.trans_le (hmin j)
  have adm (i : Fin 3) (hi : wallDistance v σ i = wallDistance v σ i₀) :
      0 < ⟪steps v (wallChart σ i 2), steps v (wallChart σ i 3)⟫ ∧
        (singletonTemplate v σ i).Admissible := singleton_admissible hv (near i hi)
  have hd : 0 < wallDistance v σ i₀ := div_pos (neg_pos.mpr (P i₀)) (Real.sqrt_pos.mpr
    (minor_steps_pos hv (σ.injective.ne (Fin.succ_ne_zero i₀).symm)))
  have g := singleton_hasWallGerm hv hd rfl hmin adm S h
  have e : singletonNumerator v σ (wallDistance v σ i₀) = fun t =>
      ∑ i : SingletonTangency v σ (wallDistance v σ i₀), wallWeight v (wallChart σ i.1) *
        singletonConstant v σ i.1 - ∑ i : SingletonTangency v σ (wallDistance v σ i₀),
          wallWeight v (wallChart σ i.1) * (singletonTemplate v σ i.1).realProfile t := by
    funext t
    unfold singletonNumerator
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr (by congr) fun i _ => mul_sub _ _ _
  rw [e] at g
  obtain ⟨i₁, -, hrank⟩ := Finset.exists_min_image
    (Finset.univ : Finset (SingletonTangency v σ (wallDistance v σ i₀)))
    (fun i => (singletonTemplate v σ i.1).rank) ⟨⟨⟨i₀, rfl⟩, true⟩, Finset.mem_univ _⟩
  have g' : HasWallGerm R c (singletonWallKey v (wallChart σ i₁.1)).distance
      (densityMean H 0) (fun t =>
        ∑ i : SingletonTangency v σ (wallDistance v σ i₀), wallWeight v (wallChart σ i.1) *
          singletonConstant v σ i.1 - ∑ i : SingletonTangency v σ (wallDistance v σ i₀),
            wallWeight v (wallChart σ i.1) * (singletonTemplate v σ i.1).realProfile t) := by
    rw [wallDistance_eq, i₁.1.2]
    exact g
  have hskew := skewCosSq_nonneg (steps v (wallChart σ i₁.1 0)) (steps v (wallChart σ i₁.1 1))
    (steps v (wallChart σ i₁.1 2)) (steps v (wallChart σ i₁.1 3))
  have hskew' := (sub_pos.mpr (skewCosSq_lt_one hv (wallChart σ i₁.1))).le
  exact ⟨wallChart σ i₁.1, near i₁.1 i₁.1.2, mul_nonneg (sq_nonneg _) hskew,
    div_nonneg (mul_nonneg hskew' (by positivity)) (by positivity),
    SingletonTangency v σ (wallDistance v σ i₀), inferInstance, _, _,
    fun i => wallWeight v (wallChart σ i.1), fun i => singletonTemplate v σ i.1, i₁, g',
    fun i => wallWeight_pos hv _, fun i => (adm i.1 i.1.2).2,
    fun i => hrank i (Finset.mem_univ i), rfl⟩

/-! ### The reader -/

/-- The pair which carries a nearest wall can be put first. -/
theorem exists_nearest_pair {σ : Equiv.Perm Face} (P : LowContact.PairChart v σ) :
    ∃ τ, PairChart.Nearest v τ ∧ profileKey v τ = profileKey v σ := by
  rcases le_total (pairWall (steps v (σ 0)) (steps v (σ 1)))
    (pairWall (steps v (σ 2)) (steps v (σ 3))) with h | h
  · exact ⟨σ, ⟨P, h⟩, rfl⟩
  · let ρ : Equiv.Perm Face := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
    exact ⟨ρ.trans σ, ⟨⟨P.second, P.first⟩, h⟩, Sym2.eq_swap⟩

/-- **The wall reader.** The two coefficient formulas give one reader of the nearest wall. -/
theorem wallGermReading_of_formulas (hP : PairMeanFormula) (hS : SingletonPoleFormula) :
    LowContact.WallGermReading := by
  classical
  refine ⟨fun R c => if h : ∃ K, WallVisible R c K then h.choose else ⟨0, 0, 0, 0⟩,
    fun v c hv h4 hc => ⟨?_, ?_⟩⟩
  · rintro ⟨σ, a, b⟩
    obtain ⟨τ, N, -⟩ := exists_nearest_pair (v := v) (σ := σ) ⟨a, b⟩
    have V := pair_wallVisible hv N (hP v c τ hv h4 hc N.1)
    refine ⟨τ, N, ?_⟩
    have hex : ∃ K, WallVisible (Rigidity.cumulativeRadius v) c K := ⟨_, V⟩
    refine (dif_pos hex).trans ?_
    exact wallVisible_unique (radius_pos_of_pair hv N.1) hex.choose_spec V
  · rintro ⟨σ, P⟩
    obtain ⟨H, α, ε, S, hm⟩ := hS v c σ hv h4 hc P
    obtain ⟨τ, N, V⟩ := singleton_wallVisible hv P S hm
    refine ⟨τ, N, ?_⟩
    have hex : ∃ K, WallVisible (Rigidity.cumulativeRadius v) c K := ⟨_, V⟩
    refine (dif_pos hex).trans ?_
    exact wallVisible_unique (radius_pos_of_singleton hv P) hex.choose_spec V

end HearingTetrahedra.LowContactGerm
