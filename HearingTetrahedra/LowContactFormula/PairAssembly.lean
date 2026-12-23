import HearingTetrahedra.LowContactFormula.BlockSeries
import HearingTetrahedra.LowContactFormula.PairBlocks
import HearingTetrahedra.LowContactFormula.PairFrame
import HearingTetrahedra.LowContactFormula.PairPath
import HearingTetrahedra.LowContactFormula.PolarMean

/-!
# Coefficients for two complementary pairs

Four steps with sum zero are divided into two pairs with acute angles.  If the orders which
interlace the pairs have smaller balls, the coefficients of the normalized moment are the
Taylor coefficients of the circle mean of the product of the two pair densities.
-/

noncomputable section

open Filter Finset MeasureTheory
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

open TetraGram CumulativeOrders ContactTypes LowContact LowContactGerm BridgeLaw BridgeGerm
  GermFormula.BlockAmplitude

variable {a : Fin 4 → Point}

/-- All cumulative points of these orders lie in the ball of the common resultant. -/
private theorem enclosed (ha : a 0 + a 1 + a 2 + a 3 = 0) (h₁ : 0 < ⟪a 0, a 1⟫)
    (h₂ : 0 < ⟪a 2, a 3⟫) {σ : Equiv.Perm (Fin 3)} (hσ : σ ∈ pairOrders) (l : Fin (3 + 1)) :
    0 ≤ ⟪orderPoint a σ l - orderPoint a σ (pairCut σ),
      orderPoint a σ (pairGap σ) - orderPoint a σ l⟫ := by
  obtain ⟨l₁, l₂, s₁, s₂, P⟩ := exists_path ha hσ
  rcases P.slack h₁ h₂ l with (h | h) | h
  · rw [h, sub_self, inner_zero_left]
  · rw [h, sub_self, inner_zero_right]
  · exact h.le

open Classical in
/-- The balls of all orders: the ball of the resultant for the four orders, and given balls for
the others. -/
private def pairBall (ha : a 0 + a 1 + a 2 + a 3 = 0) (h₁ : 0 < ⟪a 0, a 1⟫) (h₂ : 0 < ⟪a 2, a 3⟫)
    (B' : ∀ σ ∉ pairOrders, EnclosingBall fun l : Fin (3 + 1) => orderPoint a σ l)
    (σ : Equiv.Perm (Fin 3)) : EnclosingBall fun l : Fin (3 + 1) => orderPoint a σ l :=
  if h : σ ∈ pairOrders then
    diameterBall (fun l : Fin (3 + 1) => orderPoint a σ l) (pairCut_ne σ) (enclosed ha h₁ h₂ h)
  else B' σ h

/-- The sum of the companions of the four orders. -/
private theorem sum_companions (ha : a 0 + a 1 + a 2 + a 3 = 0) (h₁ : 0 < ⟪a 0, a 1⟫)
    (h₂ : 0 < ⟪a 2, a 3⟫)
    (B : ∀ σ : Equiv.Perm (Fin 3), EnclosingBall fun l : Fin (3 + 1) => orderPoint a σ l)
    (hB : ∀ σ (h : σ ∈ pairOrders), B σ = diameterBall (fun l : Fin (3 + 1) => orderPoint a σ l)
      (pairCut_ne σ) (enclosed ha h₁ h₂ h)) (m : ℕ) {ξ : Point}
    (hξ : ⟪ξ, a 0 + a 1⟫ = 0) :
    ∑ σ ∈ pairOrders, orderCompanion (B σ) (pairCut σ) (configs (B σ)) m ξ =
      (∑ x ∈ Icc (-((m ^ 2 : ℕ) : ℤ)) (m ^ 2 : ℕ),
        blockTerm (m ^ 2) ![a 0, a 1] (pairDrift (a 0) (a 1) ξ) ![0, x]) *
          ∑ y ∈ Icc (-((m ^ 2 : ℕ) : ℤ)) (m ^ 2 : ℕ),
            blockTerm (m ^ 2) ![a 2, a 3] (pairDrift (a 2) (a 3) ξ) ![0, y] := by
  have h23 : a 2 + a 3 = -(a 0 + a 1) := by
    refine eq_neg_of_add_eq_zero_right ?_
    rw [← ha]
    abel
  have hξ' : ⟪ξ, a 2 + a 3⟫ = 0 := by rw [h23, inner_neg_right, hξ, neg_zero]
  have w₂ : (1 / 2 : ℝ) • (a 0 + a 1) + ξ = pairDrift (a 2) (a 3) ξ := by
    rw [pairDrift, h23]
    module
  have w₁ : (1 / 2 : ℝ) • (a 0 + a 1) + ξ + (a 2 + a 3) = pairDrift (a 0) (a 1) ξ := by
    rw [pairDrift, h23]
    module
  have key {σ : Equiv.Perm (Fin 3)} (hσ : σ ∈ pairOrders) {l₁ l₂ : Fin 4} {s₁ s₂ : Bool}
      (P : PairPath a σ l₁ l₂ s₁ s₂) : orderCompanion (B σ) (pairCut σ) (configs (B σ)) m ξ =
        (∑ x ∈ side s₁ (m ^ 2),
          blockTerm (m ^ 2) ![a 0, a 1] (pairDrift (a 0) (a 1) ξ) ![0, x]) *
            ∑ y ∈ side s₂ (m ^ 2),
              blockTerm (m ^ 2) ![a 2, a 3] (pairDrift (a 2) (a 3) ξ) ![0, y] := by
    have hd : cutDrift (B σ) (pairCut σ) = (1 / 2 : ℝ) • (a 0 + a 1) := by
      rw [hB σ hσ, diameterBall_cutDrift, P.direction]
    have h := P.order.orderCompanion_eq (by rw [Fin.sum_univ_four]; exact ha) (B σ)
      (fun l => by rw [hB σ hσ]; exact diameterBall_weight_pos _ _) m (ξ := ξ)
      (by rw [P.direction, real_inner_comm, hξ])
      (by rw [hd, w₁]; exact pairDrift_critical _ _ hξ)
      (by rw [hd, w₂]; exact pairDrift_critical _ _ hξ')
    rw [h, hd, w₁, w₂, sum_mul_sum]
  have hsum (F : Equiv.Perm (Fin 3) → ℝ) : ∑ σ ∈ pairOrders, F σ = F 1 + (F (Equiv.swap 1 2) +
      (F (reversed 1) + F (reversed (Equiv.swap 1 2)))) := by
    rw [pairOrders, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_singleton]
  rw [hsum, key (by decide) (path_one ha), key (by decide) (path_swap ha),
    key (by decide) (path_reversed_one ha), key (by decide) (path_reversed_swap ha),
    ← sum_side, ← sum_side]
  ring

/-- The product of the two pair limits, in the coordinates of the transverse plane. -/
private def pairAmplitude (a : Fin 4 → Point) (e : Fin 2 → Point) (g : EuclideanSpace ℝ (Fin 2)) :
    ℝ := pairLimit (a 0) (a 1) (lift e g) * pairLimit (a 2) (a 3) (lift e g)

private theorem measurable_pairAmplitude (e : Fin 2 → Point) :
    Measurable (pairAmplitude a e) := by
  have h (u v : Point) : Measurable fun g => pairLimit u v (lift e g) := by
    refine measurable_const.mul ((measurable_pairDensity u v).comp ?_)
    have h1 : Continuous fun g => ⟪lift e g, u⟫ := (continuous_lift e).inner continuous_const
    exact (h1.measurable.const_mul 2).div_const _
  exact (h _ _).mul (h _ _)

/-- The amplitude on circles. -/
private theorem pairAmplitude_circle {e : Fin 2 → Point} {χ : ℝ} (F : PairFrame a e χ)
    (m₁ : 0 < gramMinor (a 0) (a 1)) (m₂ : 0 < gramMinor (a 2) (a 3)) (s θ : ℝ) :
    pairAmplitude a e (circlePoint s θ) =
      4 * √(gramMinor (a 0) (a 1)) * √(gramMinor (a 2) (a 3)) *
        (pairDensity (a 0) (a 1) (s / (‖a 0 + a 1‖ / 2) * Real.cos θ) *
          pairDensity (a 2) (a 3) (s / (‖a 0 + a 1‖ / 2) * Real.cos (θ - χ))) := by
  set L := ‖a 0 + a 1‖ with hL
  have hs₁ := Real.sqrt_pos.mpr m₁
  have hs₂ := Real.sqrt_pos.mpr m₂
  have hfirst : (L * ⟪e 0, a 0⟫) ^ 2 = √(gramMinor (a 0) (a 1)) ^ 2 := by
    rw [F.first_sq, Real.sq_sqrt m₁.le]
    rfl
  have hL0 : 0 < L := by
    refine (norm_nonneg _).lt_of_ne fun h => ?_
    rw [← hL] at h
    rw [← h, zero_mul] at hfirst
    have := pow_pos hs₁ 2
    linarith
  have hin (u : Point) : ⟪lift e (circlePoint s θ), u⟫ =
      s * Real.cos θ * ⟪e 0, u⟫ + s * Real.sin θ * ⟪e 1, u⟫ := by
    rw [lift, Fin.sum_univ_two, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rfl
  have hsecond : 2 * ⟪lift e (circlePoint s θ), a 2⟫ / √(gramMinor (a 2) (a 3)) =
      s / (L / 2) * Real.cos (θ - χ) := by
    have c1 : L * ⟪e 0, a 2⟫ = √(gramMinor (a 2) (a 3)) * Real.cos χ := F.second_cos
    have c2 : L * ⟪e 1, a 2⟫ = √(gramMinor (a 2) (a 3)) * Real.sin χ := F.second_sin
    rw [hin, Real.cos_sub]
    field_simp
    linear_combination (s * Real.cos θ) * c1 + (s * Real.sin θ) * c2
  have hfirst' : pairDensity (a 0) (a 1)
      (2 * ⟪lift e (circlePoint s θ), a 0⟫ / √(gramMinor (a 0) (a 1))) =
        pairDensity (a 0) (a 1) (s / (L / 2) * Real.cos θ) := by
    rw [hin, F.first_zero, mul_zero, add_zero]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hfirst with h | h
    · congr 1
      field_simp
      linear_combination (s * Real.cos θ) * h
    · rw [← pairDensity_neg]
      congr 1
      field_simp
      linear_combination (-s * Real.cos θ) * h
  rw [pairAmplitude, pairLimit, pairLimit, hfirst', hsecond]
  ring

/-- **Coefficients for two complementary pairs.** -/
theorem pair_coefficients (hr : PlanarRecordLimit) (hk : PlanarKernelLimit)
    (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0) (hb : LinearIndependent ℝ fun j : Fin 3 => a j.succ)
    (h₁ : 0 < ⟪a 0, a 1⟫) (h₂ : 0 < ⟪a 2, a 3⟫) (m₁ : 0 < gramMinor (a 0) (a 1))
    (m₂ : 0 < gramMinor (a 2) (a 3))
    (ν₁ : 1 < reciprocalOpening (a 0) (a 1) ∧ reciprocalOpening (a 0) (a 1) < 2)
    (ν₂ : 1 < reciprocalOpening (a 2) (a 3) ∧ reciprocalOpening (a 2) (a 3) < 2)
    (hother : ∀ σ ∉ pairOrders, ∃ B : EnclosingBall fun l : Fin (3 + 1) => orderPoint a σ l,
      B.radius < ‖a 0 + a 1‖ / 2) {c : ℕ → ℝ}
    (hc : ∀ J, ExpandsThrough (normalizedMoment a (‖a 0 + a 1‖ / 2)) c J) {M : ℝ → ℝ}
    (hM : AnalyticAt ℝ M 0)
    (hmean : ∀ w, M w = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      pairDensity (a 0) (a 1) (w * Real.cos θ) * pairDensity (a 2) (a 3)
        (w * Real.cos (θ - Real.arccos √(skewCosSq (a 0) (a 1) (a 2) (a 3))))) :
    MeanGerm (‖a 0 + a 1‖ / 2) c M := by
  have ha' : a 0 + a 1 + a 2 + a 3 = 0 := by rw [← ha, Fin.sum_univ_four]
  obtain ⟨e, F⟩ := exists_pairFrame ha' m₁ m₂
  have hA0 : a 0 + a 1 ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_right h, inner_neg_right] at h₁
    linarith [real_inner_self_nonneg (F := Point) (x := a 0)]
  have hL : 0 < ‖a 0 + a 1‖ := norm_pos_iff.mpr hA0
  choose B' hB' using hother
  set B := pairBall ha' h₁ h₂ B' with hBdef
  have hB (σ) (h : σ ∈ pairOrders) : B σ = diameterBall (fun l : Fin (3 + 1) => orderPoint a σ l)
      (pairCut_ne σ) (enclosed ha' h₁ h₂ h) := dif_pos h
  have hBo (σ) (h : σ ∉ pairOrders) : B σ = B' σ h := dif_neg h
  have hdir (σ) (h : σ ∈ pairOrders) : cutDirection a σ (pairCut σ) (pairGap σ) = a 0 + a 1 := by
    obtain ⟨_, _, _, _, P⟩ := exists_path ha' h
    exact P.direction
  obtain ⟨δ₁, E₁, C₁, c₁, hδ₁, hE₁, hC₁, hc₁, H₁⟩ := exists_pair_limit hr hk (ξ₀ := 0) m₁
    (by simpa using h₁) ν₁.1 ν₁.2 (wedgePole_reciprocalOpening m₁)
  obtain ⟨δ₂, E₂, C₂, c₂, hδ₂, hE₂, hC₂, hc₂, H₂⟩ := exists_pair_limit hr hk (ξ₀ := 0) m₂
    (by simpa using h₂) ν₂.1 ν₂.2 (wedgePole_reciprocalOpening m₂)
  have h23 : a 2 + a 3 = -(a 0 + a 1) := by
    refine eq_neg_of_add_eq_zero_right ?_
    rw [← ha']
    abel
  have hperp (g : EuclideanSpace ℝ (Fin 2)) : ⟪lift e g, a 0 + a 1⟫ = 0 := by
    rw [lift, sum_inner]
    exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_left, F.perp, mul_zero]
  have hperp' (g : EuclideanSpace ℝ (Fin 2)) : ⟪lift e g, a 2 + a 3⟫ = 0 := by
    rw [h23, inner_neg_right, hperp, neg_zero]
  set δ := min δ₁ δ₂ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hn₁ {g : EuclideanSpace ℝ (Fin 2)} (hg : ‖g‖ ≤ δ) : ‖lift e g - 0‖ ≤ δ₁ := by
    rw [sub_zero, norm_lift F.orthonormal]
    exact hg.trans (min_le_left _ _)
  have hn₂ {g : EuclideanSpace ℝ (Fin 2)} (hg : ‖g‖ ≤ δ) : ‖lift e g - 0‖ ≤ δ₂ := by
    rw [sub_zero, norm_lift F.orthonormal]
    exact hg.trans (min_le_right _ _)
  have hbound (g : EuclideanSpace ℝ (Fin 2)) (hg : ‖g‖ ≤ δ) :
      |pairAmplitude a e g| ≤ E₁ * E₂ := by
    rw [pairAmplitude, abs_mul]
    exact mul_le_mul (H₁ _ (hn₁ hg) (hperp g)).1 (H₂ _ (hn₂ hg) (hperp' g)).1 (abs_nonneg _) hE₁
  set κ := √Real.pi / |‖a 0 + a 1‖| with hκ
  have hκ0 : 0 < κ := by
    have := Real.sqrt_pos.mpr Real.pi_pos
    rw [hκ, abs_of_pos hL]
    positivity
  set C₀ := 4 * √(gramMinor (a 0) (a 1)) * √(gramMinor (a 2) (a 3)) with hC₀
  have hC₀0 : 0 < C₀ := by
    have := Real.sqrt_pos.mpr m₁
    have := Real.sqrt_pos.mpr m₂
    positivity
  have hcircle (s : ℝ) : (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      pairAmplitude a e (circlePoint s θ) = C₀ * M (s / (‖a 0 + a 1‖ / 2)) := by
    simp only [pairAmplitude_circle F m₁ m₂]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by
      linarith [Real.pi_pos]), intervalIntegral.integral_const_mul, hmean]
    have hper : Function.Periodic (fun θ : ℝ =>
        pairDensity (a 0) (a 1) (s / (‖a 0 + a 1‖ / 2) * Real.cos θ) *
          pairDensity (a 2) (a 3) (s / (‖a 0 + a 1‖ / 2) *
            Real.cos (θ - Real.arccos √(skewCosSq (a 0) (a 1) (a 2) (a 3))))) (2 * Real.pi) := by
      intro θ
      beta_reduce
      rw [Real.cos_add_two_pi, add_sub_right_comm, Real.cos_add_two_pi]
    have h := hper.intervalIntegral_add_eq (-Real.pi) 0
    have e1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [zero_add, e1] at h
    rw [h]
    ring
  have hbb (J : ℕ) := expandsThrough_localMean (measurable_pairAmplitude (a := a) e) hδ hbound
    (exists_scaled_taylor hM C₀ (half_pos hL) J) (fun s _ _ => hcircle s) κ
  have hcoef := coefficient_of_blocks (d := 1) (r := 2) ha ha0 hb B pairOrders
    (R := ‖a 0 + a 1‖ / 2)
    (fun σ hσ => by
      rw [hB σ hσ, ← hdir σ hσ]
      rfl)
    (fun σ hσ => by rw [hBo σ hσ]; exact hB' σ hσ) pairCut
    (fun σ hσ => by rw [hB σ hσ]; exact (diameterBall_weight_pos _ _).mpr (Or.inl rfl))
    (fun σ hσ l hl => by
      rw [hB σ hσ] at hl ⊢
      rw [diameterBall_weight_eq_zero] at hl
      rw [diameterBall_slack]
      obtain ⟨_, _, _, _, P⟩ := exists_path ha' hσ
      exact (P.slack h₁ h₂ l).resolve_left hl)
    F.orthonormal (κ := κ) (C := fun _ => 4) (c₀ := fun _ => Real.pi ^ 2 / ‖a 0 + a 1‖ ^ 2)
    (b₀ := fun _ => Real.pi ^ 2 / ‖a 0 + a 1‖ ^ 2)
    (fun σ hσ => by
      have h := diameterFrame (a := a) (σ := σ) (pairCut_ne σ) (enclosed ha' h₁ h₂ hσ) (r := 2)
        (e := e) rfl (by simp) (by rw [hdir σ hσ]; exact F.split)
        (by rw [hdir σ hσ]; exact F.perp) (by rw [hdir σ hσ]; exact hA0)
      rw [hdir σ hσ] at h
      rw [hB σ hσ]
      exact h)
    (measurable_pairAmplitude (a := a) e) (A := C₁ * C₂ + C₁ * E₂ + E₁ * C₂) (γ := min c₁ c₂) hδ
    hbound (by positivity) (lt_min hc₁ hc₂)
    (Eventually.of_forall fun m g hg => by
      rw [sum_companions ha' h₁ h₂ B hB m (hperp g), pairAmplitude]
      have x₁ := (H₁ _ (hn₁ hg) (hperp g)).2 (m ^ 2)
      have x₂ := (H₂ _ (hn₂ hg) (hperp' g)).2 (m ^ 2)
      have y₁ := (H₁ _ (hn₁ hg) (hperp g)).1
      have y₂ := (H₂ _ (hn₂ hg) (hperp' g)).1
      generalize pairLimit (a 0) (a 1) (lift e g) = v₁ at *
      generalize pairLimit (a 2) (a 3) (lift e g) = v₂ at *
      generalize ∑ x ∈ Icc (-((m ^ 2 : ℕ) : ℤ)) (m ^ 2 : ℕ),
        blockTerm (m ^ 2) ![a 0, a 1] (pairDrift (a 0) (a 1) (lift e g)) ![0, x] = S₁ at *
      generalize ∑ x ∈ Icc (-((m ^ 2 : ℕ) : ℤ)) (m ^ 2 : ℕ),
        blockTerm (m ^ 2) ![a 2, a 3] (pairDrift (a 2) (a 3) (lift e g)) ![0, x] = S₂ at *
      have hm : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; rfl
      rw [hm] at x₁ x₂
      set X := Real.exp (-(min c₁ c₂ * (m : ℝ) ^ 2)) with hX
      have hX0 : 0 < X := Real.exp_pos _
      have hX1 : X ≤ 1 := Real.exp_le_one_iff.mpr (by
        have := lt_min hc₁ hc₂
        have : 0 ≤ min c₁ c₂ * (m : ℝ) ^ 2 := by positivity
        linarith)
      have z₁ : |S₁ - v₁| ≤ C₁ * X := x₁.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))) hC₁)
      have z₂ : |S₂ - v₂| ≤ C₂ * X := x₂.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))) hC₂)
      have hsplit : S₁ * S₂ - v₁ * v₂ =
        (S₁ - v₁) * (S₂ - v₂) + (S₁ - v₁) * v₂ + v₁ * (S₂ - v₂) := by ring
      have t₁ : |(S₁ - v₁) * (S₂ - v₂)| ≤ C₁ * C₂ * X := by
        rw [abs_mul]
        calc _ ≤ C₁ * X * (C₂ * X) := mul_le_mul z₁ z₂ (abs_nonneg _) (by positivity)
          _ = C₁ * C₂ * X * X := by ring
          _ ≤ C₁ * C₂ * X * 1 := by gcongr
          _ = _ := mul_one _
      have t₂ : |(S₁ - v₁) * v₂| ≤ C₁ * E₂ * X := by
        rw [abs_mul]
        calc _ ≤ C₁ * X * E₂ := mul_le_mul z₁ y₂ (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have t₃ : |v₁ * (S₂ - v₂)| ≤ E₁ * C₂ * X := by
        rw [abs_mul]
        calc _ ≤ E₁ * (C₂ * X) := mul_le_mul y₁ z₂ (abs_nonneg _) hE₁
          _ = _ := by ring
      rw [hsplit]
      refine (abs_add_three _ _ _).trans ?_
      linarith) hc hbb
  refine ⟨κ * C₀, by positivity, fun k => ?_⟩
  rw [add_comm (2 * k) 2, hcoef k]
  have hG : Real.Gamma (((2 * k : ℕ) : ℝ) / 2 + 1) = (Nat.factorial k : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial]
    congr 1
    push_cast
    ring
  have h4 : (2 * (‖a 0 + a 1‖ / 2)) ^ (2 * k) = 4 ^ k * (‖a 0 + a 1‖ / 2) ^ (2 * k) := by
    rw [mul_pow, pow_mul 2 2 k]
    norm_num
  rw [hG, momentFactor, h4]
  have hR : (‖a 0 + a 1‖ / 2) ^ (2 * k) ≠ 0 := by positivity
  have h5 : (4 : ℝ) ^ k ≠ 0 := by positivity
  have h6 : (Nat.factorial (2 * k) : ℝ) ≠ 0 := by positivity
  field_simp

end HearingTetrahedra.LowContactFormula
