import HearingTetrahedra.LowContactFormula.BlockSeries
import HearingTetrahedra.LowContactFormula.LineMean
import HearingTetrahedra.LowContactFormula.PolarMean
import HearingTetrahedra.LowContactFormula.TripleSum

/-!
# Coefficients for one merged pair

Four steps form a triangle with one merged pair.  The odd coefficients of the normalized moment are
the Gaussian moments, along the normal of the triangle, of the density of the pair at the two
opposite shifts.
-/

noncomputable section

open Finset Module Filter
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm TetraGram GermFormula.BlockAmplitude LowContact LowContactGerm

variable {a : Fin 4 → Point}

open Classical in
/-- The common density of the lattices of the four orders. -/
def tripleDensity (a : Fin 4 → Point) : ℝ :=
  (if RightAngled a then 1 / 2 else 1) * (Real.pi / √(gramMinor (a 2) (a 3)))

/-- The limit of the companions of the two orders with the same triangle. -/
def tripleLimit (a : Fin 4 → Point) (s : Bool) (ξ : Point) : ℝ :=
  ‖a 2‖ ^ 2 * ‖a 3‖ ^ 2 * pairLimit (a 0) (a 1) (innerShift a s + ξ)

/-- An order whose normalized sum has only terms of even degree. -/
def EvenOrder (a : Fin 4 → Point) (R : ℝ) (σ : Equiv.Perm (Fin 3)) : Prop :=
  ∃ E : ℕ → ℕ → ℝ, OffParity 1 E ∧ ∀ J, ∃ Λ : ℕ → ℝ, Moderate Λ ∧ ∀ᶠ m in atTop, ∀ N,
    InBlock J m N → |mesh N ^ 3 * ∑ g ∈ gapSet σ N, gapTerm a σ R m N g - E m N| ≤
      Λ m * mesh N ^ (J + 1)

namespace TripleSteps

variable (P : TripleSteps a)

include P

/-- The common density of the lattices of the four orders is positive. -/
theorem density_pos : 0 < tripleDensity a := by
  have h := Real.sqrt_pos.mpr P.retained_minor
  have hπ := Real.pi_pos
  unfold tripleDensity
  split_ifs <;> positivity

/-- **The series and the companion of one order.** -/
private theorem exists_order_data (hb : LinearIndependent ℝ fun j : Fin 3 => a j.succ) {e₀ : Point}
    (he₀ : ‖e₀‖ = 1) (h₂ : ⟪e₀, a 2⟫ = 0) (h₃ : ⟪e₀, a 3⟫ = 0) {R : ℝ} (hR : 0 ≤ R)
    (hRs : R ^ 2 = ‖a 0 + a 1‖ ^ 2 * (‖a 2‖ ^ 2 * ‖a 3‖ ^ 2) / (4 * gramMinor (a 2) (a 3)))
    {σ : Equiv.Perm (Fin 3)} (hσ : σ ∈ pairOrders) :
    ∃ (B : EnclosingBall fun l : Fin (3 + 1) => orderPoint a σ l) (κ γ : Fin 4) (E : ℕ → ℕ → ℝ),
      B.radius = R ∧ OffParity 1 E ∧ (∀ J, ∃ Λ : ℕ → ℝ, Moderate Λ ∧ ∀ᶠ m in atTop, ∀ N,
        InBlock J m N → |mesh N ^ 3 * ∑ g ∈ gapSet σ N, gapTerm a σ R m N g -
          mesh N ^ 1 * (tripleDensity a *
            (orderSeries B κ ![e₀] (longConfigs B γ) m ((mesh N ^ 2 : ℝ) : ℂ)).re) - E m N| ≤
              Λ m * mesh N ^ (J + 1)) ∧
        ∀ (m : ℕ) (ξ : Point), ⟪ξ, a 2⟫ = 0 → ⟪ξ, a 3⟫ = 0 →
          orderCompanion B κ (longConfigs B γ) m ξ =
            outerTerm (m ^ 2) (a 2) (a 3) (outerDrift a (outsideSign σ) ξ) (outsideSign σ) *
              pairSum a (m ^ 2) (innerShift a (outsideSign σ) + ξ)
                (side (insideSign σ) (m ^ 2)) := by
  have T := triplePath_of_mem P.sum hσ
  obtain ⟨κ, φ, γ, late, C, hm, hw, c₁, c₂⟩ := P.exists_contacts T
  have hrad : (P.ball T).radius = R :=
    (sq_eq_sq₀ (P.ball T).radius_nonneg hR).mp ((P.ball_radius_sq T).trans hRs.symm)
  have h01 : a 0 + a 1 = -(a 2 + a 3) := by
    rw [eq_neg_iff_add_eq_zero, ← P.sum]
    abel
  have hA : ⟪e₀, a 0 + a 1⟫ = 0 := by
    rw [h01, inner_neg_right, inner_add_right, h₂, h₃, add_zero, neg_zero]
  have hl : ⟪e₀, lastStep a (outsideSign σ)⟫ = 0 := by cases outsideSign σ <;> assumption
  have hpoint (l : Fin 4) (hl' : l ≠ insideGap σ) :
      ⟪e₀, orderPoint a σ l - orderPoint a σ (pairCut σ)⟫ = 0 := by
    rcases T.order.order.cases l with h | h | h | h
    · rw [h, sub_self, inner_zero_right]
    · rw [h]
      exact (congrArg (fun x => ⟪e₀, x⟫) T.direction).trans hA
    · exact absurd h hl'
    · rw [h]
      refine (congrArg (fun x => ⟪e₀, x⟫) T.outside).trans ?_
      rw [inner_neg_right]
      exact neg_eq_zero.mpr hl
  have hdir (l : Fin 4) (hl' : l ≠ insideGap σ) : ⟪e₀, cutDirection a σ κ l⟫ = 0 := by
    have h5 : cutDirection a σ κ l = (orderPoint a σ l - orderPoint a σ (pairCut σ)) -
        (orderPoint a σ κ - orderPoint a σ (pairCut σ)) := by
      rw [cutDirection]
      abel
    rw [h5, inner_sub_right, hpoint l hl', hpoint κ C.ne_kl.symm, sub_zero]
  obtain ⟨E, hE, h⟩ := exists_triple_order_error (by rw [Fin.sum_univ_four]; exact P.sum) hb C
    finrank_euclideanSpace_fin he₀ (hdir φ C.ne_fl.symm) (hdir γ C.ne_gl.symm)
  refine ⟨P.ball T, κ, γ, E, hrad, hE, fun J => ?_, fun m ξ p₂ p₃ =>
    P.companion_eq T C c₁ c₂ m p₂ p₃⟩
  obtain ⟨Λ, hΛ, h'⟩ := h J
  refine ⟨Λ, hΛ, h'.mono fun m h' N hN => ?_⟩
  have h6 := h' N hN
  have h7 : (if (P.ball T).weight γ = 0 then 1 / 2 else 1) *
      (Real.pi / √(gramMinor (cutDirection a σ κ φ) (cutDirection a σ κ γ))) =
        tripleDensity a := by
    rw [hm, tripleDensity]
    congr 1
    by_cases h8 : RightAngled a
    · rw [if_pos h8, if_pos (hw.mpr h8)]
    · rw [if_neg h8, if_neg fun h9 => h8 (hw.mp h9)]
  rw [h7, hrad] at h6
  exact h6

/-- The two orders with one triangle: bounds and exponential convergence. -/
private theorem exists_side_limit (hr : PlanarRecordLimit) (hk : PlanarKernelLimit)
    (h1 : 1 < reciprocalOpening (a 0) (a 1)) (h2 : reciprocalOpening (a 0) (a 1) < 2) (s : Bool) :
    ∃ δ E A γ : ℝ, 0 < δ ∧ 0 ≤ E ∧ 0 ≤ A ∧ 0 < γ ∧ ∀ ξ : Point, ‖ξ‖ ≤ δ → ⟪ξ, a 2⟫ = 0 →
      ⟪ξ, a 3⟫ = 0 → |tripleLimit a s ξ| ≤ E ∧ ∀ K : ℕ,
        |outerTerm K (a 2) (a 3) (outerDrift a s ξ) s *
          pairSum a K (innerShift a s + ξ) (Icc (-(K : ℤ)) K) - tripleLimit a s ξ| ≤
            A * Real.exp (-(γ * K)) := by
  obtain ⟨δ, E, C₁, c₁, hδ, hE, hC₁, hc₁, H₁⟩ := exists_pair_limit hr hk P.merged_minor
    (P.shift_strict s) h1 h2 (wedgePole_reciprocalOpening P.merged_minor)
  obtain ⟨C₂, c₂, hC₂, hc₂, H₂⟩ := P.exists_outer_error s δ
  set v := ‖a 2‖ ^ 2 * ‖a 3‖ ^ 2 with hv
  have hv0 : 0 ≤ v := by positivity
  refine ⟨δ, v * E, C₂ * C₁ + C₂ * E + v * C₁, min c₁ c₂, hδ, by positivity, by positivity,
    lt_min hc₁ hc₂, fun ξ hξ p₂ p₃ => ?_⟩
  have h01 : a 0 + a 1 = -(a 2 + a 3) := by
    rw [eq_neg_iff_add_eq_zero, ← P.sum]
    abel
  have hperp : ⟪innerShift a s + ξ, a 0 + a 1⟫ = 0 := by
    rw [inner_add_left, P.shift_perp, h01, inner_neg_right, inner_add_right, p₂, p₃, add_zero,
      neg_zero, add_zero]
  obtain ⟨k₁, k₂⟩ := H₁ (innerShift a s + ξ) (by
    change ‖innerShift a s + ξ - innerShift a s‖ ≤ δ
    rwa [add_sub_cancel_left]) hperp
  constructor
  · rw [tripleLimit, abs_mul, abs_of_nonneg hv0]
    exact mul_le_mul_of_nonneg_left k₁ hv0
  · intro K
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hX1 : Real.exp (-(min c₁ c₂ * K)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := lt_min hc₁ hc₂
      have : 0 ≤ min c₁ c₂ * K := by positivity
      linarith)
    exact abs_mul_sub_mul_le (Real.exp_pos _).le hX1
      ((H₂ ξ hξ p₂ p₃ K).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hK))) hC₂))
      ((k₂ K).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hK))) hC₁)) hC₂ hC₁
      (abs_of_nonneg hv0).le k₁

omit P in
/-- A sum of two densities depends only on the sizes of the shift and of the slope. -/
private theorem density_sum (u v : Point) {b d B D : ℝ} (hb : b ^ 2 = B ^ 2) (hd : d ^ 2 = D ^ 2)
    (w : ℝ) : pairDensity u v (b + d * w) + pairDensity u v (-b + d * w) =
      pairDensity u v (B + D * w) + pairDensity u v (B - D * w) := by
  have e (x y : ℝ) (h : x = -y) : pairDensity u v x = pairDensity u v y := by
    rw [h, pairDensity_neg]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with rfl | rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with rfl | rfl
  · rw [e (-b + d * w) (b - d * w) (by ring)]
  · rw [e (-b + -D * w) (b + D * w) (by ring), show b + -D * w = b - D * w by ring, add_comm]
  · rw [e (-B + d * w) (B - d * w) (by ring), show - -B + d * w = B + d * w by ring, add_comm]
  · rw [e (-B + -D * w) (B + D * w) (by ring), show - -B + -D * w = B - D * w by ring]

/-- **Coefficients for one merged pair.** -/
theorem coefficients (hr : PlanarRecordLimit) (hk : PlanarKernelLimit) (ha0 : ∀ i, a i ≠ 0)
    (hb : LinearIndependent ℝ fun j : Fin 3 => a j.succ)
    (h1 : 1 < reciprocalOpening (a 0) (a 1)) (h2 : reciprocalOpening (a 0) (a 1) < 2) {R : ℝ}
    (hR : 0 < R)
    (hRs : R ^ 2 = ‖a 0 + a 1‖ ^ 2 * (‖a 2‖ ^ 2 * ‖a 3‖ ^ 2) / (4 * gramMinor (a 2) (a 3)))
    (hother : ∀ σ ∉ pairOrders,
      (∃ B : EnclosingBall fun l : Fin (3 + 1) => orderPoint a σ l, B.radius ≤ R) ∧
        EvenOrder a R σ) {F : ℝ → ℝ} (hF : AnalyticAt ℝ F 0) (hFm : Measurable F) {b₀ d₀ : ℝ}
    (hb₀ : b₀ ^ 2 * (gramMinor (a 0) (a 1) * gramMinor (a 2) (a 3) ^ 2) =
      (⟪a 2, a 3⟫ * crossMinor (a 0) (a 1) (a 2) (a 3)) ^ 2)
    (hd₀ : d₀ ^ 2 * (gramMinor (a 0) (a 1) * gramMinor (a 2) (a 3) ^ 2) =
      ‖a 2‖ ^ 2 * ‖a 3‖ ^ 2 * (gramMinor (a 0) (a 1) * gramMinor (a 2) (a 3) -
        crossMinor (a 0) (a 1) (a 2) (a 3) ^ 2))
    (hval : ∀ w, pairDensity (a 0) (a 1) (b₀ + d₀ * w) + pairDensity (a 0) (a 1) (b₀ - d₀ * w) =
      2 * F w) : ∃ κ : ℝ, 0 < κ ∧ ∀ c : ℕ → ℝ, (∀ J, ExpandsThrough (normalizedMoment a R) c J) →
        ∀ k : ℕ, c (2 * k + 1) = κ * ((-1) ^ k / (Nat.factorial k * (2 * R) ^ (2 * k)) *
          iteratedDeriv (2 * k) F 0) := by
  classical
  obtain ⟨e₀, he₀, p₂, p₃⟩ := exists_normal (V := Point) finrank_euclideanSpace_fin P.retained_minor
  have hm₁ := P.merged_minor
  have hm₂ := P.retained_minor
  have hs := Real.sqrt_pos.mpr hm₁
  have h01 : a 0 + a 1 = -(a 2 + a 3) := by
    rw [eq_neg_iff_add_eq_zero, ← P.sum]
    abel
  have pA : ⟪e₀, a 0 + a 1⟫ = 0 := by
    rw [h01, inner_neg_right, inner_add_right, p₂, p₃, add_zero, neg_zero]
  have hnon (i : Fin 4) : 0 < ‖a i‖ ^ 2 := by
    have := norm_pos_iff.mpr (ha0 i)
    positivity
  have h2' := hnon 2
  have h3' := hnon 3
  have he : Orthonormal ℝ (![e₀] : Fin 1 → Point) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i
    fin_cases j
    change ⟪e₀, e₀⟫ = 1
    rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have hlift (g : EuclideanSpace ℝ (Fin 1)) : lift ![e₀] g = g 0 • e₀ := by
    rw [lift, Fin.sum_univ_one]
    rfl
  have l₂ (g : EuclideanSpace ℝ (Fin 1)) : ⟪lift ![e₀] g, a 2⟫ = 0 := by
    rw [hlift, real_inner_smul_left, p₂, mul_zero]
  have l₃ (g : EuclideanSpace ℝ (Fin 1)) : ⟪lift ![e₀] g, a 3⟫ = 0 := by
    rw [hlift, real_inner_smul_left, p₃, mul_zero]
  -- the two limits
  obtain ⟨δ₁, E₁, A₁, γ₁, hδ₁, hE₁, hA₁, hγ₁, H₁⟩ := P.exists_side_limit hr hk h1 h2 true
  obtain ⟨δ₂, E₂, A₂, γ₂, hδ₂, hE₂, hA₂, hγ₂, H₂⟩ := P.exists_side_limit hr hk h1 h2 false
  let H : EuclideanSpace ℝ (Fin 1) → ℝ := fun g =>
    tripleLimit a true (lift ![e₀] g) + tripleLimit a false (lift ![e₀] g)
  set C₀ := ‖a 2‖ ^ 2 * ‖a 3‖ ^ 2 * (4 * √(gramMinor (a 0) (a 1))) with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  have hHF (g : EuclideanSpace ℝ (Fin 1)) : H g = C₀ * F (g 0 / R) := by
    set β := 2 * ⟪innerShift a true, a 0⟫ / √(gramMinor (a 0) (a 1)) with hβ
    set d := 2 * ⟪e₀, a 0⟫ * R / √(gramMinor (a 0) (a 1)) with hd
    have hsq := Real.sq_sqrt hm₁.le
    have eβ : β ^ 2 = b₀ ^ 2 := by
      have e1 := inner_shift_first P.sum hm₂
      have e2 : 2 * ⟪innerShift a true, a 0⟫ * gramMinor (a 2) (a 3) =
        ⟪a 2, a 3⟫ * crossMinor (a 0) (a 1) (a 2) (a 3) := e1
      rw [← e2] at hb₀
      rw [hβ, div_pow, hsq, div_eq_iff hm₁.ne']
      refine mul_right_cancel₀ (pow_pos hm₂ 2).ne' ?_
      linear_combination -hb₀
    have ed : d ^ 2 = d₀ ^ 2 := by
      have e1 := inner_normal_first (V := Point) finrank_euclideanSpace_fin P.sum hm₂ he₀ pA p₃
      rw [← e1] at hd₀
      have e7 : d₀ ^ 2 * (gramMinor (a 0) (a 1) * gramMinor (a 2) (a 3)) = ⟪e₀, a 0⟫ ^ 2 *
          (‖a 0 + a 1‖ ^ 2 * (‖a 2‖ ^ 2 * ‖a 3‖ ^ 2)) :=
        mul_right_cancel₀ hm₂.ne' (by linear_combination hd₀)
      rw [hd, div_pow, hsq, div_eq_iff hm₁.ne', mul_pow, hRs, mul_div_assoc',
        div_eq_iff (mul_pos four_pos hm₂).ne']
      linear_combination -4 * e7
    have e3 : 2 * ⟪innerShift a true + lift ![e₀] g, a 0⟫ / √(gramMinor (a 0) (a 1)) =
        β + d * (g 0 / R) := by
      rw [inner_add_left, hlift, real_inner_smul_left, hβ, hd]
      field_simp
    have e4 : 2 * ⟪innerShift a false + lift ![e₀] g, a 0⟫ / √(gramMinor (a 0) (a 1)) =
        -β + d * (g 0 / R) := by
      have e5 : innerShift a false = -innerShift a true := P.shift_false
      rw [e5, inner_add_left, inner_neg_left, hlift, real_inner_smul_left, hβ, hd]
      field_simp
    have e6 := density_sum (a 0) (a 1) eβ ed (g 0 / R)
    rw [hval] at e6
    simp only [H, tripleLimit, pairLimit]
    rw [e3, e4, hC₀]
    linear_combination (‖a 2‖ ^ 2 * ‖a 3‖ ^ 2 * (2 * √(gramMinor (a 0) (a 1)))) * e6
  set δ := min δ₁ δ₂ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hn (g : EuclideanSpace ℝ (Fin 1)) (hg : ‖g‖ ≤ δ) :
      ‖lift ![e₀] g‖ ≤ δ₁ ∧ ‖lift ![e₀] g‖ ≤ δ₂ := by
    rw [norm_lift he]
    exact ⟨hg.trans (min_le_left _ _), hg.trans (min_le_right _ _)⟩
  have hHb (g : EuclideanSpace ℝ (Fin 1)) (hg : ‖g‖ ≤ δ) : |H g| ≤ E₁ + E₂ :=
    (abs_add_le _ _).trans (add_le_add (H₁ _ (hn g hg).1 (l₂ g) (l₃ g)).1
      (H₂ _ (hn g hg).2 (l₂ g) (l₃ g)).1)
  have hHm : Measurable H := by
    rw [funext hHF]
    have h3 : Measurable fun g : EuclideanSpace ℝ (Fin 1) => g 0 / R :=
      (by fun_prop : Continuous fun g : EuclideanSpace ℝ (Fin 1) => g 0 / R).measurable
    exact (hFm.comp h3).const_mul C₀
  -- the orders
  have hdata (σ : Equiv.Perm (Fin 3)) : ∃ (B : EnclosingBall fun l : Fin (3 + 1) =>
      orderPoint a σ l) (κ γ : Fin 4) (E : ℕ → ℕ → ℝ), B.radius ≤ R ∧ OffParity 1 E ∧
        (∀ J, ∃ Λ : ℕ → ℝ, Moderate Λ ∧ ∀ᶠ m in atTop, ∀ N, InBlock J m N →
          |mesh N ^ 3 * ∑ g ∈ gapSet σ N, gapTerm a σ R m N g -
            (if σ ∈ pairOrders then mesh N ^ 1 * (tripleDensity a *
              (orderSeries B κ ![e₀] (longConfigs B γ) m ((mesh N ^ 2 : ℝ) : ℂ)).re) else 0) -
                E m N| ≤ Λ m * mesh N ^ (J + 1)) ∧
          (σ ∈ pairOrders → ∀ (m : ℕ) (ξ : Point), ⟪ξ, a 2⟫ = 0 → ⟪ξ, a 3⟫ = 0 →
            orderCompanion B κ (longConfigs B γ) m ξ =
              outerTerm (m ^ 2) (a 2) (a 3) (outerDrift a (outsideSign σ) ξ) (outsideSign σ) *
                pairSum a (m ^ 2) (innerShift a (outsideSign σ) + ξ)
                  (side (insideSign σ) (m ^ 2))) := by
    by_cases hσ : σ ∈ pairOrders
    · obtain ⟨B, κ, γ, E, g1, g2, g3, g4⟩ := P.exists_order_data hb he₀ p₂ p₃ hR.le hRs hσ
      refine ⟨B, κ, γ, E, g1.le, g2, fun J => ?_, fun _ => g4⟩
      simp only [if_pos hσ]
      exact g3 J
    · obtain ⟨⟨B, g1⟩, E, g2, g3⟩ := hother σ hσ
      refine ⟨B, 0, 0, E, g1, g2, fun J => ?_, fun h => absurd h hσ⟩
      simp only [if_neg hσ, sub_zero]
      exact g3 J
  choose B κ γ E hBR hE hseries hcomp using hdata
  have hlimit : ∀ᶠ m : ℕ in atTop, ∀ g : EuclideanSpace ℝ (Fin 1), ‖g‖ ≤ δ →
      |∑ σ ∈ pairOrders, orderCompanion (B σ) (κ σ) (longConfigs (B σ) (γ σ)) m (lift ![e₀] g) -
        H g| ≤ (A₁ + A₂) * Real.exp (-(min γ₁ γ₂ * (m : ℝ) ^ 2)) := by
    refine Eventually.of_forall fun m g hg => ?_
    rw [sum_congr rfl fun σ hσ => hcomp σ hσ m _ (l₂ g) (l₃ g), sum_products]
    have x₁ := (H₁ _ (hn g hg).1 (l₂ g) (l₃ g)).2 (m ^ 2)
    have x₂ := (H₂ _ (hn g hg).2 (l₂ g) (l₃ g)).2 (m ^ 2)
    have hm : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; rfl
    rw [hm] at x₁ x₂
    have z₁ := x₁.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left γ₁ γ₂) (sq_nonneg (m : ℝ))))) hA₁)
    have z₂ := x₂.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right γ₁ γ₂) (sq_nonneg (m : ℝ))))) hA₂)
    rw [add_mul]
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add z₁ z₂))
    congr 1
    simp only [H]
    ring
  have hD := P.density_pos
  have hbb (J : ℕ) := expandsThrough_lineMean (F := fun s => C₀ * F (s / R))
    ((hFm.comp (measurable_id.div_const R)).const_mul C₀) hHF hδ hHb
    (exists_scaled_taylor hF C₀ hR J) (tripleDensity a)
  refine ⟨tripleDensity a * C₀, by positivity, fun c hc k => ?_⟩
  have hcoef := coefficient_of_series (r := 1) B pairOrders κ
    (fun σ => truncated_longConfigs (B σ) (γ σ)) he hHm hδ hHb (add_nonneg hA₁ hA₂)
    (lt_min hγ₁ hγ₂) hlimit (E := fun m N => ∑ σ, E σ m N)
    (offParity_sum univ fun σ _ => hE σ) (u := normalizedMoment a R) (fun J => ?_) hc hbb k
  · rw [add_comm (2 * k) 1, hcoef, lineMoment_even]
    have h4 : (2 * R) ^ (2 * k) = 4 ^ k * R ^ (2 * k) := by
      rw [mul_pow, pow_mul 2 2 k]
      norm_num
    rw [h4]
    have h5 : (Nat.factorial (2 * k) : ℝ) ≠ 0 := by positivity
    field_simp
  · obtain ⟨C₃, m₃, hC₃, h3⟩ := exists_moment_sum_error (by rw [Fin.sum_univ_four]; exact P.sum)
      ha0 B hBR J
    choose Λ hΛ h4 using fun σ => hseries σ J
    refine ⟨fun m => C₃ + ∑ σ, Λ σ m, (moderate_const _).add (moderate_sum _ fun σ _ => hΛ σ), ?_⟩
    filter_upwards [eventually_ge_atTop m₃, eventually_all.mpr h4] with m hm h4 N hN
    have h5 : ∑ σ ∈ pairOrders, mesh N ^ 1 * (tripleDensity a * (orderSeries (B σ) (κ σ) ![e₀]
        (longConfigs (B σ) (γ σ)) m ((mesh N ^ 2 : ℝ) : ℂ)).re) = ∑ σ, if σ ∈ pairOrders then
          mesh N ^ 1 * (tripleDensity a * (orderSeries (B σ) (κ σ) ![e₀]
            (longConfigs (B σ) (γ σ)) m ((mesh N ^ 2 : ℝ) : ℂ)).re) else 0 := by
      rw [sum_ite_mem, univ_inter]
    rw [h5, add_mul, sum_mul, sub_sub]
    refine (abs_sub_le _ _ _).trans (add_le_add (h3 m hm N hN) ?_)
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
    rw [← sub_sub]
    exact h4 σ N hN

end TripleSteps

end HearingTetrahedra.LowContactFormula
