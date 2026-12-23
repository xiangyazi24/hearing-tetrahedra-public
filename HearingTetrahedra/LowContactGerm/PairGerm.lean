import HearingTetrahedra.LowContactGerm.CircleGerm
import HearingTetrahedra.LowContactGerm.TemplateUnique

/-!
# The product of two pair profiles on circles

The density of a pair with a positive dot is `Γ - U_ν` in one transverse
coordinate. The product of two such factors, in two coordinates with the angle
`χ`, has simple poles along the tangent lines at the distance of its smaller
real pole. The numerators there are the profiles with offset `d cos χ` and
scale `sin χ` of the opposite factor.
-/

noncomputable section

namespace HearingTetrahedra.LowContactGerm

open HearingTetrahedra.HeatPairs (wedgeKernel)
open Filter Set LowContact
open scoped Topology Real

/-- The density of a pair, in its transverse coordinate and up to its area. -/
def wallFactor (ν Γ : ℝ) (y : ℂ) : ℂ := Γ - complexKernel ν y

/-- The profile of a template at a real argument. -/
def Template.realProfile (T : Template) (t : ℝ) : ℝ :=
  (wedgeKernel T.nu (T.scale * t + T.offset) + wedgeKernel T.nu (T.scale * t - T.offset)) / 2

theorem Template.profile_ofReal (T : Template) (t : ℝ) : T.profile t = (T.realProfile t : ℝ) := by
  unfold Template.profile Template.realProfile
  push_cast
  rw [← complexKernel_ofReal, ← complexKernel_ofReal]
  push_cast
  rfl

theorem wallFactor_ofReal (ν Γ y : ℝ) :
    wallFactor ν Γ y = ((Γ - wedgeKernel ν y : ℝ) : ℂ) := by
  unfold wallFactor
  rw [complexKernel_ofReal]
  push_cast
  rfl

/-- The factor is even at real arguments. -/
theorem wallFactor_neg (ν Γ y : ℝ) : wallFactor ν Γ (-(y : ℂ)) = wallFactor ν Γ y := by
  unfold wallFactor
  rw [complexKernel_neg ν (by simp) (by simp)]

theorem wallFactor_analyticAt {ν : ℝ} (h1 : 1 < ν) (h2 : ν < 2) (Γ : ℝ) {y : ℝ}
    (hy : |y| < wedgePole ν) : AnalyticAt ℂ (wallFactor ν Γ) y :=
  analyticAt_const.sub (complexKernel_analyticAt_real h1 h2 hy)

/-- The kernel is negative between its poles. -/
theorem wedgeKernel_neg_of_abs_lt {ν y : ℝ} (h1 : 1 < ν) (h2 : ν < 2) (hy : |y| < wedgePole ν) :
    wedgeKernel ν y < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (sine_neg h1 h2))
    (denominator_pos_of_abs_lt h1 h2 hy)

/-- The numerator of the product at a pole of the first factor. -/
def numerator (d ν Γ δ : ℝ) (t : ℂ) : ℂ :=
  (((1 + d ^ 2) / 2 : ℝ) : ℂ) * wallFactor ν Γ (d * Real.cos δ - t * Real.sin δ)

theorem numerator_analyticAt {d ν Γ δ : ℝ} (h1 : 1 < ν) (h2 : ν < 2)
    (hδ : |d * Real.cos δ| < wedgePole ν) : AnalyticAt ℂ (numerator d ν Γ δ) 0 := by
  have h := wallFactor_analyticAt h1 h2 Γ hδ
  have l : AnalyticAt ℂ (fun t : ℂ => (d : ℂ) * Real.cos δ - t * Real.sin δ) 0 :=
    analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
  exact analyticAt_const.mul (AnalyticAt.comp (g := wallFactor ν Γ) (by simpa using h) l)

/-- The symmetric part of the numerator is a wall profile. -/
theorem numerator_even (d ν Γ χ t : ℝ) {δ : ℝ} (hδ : δ = χ ∨ δ = -χ) :
    ((numerator d ν Γ δ t).re + (numerator d ν Γ δ (-t)).re) / 2 =
      (1 + d ^ 2) / 2 * (Γ - (Template.mk (d * Real.cos χ) (Real.sin χ) ν).realProfile t) := by
  have key (s : ℝ) : (numerator d ν Γ δ (s : ℂ)).re =
      (1 + d ^ 2) / 2 * (Γ - wedgeKernel ν (d * Real.cos δ - s * Real.sin δ)) := by
    unfold numerator
    rw [show (d : ℂ) * (Real.cos δ : ℝ) - s * (Real.sin δ : ℝ) =
      ((d * Real.cos δ - s * Real.sin δ : ℝ) : ℂ) by push_cast; ring, wallFactor_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hev (y : ℝ) : wedgeKernel ν (-y) = wedgeKernel ν y := by
    have := complexKernel_neg ν (y := (y : ℂ)) (by simp) (by simp)
    rw [← Complex.ofReal_neg, complexKernel_ofReal, complexKernel_ofReal] at this
    exact_mod_cast this
  rw [← Complex.ofReal_neg, key, key]
  unfold Template.realProfile
  dsimp only
  have e := hev (Real.sin χ * t - d * Real.cos χ)
  rcases hδ with rfl | rfl
  · rw [← e, show d * Real.cos δ - t * Real.sin δ = -(Real.sin δ * t - d * Real.cos δ) by ring,
      show d * Real.cos δ - -t * Real.sin δ = Real.sin δ * t + d * Real.cos δ by ring]
    ring
  · rw [← e, Real.cos_neg, Real.sin_neg,
      show d * Real.cos χ - t * -Real.sin χ = Real.sin χ * t + d * Real.cos χ by ring,
      show d * Real.cos χ - -t * -Real.sin χ = -(Real.sin χ * t - d * Real.cos χ) by ring]
    ring

/-- The product near a point of tangency of the first factor. -/
private theorem product_pole {d ν ν' : ℝ} (Γ Γ' : ℝ) (h1 : 1 < ν) (h2 : ν < 2) (k1 : 1 < ν')
    (k2 : ν' < 2) (hd : wedgePole ν = d) {δ : ℝ} (hδ : |d * Real.cos δ| < wedgePole ν')
    {α θ₀ : ℝ} (hθ : Real.cos (θ₀ - α) = 1) :
    ∃ T, Tame T d θ₀ ∧ ∀ᶠ p : ℝ × ℝ in 𝓝[<] d ×ˢ 𝓝 θ₀,
      wallFactor ν Γ (p.1 * Real.cos (p.2 - α)) *
          wallFactor ν' Γ' (p.1 * Real.cos (p.2 - α + δ)) =
        numerator d ν' Γ' δ (p.1 * Real.sin (p.2 - α)) / (d - p.1 * Real.cos (p.2 - α)) +
          T p.1 p.2 := by
  have hdpos : 0 < d := hd ▸ pole_pos h1 h2
  have hs : Real.sin (θ₀ - α) = 0 := by
    have := Real.sin_sq_add_cos_sq (θ₀ - α)
    rw [hθ] at this
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have hc : Real.cos (θ₀ - α + δ) = Real.cos δ := by
    rw [Real.cos_add, hθ, hs]
    ring
  obtain ⟨g, hg, eg⟩ := complexKernel_pole h1 h2
  rw [hd] at hg eg
  have hf := wallFactor_analyticAt k1 k2 Γ' hδ
  obtain ⟨tdiv, ediv⟩ := tame_divided (w₀ := (d : ℂ)) (θ₀ := θ₀) hf
    (X := fun w θ => w * Real.cos (θ - α + δ))
    (Y := fun w θ => d * Real.cos δ - w * Real.sin (θ - α) * Real.sin δ)
    (by fun_prop) (by fun_prop) (fun θ => by fun_prop) (fun θ => by fun_prop)
    (by rw [hc]; push_cast; ring) (by rw [hs]; push_cast; ring)
  have tg : Tame (fun w θ => (Γ : ℂ) - g (w * Real.cos (θ - α))) (d : ℂ) θ₀ :=
    (tame_const (Γ : ℂ)).sub (tame_comp (g := g) (Φ := fun w θ => w * Real.cos (θ - α))
      (by simpa [hθ] using hg) (by fun_prop) fun θ => by fun_prop)
  have tf : Tame (fun w θ => wallFactor ν' Γ' (w * Real.cos (θ - α + δ))) (d : ℂ) θ₀ :=
    tame_comp (g := wallFactor ν' Γ') (Φ := fun w θ => w * Real.cos (θ - α + δ))
      (by rw [hc]; simpa using hf) (by fun_prop) fun θ => by fun_prop
  refine ⟨_, (tg.mul tf).sub ((tame_const
    ((((1 + d ^ 2) / 2 : ℝ) : ℂ) * (Real.cos δ : ℝ))).mul tdiv), ?_⟩
  have hlim : Tendsto (fun p : ℝ × ℝ => ((p.1 : ℂ), p.2)) (𝓝[<] d ×ˢ 𝓝 θ₀) (𝓝 ((d : ℂ), θ₀)) := by
    rw [nhds_prod_eq]
    exact ((Complex.continuous_ofReal.tendsto d).mono_left nhdsWithin_le_nhds).prodMap tendsto_id
  have ht : Tendsto (fun p : ℂ × ℝ => p.1 * Real.cos (p.2 - α)) (𝓝 ((d : ℂ), θ₀)) (𝓝 (d : ℂ)) := by
    have : Continuous fun p : ℂ × ℝ => p.1 * (Real.cos (p.2 - α) : ℂ) := by fun_prop
    simpa [hθ] using this.tendsto ((d : ℂ), θ₀)
  have hlt : ∀ᶠ p : ℝ × ℝ in 𝓝[<] d ×ˢ 𝓝 θ₀, 0 < p.1 ∧ p.1 < d := by
    have h1 : ∀ᶠ w in 𝓝[<] d, 0 < w ∧ w < d := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hdpos)] with w h1 h2
      exact ⟨h2, h1⟩
    exact (tendsto_fst (f := 𝓝[<] d) (g := 𝓝 θ₀)).eventually h1
  filter_upwards [hlim.eventually ediv, hlim.eventually (ht.eventually eg), hlt] with p q1 q2 q3
  have hlt' : p.1 * Real.cos (p.2 - α) < d := by
    have := Real.cos_le_one (p.2 - α)
    nlinarith
  have hne' : ((p.1 : ℂ) * (Real.cos (p.2 - α) : ℝ)) ≠ (d : ℂ) := by
    exact_mod_cast hlt'.ne
  have hne : (d : ℂ) - p.1 * (Real.cos (p.2 - α) : ℝ) ≠ 0 := sub_ne_zero.mpr hne'.symm
  have hne2 : (p.1 : ℂ) * (Real.cos (p.2 - α) : ℝ) - d ≠ 0 := sub_ne_zero.mpr hne'
  have q2' := q2 hne'
  have hadd : (p.1 : ℂ) * (Real.cos (p.2 - α + δ) : ℝ) -
      (d * Real.cos δ - p.1 * Real.sin (p.2 - α) * Real.sin δ) =
      -((d : ℂ) - p.1 * (Real.cos (p.2 - α) : ℝ)) * (Real.cos δ : ℝ) := by
    rw [Real.cos_add]
    push_cast
    ring
  rw [hadd] at q1
  have e1 : wallFactor ν Γ (p.1 * Real.cos (p.2 - α)) =
      (((1 + d ^ 2) / 2 : ℝ) : ℂ) / (d - p.1 * (Real.cos (p.2 - α) : ℝ)) +
        ((Γ : ℂ) - g (p.1 * Real.cos (p.2 - α))) := by
    unfold wallFactor
    rw [q2', show (d : ℂ) - p.1 * (Real.cos (p.2 - α) : ℝ) =
      -((p.1 : ℂ) * (Real.cos (p.2 - α) : ℝ) - d) by ring, div_neg]
    ring
  rw [e1]
  unfold numerator
  field_simp
  linear_combination (((1 + d ^ 2) / 2 : ℝ) : ℂ) * q1

/-- The product of the two factors, at a point of a circle. -/
def pairProduct (ν Γ : Fin 2 → ℝ) (χ w θ : ℝ) : ℂ :=
  wallFactor (ν 0) (Γ 0) (w * Real.cos θ) * wallFactor (ν 1) (Γ 1) (w * Real.cos (θ - χ))

/-- Between the walls the product is tame. -/
private theorem product_tame {ν Γ : Fin 2 → ℝ} (h1 : ∀ j, 1 < ν j) (h2 : ∀ j, ν j < 2) {χ w₀ θ₀ : ℝ}
    (a : |w₀ * Real.cos θ₀| < wedgePole (ν 0)) (b : |w₀ * Real.cos (θ₀ - χ)| < wedgePole (ν 1))
    (l : Filter (ℝ × ℝ)) :
    ∃ T, Tame T w₀ θ₀ ∧ ∀ᶠ p in l, pairProduct ν Γ χ p.1 p.2 = T p.1 p.2 := by
  refine ⟨_, (tame_comp (g := wallFactor (ν 0) (Γ 0)) (Φ := fun w θ => w * Real.cos θ)
    ?_ (by fun_prop) fun θ => by fun_prop).mul (tame_comp (g := wallFactor (ν 1) (Γ 1))
    (Φ := fun w θ => w * Real.cos (θ - χ)) ?_ (by fun_prop) fun θ => by fun_prop),
    Eventually.of_forall fun _ => rfl⟩
  · simpa using wallFactor_analyticAt (h1 0) (h2 0) (Γ 0) a
  · simpa using wallFactor_analyticAt (h1 1) (h2 1) (Γ 1) b

/-- The points of tangency: the walls at the smaller distance, on both sides. -/
abbrev Tangency (ν : Fin 2 → ℝ) (d : ℝ) : Type := {j : Fin 2 // wedgePole (ν j) = d} × Bool

/-- The template seen at a wall: the profile of the opposite factor. -/
def pairTemplate (ν : Fin 2 → ℝ) (d χ : ℝ) (j : Fin 2) : Template :=
  ⟨d * Real.cos χ, Real.sin χ, ν (1 - j)⟩

/-- The numerator of the first singular term of the circle mean of two pair profiles. -/
def pairNumerator (ν Γ : Fin 2 → ℝ) (d χ t : ℝ) : ℝ := by
  classical
  exact ∑ i : Tangency ν d,
    (1 + d ^ 2) / 2 * (Γ (1 - i.1) - (pairTemplate ν d χ i.1).realProfile t)

open Classical in
/-- **The germ at the first wall for two complementary pairs.** -/
theorem pair_hasWallGerm {R : ℝ} {c : ℕ → ℝ} {ν Γ : Fin 2 → ℝ} (h1 : ∀ j, 1 < ν j)
    (h2 : ∀ j, ν j < 2) (hΓ : ∀ j, 0 < Γ j) {χ d : ℝ} (hs : 0 < Real.sin χ) (hd : 0 < d)
    (h0 : wedgePole (ν 0) = d) (hle : ∀ j, d ≤ wedgePole (ν j))
    (hmean : MeanGerm R c (circleMean (pairProduct ν Γ χ))) :
    HasWallGerm R c d (circleMean (pairProduct ν Γ χ) 0) (pairNumerator ν Γ d χ) := by
  have hc : |Real.cos χ| < 1 := by
    rw [abs_lt]
    have := Real.sin_sq_add_cos_sq χ
    constructor <;> nlinarith
  have hoff (j : Fin 2) : |d * Real.cos χ| < wedgePole (ν j) := by
    rw [abs_mul, abs_of_pos hd]
    nlinarith [hle j, abs_nonneg (Real.cos χ)]
  let α : Tangency ν d → ℝ := fun i => (if i.1.1 = 0 then 0 else χ) + if i.2 then π else 0
  let δ : Fin 2 → ℝ := fun j => if j = 0 then -χ else χ
  have hδ (j : Fin 2) : δ j = χ ∨ δ j = -χ := by
    by_cases h : j = 0
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  have hδc (j : Fin 2) : Real.cos (δ j) = Real.cos χ := by
    rcases hδ j with h | h <;> rw [h]
    exact Real.cos_neg χ
  have hflip (ν Γ w x : ℝ) : wallFactor ν Γ (w * Real.cos (x - π)) = wallFactor ν Γ (w * Real.cos x) := by
    rw [Real.cos_sub_pi, show (w : ℂ) * ((-Real.cos x : ℝ) : ℂ) = -((w * Real.cos x : ℝ) : ℂ) by
      push_cast; ring, wallFactor_neg]
    push_cast
    rfl
  have hform (i : Tangency ν d) (w θ : ℝ) : pairProduct ν Γ χ w θ =
      wallFactor (ν i.1) (Γ i.1) (w * Real.cos (θ - α i)) *
        wallFactor (ν (1 - i.1)) (Γ (1 - i.1)) (w * Real.cos (θ - α i + δ i.1)) := by
    obtain ⟨⟨j, hj⟩, b⟩ := i
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hj2 with rfl | rfl
    · cases b
      · simp only [α, δ, if_true, Bool.false_eq_true, if_false, add_zero, sub_zero]
        rfl
      · simp only [α, δ, if_true, zero_add]
        rw [hflip, show θ - π + -χ = θ - χ - π by ring, hflip]
        rfl
    · cases b
      · simp only [α, δ, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false, Bool.false_eq_true,
          add_zero, sub_add_cancel]
        exact mul_comm _ _
      · simp only [α, δ, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false, if_true]
        rw [show θ - (χ + π) = θ - χ - π by ring, hflip, show θ - χ - π + χ = θ - π by ring, hflip]
        exact mul_comm _ _
  refine hasWallGerm_of_poles hd hmean (fun w θ => ?_) (fun w θ => ?_) α
    (fun i => numerator d (ν (1 - i.1)) (Γ (1 - i.1)) (δ i.1)) (fun i => ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold pairProduct
    rw [show θ + 2 * π - χ = θ - χ + 2 * π by ring, Real.cos_add_two_pi, Real.cos_add_two_pi]
  · unfold pairProduct
    rw [show θ - π - χ = θ - χ - π by ring, Real.cos_sub_pi, Real.cos_sub_pi]
    congr 2 <;> push_cast <;> ring
  · exact numerator_analyticAt (h1 _) (h2 _) (by rw [hδc]; exact hoff _)
  · -- Distinct points of tangency have distinct directions.
    rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩ hij
    have hc1 := (abs_lt.mp hc).1
    have hc2 := (abs_lt.mp hc).2
    have hi2 : i = 0 ∨ i = 1 := by omega
    have hj2 : j = 0 ∨ j = 1 := by omega
    have ne1 : (1 : Fin 2) ≠ 0 := by decide
    have key (x : ℝ) (hx : x = -1 ∨ x = Real.cos χ ∨ x = -Real.cos χ) : x ≠ 1 := by
      rcases hx with h | h | h <;> intro h' <;> linarith
    have shift (x : ℝ) : Real.cos (-x) = Real.cos x := Real.cos_neg x
    rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl <;> cases a <;> cases b <;>
      first
        | exact absurd rfl hij
        | (apply key
           simp only [α, if_true, if_neg ne1, Bool.false_eq_true, if_false, zero_add, add_zero])
    · exact Or.inl (by rw [zero_sub, shift, Real.cos_pi])
    · exact Or.inl (by rw [sub_zero, Real.cos_pi])
    · exact Or.inr (Or.inl (by rw [zero_sub, shift]))
    · exact Or.inr (Or.inr (by rw [zero_sub, shift, Real.cos_add_pi]))
    · exact Or.inr (Or.inr (by rw [Real.cos_pi_sub]))
    · exact Or.inr (Or.inl (by rw [show π - (χ + π) = -χ by ring, shift]))
    · exact Or.inr (Or.inl (by rw [sub_zero]))
    · exact Or.inr (Or.inr (by rw [Real.cos_sub_pi]))
    · exact Or.inr (Or.inr (by rw [sub_zero, Real.cos_add_pi]))
    · exact Or.inr (Or.inl (by rw [add_sub_cancel_right]))
    · exact Or.inl (by rw [show χ - (χ + π) = -π by ring, shift, Real.cos_pi])
    · exact Or.inl (by rw [add_sub_cancel_left, Real.cos_pi])
  · intro i θ₀ hθ
    obtain ⟨T, hT, eT⟩ := product_pole (Γ i.1) (Γ (1 - i.1)) (h1 i.1) (h2 i.1) (h1 (1 - i.1))
      (h2 (1 - i.1)) i.1.2 (δ := δ i.1) (by rw [hδc]; exact hoff _) hθ
    exact ⟨T, hT, eT.mono fun p hp => by rw [hform i, hp]⟩
  · intro θ₀ hθ
    have side (j : Fin 2) (φ : ℝ) (hφ : φ = if j = 0 then 0 else χ) :
        |d * Real.cos (θ₀ - φ)| < wedgePole (ν j) := by
      rw [abs_mul, abs_of_pos hd]
      rcases (hle j).lt_or_eq with hlt | heq
      · nlinarith [Real.abs_cos_le_one (θ₀ - φ), abs_nonneg (Real.cos (θ₀ - φ))]
      · rw [← heq]
        have a1 := hθ ⟨⟨j, heq.symm⟩, false⟩
        have a2 := hθ ⟨⟨j, heq.symm⟩, true⟩
        simp only [α, Bool.false_eq_true, if_false, if_true, add_zero, ← hφ] at a1 a2
        rw [← sub_sub, Real.cos_sub_pi] at a2
        have : |Real.cos (θ₀ - φ)| < 1 := by
          refine lt_of_le_of_ne (Real.abs_cos_le_one _) fun h => ?_
          rcases abs_cases (Real.cos (θ₀ - φ)) with ⟨h', -⟩ | ⟨h', -⟩
          · exact a1 (h'.symm.trans h)
          · exact a2 (h'.symm.trans h)
        nlinarith
    have s0 := side 0 0 (by simp)
    rw [sub_zero] at s0
    exact product_tame h1 h2 s0 (side 1 χ (by simp)) _
  · intro w₀ hw₀ θ₀
    have hw : |w₀| < d := abs_lt.mpr hw₀
    have side (j : Fin 2) (φ : ℝ) : |w₀ * Real.cos φ| < wedgePole (ν j) := by
      rw [abs_mul]
      nlinarith [Real.abs_cos_le_one φ, abs_nonneg (Real.cos φ), abs_nonneg w₀, hle j]
    exact product_tame h1 h2 (side 0 θ₀) (side 1 (θ₀ - χ)) _
  · refine Eventually.of_forall fun t => ?_
    unfold pairNumerator
    refine Finset.sum_congr (by congr) fun i _ => ?_
    exact (numerator_even d _ _ χ t (hδ i.1)).symm
  · unfold pairNumerator
    refine (Finset.sum_pos (fun i _ => ?_) ⟨⟨⟨0, h0⟩, true⟩, Finset.mem_univ _⟩).ne'
    refine mul_pos (by positivity) (sub_pos.mpr (lt_trans ?_ (hΓ _)))
    have a := wedgeKernel_neg_of_abs_lt (h1 (1 - i.1)) (h2 (1 - i.1)) (hoff (1 - i.1))
    have b := wedgeKernel_neg_of_abs_lt (y := -(d * Real.cos χ)) (h1 (1 - i.1)) (h2 (1 - i.1))
      (by rw [abs_neg]; exact hoff (1 - i.1))
    unfold Template.realProfile pairTemplate
    dsimp only
    rw [mul_zero, zero_add, zero_sub]
    linarith

end HearingTetrahedra.LowContactGerm
