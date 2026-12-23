import HearingTetrahedra.HeatPairs.GermDataKernel
import HearingTetrahedra.InsertionGerm.ExchangedOrders
import HearingTetrahedra.InsertionGerm.PairLimit
import HearingTetrahedra.InsertionGerm.TriangleMass
import Mathlib.Geometry.Euclidean.Triangle

/-!
# The drift sums of exchanged orders in terms of the wedge kernel

The two-sided record integral of a pair is an explicit function of the angles of the pair and of
its drift.  The statement of this value is an explicit hypothesis.  Under this hypothesis the sum of
the drift sums of two exchanged orders tends to the wedge kernel at an affine function of the drift.
-/

noncomputable section

open Finset MeasureTheory Module Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw HeatPairs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The reciprocal opening of the wedge of a pair. -/
def pairOpening (x y : V) : ℝ := π / (π - angle x y)

/-- The angular value of a pair at its bisector. -/
def bisectorValue (x y : V) : ℝ :=
  pairOpening x y * sin (π * pairOpening x y) /
    (cos (2 * pairOpening x y * (π / 2 - angle x (x + y))) - cos (π * pairOpening x y))

/-- The opening is symmetric in the pair. -/
theorem pairOpening_comm (x y : V) : pairOpening x y = pairOpening y x := by
  rw [pairOpening, pairOpening, angle_comm]

/-- The two angles at the sum of two vectors add up to the angle of the vectors. -/
theorem angle_add_angle_sum {x y : V} (hy : y ≠ 0) :
    angle x (x + y) + angle y (x + y) = angle x y :=
  (angle_eq_angle_add_add_angle_add x hy).symm

/-- The value at the bisector is symmetric in the pair. -/
theorem bisectorValue_comm {x y : V} (hy : y ≠ 0) (h : angle x y < π) :
    bisectorValue x y = bisectorValue y x := by
  have h1 := angle_add_angle_sum (x := x) hy
  have h2 : π - angle x y ≠ 0 := (sub_pos.mpr h).ne'
  have h3 : 2 * pairOpening x y * (π / 2 - angle y (x + y)) =
      2 * π - 2 * pairOpening x y * (π / 2 - angle x (x + y)) := by
    have h4 : pairOpening x y * (π - angle x y) = π := by
      rw [pairOpening, div_mul_cancel₀ _ h2]
    linear_combination -(2 * pairOpening x y) * h1 + 2 * h4
  rw [bisectorValue, bisectorValue, pairOpening_comm y x, add_comm y x, h3, cos_two_pi_sub]

/-- The cotangent of the opening of a pair. -/
theorem inner_div_sqrt_gram {x y : V} (h : 0 < gram x y) :
    ⟪x, y⟫ / √(gram x y) = -cot (π - angle x y) := by
  have h1 := sin_angle_mul_norm_mul_norm x y
  have h2 := cos_angle_mul_norm_mul_norm x y
  have h3 : ⟪x, x⟫ * ⟪y, y⟫ - ⟪x, y⟫ * ⟪x, y⟫ = gram x y := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, gram]
    ring
  rw [h3] at h1
  have h4 : 0 < √(gram x y) := Real.sqrt_pos.mpr h
  have h5 : ‖x‖ * ‖y‖ ≠ 0 := fun h6 => by
    rw [h6, mul_zero] at h1
    exact h4.ne h1
  rw [cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub, neg_div, neg_neg, ← h1, ← h2,
    mul_div_mul_right _ _ h5]

variable [FiniteDimensional ℝ V]

/-- **The value of the two-sided record integral of a pair.**  At a critical drift at which both
labels have negative exponents, the record integral is twice the area of the pair times the
difference of the angular values at the bisector and at the direction of the drift. -/
def PairMomentValue (x y : V) : Prop :=
  ∀ w : V, 2 * ⟪w, x + y⟫ + ‖x + y‖ ^ 2 = 0 → stepExponent x w < 0 → stepExponent y w < 0 →
    pairMoment x y w = 2 * √(gram x y) * (bisectorValue x y -
      wedgeKernel (pairOpening x y) ((stepExponent y w + ⟪x, y⟫) / √(gram x y)))

variable {n : ℕ} {a : Fin (n + 1) → V} {σ τ : Equiv.Perm (Fin n)}

/-- **The limit of the drift sums of two exchanged orders**, if the exceptional point of the first
order lies on the sphere and the one of the second order lies inside. -/
theorem exists_exchange_limit (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) (hV : finrank ℝ V = n)
    (hsingle : ∀ i, SingleRate (a i))
    {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k} (S : SingleGap B)
    {B' : EnclosingBall fun k : Fin (n + 1) => orderPoint a τ k} (S' : SingleGap B')
    {l₀ p q : Fin (n + 1)} (h : IsExchange σ τ l₀ p q) (hS : S.gap₀ = l₀) (hS' : S'.gap₀ = l₀)
    (hr : B'.radius = B.radius) (hslack : B.slack l₀ = 0) (hslack' : B'.slack l₀ ≠ 0)
    (hpair : PairSumRate (a p) (a q)) (hvalue : PairMomentValue (a p) (a q)) :
    ∃ C κ ε : ℝ, 0 ≤ C ∧ 0 < κ ∧ 0 < ε ∧ ∀ (m : ℕ) (l : ℝ), 0 < l → l ≤ ε →
      l ^ 2 * |S.frame.driftSum B m l + S'.frame.driftSum B' m (-l) -
        (∏ i ∈ (univ.erase p).erase q, ‖a i‖ ^ 2) *
          (2 * √(gram (a p) (a q)) * (bisectorValue (a p) (a q) -
            wedgeKernel (pairOpening (a p) (a q))
              ((⟪a p, a q⟫ - 2 * l * S.frame.height) / √(gram (a p) (a q)))))| ≤
                C * Real.exp (-(κ * (m : ℝ) ^ 2)) := by
  obtain ⟨cut, g₀, d, F, hc, hw₀, hw⟩ := S
  obtain ⟨cut', g₀', d', F', hc', hw₀', hw'⟩ := S'
  dsimp only at hS hS' ⊢
  subst hS
  have hS'' := hS'.symm
  subst hS''
  let S : SingleGap B := ⟨cut, g₀, d, F, hc, hw₀, hw⟩
  let S' : SingleGap B' := ⟨cut', g₀, d', F', hc', hw₀', hw'⟩
  have hdrift := h.pairDrift_eq B B' hw₀ hw₀' hw hw' hr
  obtain ⟨hnormal, hheight⟩ := h.normal_eq ha hb hV F F'
  obtain ⟨C, κ, ε, hC, hκ, hε, h1⟩ :=
    exists_pair_limit ha hsingle S S' h.first h.second hdrift hnormal hslack' hpair
  have hH : 0 < F.height := F.height_pos
  have hs' : 0 < B'.slack g₀ := (B'.slack_nonneg _).lt_of_ne' hslack'
  refine ⟨C, κ, min ε (B'.slack g₀ / (4 * F.height)), hC, hκ, lt_min hε (by positivity),
    fun m l hl hle => ?_⟩
  have h2 := h1 m l hl (hle.trans (min_le_left _ _))
  have hl2 : 4 * F.height * l ≤ B'.slack g₀ := by
    have h3 := hle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  obtain ⟨hy, hcrit⟩ := F.stepExponent_pair ha B hw h.first l
  obtain ⟨hx, -⟩ := F'.stepExponent_pair ha B' hw' h.second (-l)
  rw [hdrift, hnormal, hheight, smul_neg, neg_smul, neg_neg] at hx
  rw [hslack] at hy
  have hHl : 0 < F.height * l := mul_pos hH hl
  have h3 := hvalue (pairDrift B g₀ + l • F.normal) hcrit (by rw [hx]; linarith)
    (by rw [hy]; linarith)
  have h4 : stepExponent (a q) (pairDrift B g₀ + l • F.normal) + ⟪a p, a q⟫ =
      ⟪a p, a q⟫ - 2 * l * F.height := by
    rw [hy]
    ring
  rw [h4] at h3
  rw [← h3]
  exact h2

end HearingTetrahedra.InsertionGerm
