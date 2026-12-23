import HearingTetrahedra.InsertionGerm.DiameterBalls
import HearingTetrahedra.InsertionGerm.DoubleExpansion
import HearingTetrahedra.InsertionGerm.OrientationLimit

/-!
# The germ of a diameter with two neighbours on the sphere

All six orders have maximal radius and two vanishing weights.  The odd part of each order is half of
the sum of the parts in which one of the exceptional gaps runs over the full line.  These parts form
two pairs of exchanged orders for each of the two neighbours.  The germ is therefore the sum of two
insertion profiles of half weight.
-/

noncomputable section

open Filter Finset InnerProductGeometry MeasureTheory
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw TetraGram CumulativeOrders ContactTypes HeatPairs

/-- The exchange of the two neighbours, as a relabelling. -/
def neighbourSwap (r : Bool) : Equiv.Perm (Fin (3 + 1)) := if r then Equiv.swap 1 2 else 1

/-- The order with a given separate neighbour, inner gap and contact. -/
def contactOrder : Bool → Bool → Bool → Equiv.Perm (Fin 3)
  | false, false, true => finRotate 3
  | false, false, false => Equiv.swap 0 2
  | false, true, true => Equiv.swap 1 2
  | false, true, false => 1
  | true, false, true => Equiv.swap 1 2
  | true, false, false => (finRotate 3).symm
  | true, true, true => finRotate 3
  | true, true, false => Equiv.swap 0 1

/-- The orders with an inner gap whose other inner point lies on the sphere. -/
def ContactIndex : Type := {x : Equiv.Perm (Fin 3) × Bool // farLabel x.1 x.2 ≠ 2}

/-- There are finitely many such orders. -/
instance : Fintype ContactIndex := inferInstanceAs (Fintype (Subtype _))

/-- Such orders can be compared. -/
instance : DecidableEq ContactIndex := inferInstanceAs (DecidableEq (Subtype _))

/-- The enumeration of these orders. -/
def contactIndex (p : (Bool × Bool) × Bool) : ContactIndex :=
  ⟨(contactOrder p.1.1 p.1.2 p.2, p.1.2), by revert p; decide⟩

/-- The enumeration is bijective. -/
theorem contactIndex_bijective : Function.Bijective contactIndex := by decide

/-- The far label is the separate neighbour. -/
theorem farLabel_contactOrder (r b c : Bool) :
    (farLabel (contactOrder r b c) b).succ = neighbourSwap r 1 := by
  revert r b c
  decide

/-- The label at the inner gap for the order with contact. -/
theorem farLabel_contact (r b : Bool) :
    farLabel (contactOrder r b true) (!b) ≠ 2 := by
  revert r b
  decide

/-- The label at the inner gap for the order without contact. -/
theorem farLabel_interior (r b : Bool) :
    farLabel (contactOrder r b false) (!b) = 2 := by
  revert r b
  decide

/-- **The orders with and without contact are exchanged.** -/
theorem isExchange_contact (r b : Bool) :
    IsExchange (contactOrder r b true) (contactOrder r b false) (innerGap b)
      (neighbourSwap r (if b then 3 else 2)) (neighbourSwap r (if b then 2 else 3)) := by
  cases r <;> cases b <;>
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩

variable {v : Fin 4 → Point} {σ : Equiv.Perm (Fin 4)}

/-- The labelling with a given separate neighbour. -/
def neighbourLabelling (σ : Equiv.Perm (Fin 4)) (r : Bool) : Equiv.Perm (Fin 4) :=
  if r then (Equiv.swap 1 2).trans σ else σ

/-- The steps of the two labellings. -/
theorem labelledStep_neighbourSwap (v : Fin 4 → Point) (σ : Equiv.Perm (Fin 4)) (r : Bool)
    (j : Fin 4) : labelledStep v σ (neighbourSwap r j) =
      labelledStep v (neighbourLabelling σ r) j := by
  cases r <;> rfl

/-- The positions of the labels relative to the sphere over the first label. -/
theorem excess_labelledStep (hv : AffineIndependent ℝ v) (hσ : AcuteSingletonLabelling v σ)
    (i : Fin 3) : excessOf (labelledStep v σ) i.succ ≤ 0 ∧
      (excessOf (labelledStep v σ) i.succ = 0 ↔ i ≠ 2) := by
  have hV := volume_pos v hv
  set c := (3 * TetraGram.volume v)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have h1 (j : Fin 4) : excessOf (labelledStep v σ) j =
      c ^ 2 * (‖steps v (σ j)‖ ^ 2 + ⟪steps v (σ 0), steps v (σ j)⟫) := by
    rw [excessOf, labelledStep_eq, labelledStep_eq, norm_smul, real_inner_smul_left,
      real_inner_smul_right, Real.norm_of_nonneg hc0.le]
    ring
  obtain ⟨h2, h3, h4⟩ := hσ
  fin_cases i
  · change excessOf _ 1 ≤ 0 ∧ (excessOf _ 1 = 0 ↔ _)
    rw [h1, h2, mul_zero]
    simp
  · change excessOf _ 2 ≤ 0 ∧ (excessOf _ 2 = 0 ↔ _)
    rw [h1, h3, mul_zero]
    simp
  · change excessOf _ 3 ≤ 0 ∧ (excessOf _ 3 = 0 ↔ _)
    have h5 : excessOf (labelledStep v σ) 3 < 0 := by
      rw [h1]
      exact mul_neg_of_pos_of_neg (by positivity) h4
    exact ⟨h5.le, fun h => absurd h h5.ne, fun h => absurd rfl h⟩

/-- The radius of the ball over the first label is the cumulative radius. -/
theorem radius_labelledStep (hv : AffineIndependent ℝ v) (hσ : AcuteSingletonLabelling v σ) :
    ‖labelledStep v σ 0‖ / 2 = Rigidity.cumulativeRadius v := by
  have hV := volume_pos v hv
  have hr : rawMaximum v = ‖steps v (σ 0)‖ / 2 := by
    refine cumulativeRadius_of_singleton hv σ fun i => ?_
    fin_cases i
    · exact hσ.1.le
    · exact hσ.2.1.le
    · exact hσ.2.2.le
  change _ = rawMaximum v / (3 * TetraGram.volume v)
  rw [hr, labelledStep_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- **The germ of a diameter with two neighbours on the sphere**, from the value of the two-sided
record integral of a pair and the rates of the sums over the relative places. -/
theorem acuteSingletonGermFormula_of_pair (hsingle : ∀ x : Point, x ≠ 0 → SingleRate x)
    (hrate : ∀ x y : Point, 0 < gram x y → PairSumRate x y)
    (hvalue : ∀ x y : Point, 0 < gram x y → PairMomentValue x y) :
    AcuteSingletonGermFormula := by
  classical
  intro v c hv hC hc
  obtain ⟨σ, hσ⟩ := acuteSingletonLabelling_of_singleton hC
  refine ⟨σ, hσ, ?_⟩
  have hg (r : Bool) : InsertionGeometry v (neighbourLabelling σ r) := by
    obtain ⟨h1, h2⟩ := insertionGeometry_of_acuteSingleton hv hσ
    cases r
    · exact h1
    · exact h2
  have hR := (hg false).radius_pos hv
  have ha := sum_labelledStep hv σ
  have hb := linearIndependent_labelledStep hv σ
  have hex := excess_labelledStep hv hσ
  let B : ∀ τ : Equiv.Perm (Fin 3), EnclosingBall fun k : Fin (3 + 1) =>
    orderPoint (labelledStep v σ) τ k := diameterBall ha fun i => (hex i).1
  have hrad (τ) : (B τ).radius = Rigidity.cumulativeRadius v := radius_labelledStep hv hσ
  have hD (τ : Equiv.Perm (Fin 3)) (b : Bool) :
      DoubleGap (B τ) 0 3 (innerGap b) (innerGap !b) := doubleGap_diameterBall ha _ τ b
  have hslack (τ : Equiv.Perm (Fin 3)) (b : Bool) :
      (B τ).slack (innerGap !b) = 0 ↔ farLabel τ b ≠ 2 := by
    rw [← (hex _).2, ← neg_eq_zero (a := excessOf _ _)]
    exact Eq.congr_left (slack_innerGap ha _ τ b)
  choose F hF using fun x : Equiv.Perm (Fin 3) × Bool =>
    (hD x.1 x.2).exists_frame ha hb (by simp)
  have hcut (b : Bool) : (0 : Fin (3 + 1)) ≠ innerGap b := by
    revert b
    decide
  let S (x : ContactIndex) : SingleGap (B x.1.1) :=
    { cut := 0
      gap₀ := innerGap x.1.2
      dim := 2
      frame := F x.1
      cut_ne := hcut _
      weight_gap := (hD x.1.1 x.1.2).weight_left
      slack_zero := fun l hl => by
        rcases (hD x.1.1 x.1.2).cover l with rfl | rfl | rfl | rfl
        · exact (B _).slack_eq_zero (hD x.1.1 x.1.2).weight_cut
        · exact (B _).slack_eq_zero (hD x.1.1 x.1.2).weight_full
        · exact absurd rfl hl
        · exact (hslack _ _).mpr x.2 }
  let ε : ContactIndex → ℝ := fun x => if (B x.1.1).slack (S x).gap₀ = 0 then 1 else -1
  have hε (x) : NormalFrame.IsSide (B x.1.1) (S x).gap₀ (ε x) := by
    by_cases h : (B x.1.1).slack (S x).gap₀ = 0
    · exact Or.inl (if_pos h)
    · exact Or.inr ⟨if_neg h, h⟩
  let e : (Bool × Bool) × Bool ≃ ContactIndex := Equiv.ofBijective _ contactIndex_bijective
  have hinner (r b c : Bool) : (B (contactOrder r b c)).slack (innerGap b) = 0 ↔
      farLabel (contactOrder r b c) (!b) ≠ 2 := by
    rw [← hslack, Bool.not_not]
  have hε₁ (p) : ε (e (p, true)) = 1 :=
    if_pos ((hinner p.1 p.2 true).mpr (farLabel_contact _ _))
  have hε₂ (p) : ε (e (p, false)) = -1 :=
    if_neg fun h => (hinner p.1 p.2 false).mp h (farLabel_interior _ _)
  -- the odd parts of the orders
  have hodd (i : ℕ) : ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ ∀ m ≥ m₀,
      OddApprox (2 * i + 1) m (Λ m)
        (fun j => ∑ x, (1 / 2 : ℝ) * (S x).meshCoeff (i + 1) m j) fun N =>
          ∑ τ, mesh N ^ 3 * ∑ g ∈ gapSet τ N,
            gapTerm (labelledStep v σ) τ (Rigidity.cumulativeRadius v) m N g := by
    choose Λ m₀ hΛ h1 using fun τ : Equiv.Perm (Fin 3) =>
      (hD τ false).exists_oddApprox ha hb (by simp) (F (τ, false)) (hF (τ, false))
        (F (τ, true)) (hF (τ, true)) i
    refine ⟨fun m => ∑ τ, Λ τ m, univ.sup m₀, moderate_sum _ fun τ _ => hΛ τ, fun m hm => ?_⟩
    have h2 := oddApprox_sum univ fun τ _ => h1 τ m ((Finset.le_sup (mem_univ τ)).trans hm)
    simp only [hrad] at h2
    have h3 (j : ℕ) : ∑ x, (1 / 2 : ℝ) * (S x).meshCoeff (i + 1) m j =
        ∑ τ, ((if (B τ).slack (innerGap !false) = 0 then 1 / 2 else 0) *
          (F (τ, false)).meshCoeff (B τ) (i + 1) m j +
            (if (B τ).slack (innerGap false) = 0 then 1 / 2 else 0) *
              (F (τ, true)).meshCoeff (B τ) (i + 1) m j) := by
      let φ : Equiv.Perm (Fin 3) × Bool → ℝ := fun x =>
        1 / 2 * (F x).meshCoeff (B x.1) (i + 1) m j
      have h4 : ∑ x, (1 / 2 : ℝ) * (S x).meshCoeff (i + 1) m j =
          ∑ x ∈ univ.filter fun x : Equiv.Perm (Fin 3) × Bool => farLabel x.1 x.2 ≠ 2, φ x :=
        (Finset.sum_subtype _ (fun x => by simp) φ).symm
      rw [h4, sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun τ _ => ?_
      have h5 := hslack τ true
      rw [Bool.not_true] at h5
      rw [Fintype.sum_bool, add_comm]
      simp only [hslack τ false, h5, φ, ite_mul, zero_mul]
    rw [funext h3]
    exact h2
  -- the limits of the pairs
  have hm (r b c : Bool) : planeMass (F (contactOrder r b c, b)).dir = Real.pi /
      √(gram (labelledStep v (neighbourLabelling σ r) 0)
        (labelledStep v (neighbourLabelling σ r) 1)) := by
    have h0 : labelledStep v σ 0 = labelledStep v (neighbourLabelling σ r) 0 := by
      cases r <;> rfl
    have h1 : labelledStep v σ (farLabel (contactOrder r b c) b).succ =
        labelledStep v (neighbourLabelling σ r) 1 := by
      rw [farLabel_contactOrder, labelledStep_neighbourSwap]
    rw [← h0, ← h1]
    refine planeMass_innerGap ha (F (contactOrder r b c, b)) (hcut b) ?_
    rw [h0, h1]
    exact gram_retained_pos hv _
  choose C κ δ hC hκ hδ h1 using fun p : Bool × Bool =>
    exists_orientation_limit hv (hg p.1) ha hb (labelledStep_neighbourSwap v σ p.1)
      (fun i => hsingle _ (labelledStep_ne_zero hv σ i)) hrate hvalue (S (e (p, true)))
      (S (e (p, false))) (l₀ := innerGap p.2) (by
        obtain ⟨r, b⟩ := p
        cases b
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩) (isExchange_contact p.1 p.2) rfl rfl (hm p.1 p.2 true)
      (hm p.1 p.2 false) rfl ((hinner p.1 p.2 true).mpr (farLabel_contact _ _))
      fun h => (hinner p.1 p.2 false).mp h (farLabel_interior _ _)
  obtain ⟨p₁, hp₁⟩ := Finite.exists_min κ
  obtain ⟨p₂, hp₂⟩ := Finite.exists_min δ
  choose E h hE hE' hh hprof δ₀ hδ₀ h2 using fun r : Bool =>
    exists_profile_split ((hg r).values hv (one_half_pos (α := ℝ))).centered hR
  have hprofile : (fun w => h false w + h true w) =ᶠ[𝓝[≠] 0] fun w =>
      (insertionTerm v (1 / 2) σ).profile w +
        (insertionTerm v (1 / 2) ((Equiv.swap 1 2).trans σ)).profile w :=
    (hprof false).add (hprof true)
  refine integerPowerGerm_of_driftLimit hv hc σ B hR (fun τ => (hrad τ).le) S (fun _ => 1 / 2) hε
    hodd (E := fun l => E false l + E true l) ((hE false).add (hE true))
      (fun w => by rw [hE', hE']) ((hh false).add (hh true)) hprofile ?_
  have hsum (m : ℕ) (l : ℝ) : ∑ x, (1 / 2 : ℝ) * (S x).drift m (ε x * l) =
      ∑ p : Bool × Bool, 1 / 2 *
        ((S (e (p, true))).drift m l + (S (e (p, false))).drift m (-l)) := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_bool, hε₁, hε₂, one_mul, neg_one_mul, mul_add]
  refine ⟨2, ∑ p, C p, κ p₁, min (min 1 (δ p₂)) (min (δ₀ false) (δ₀ true)), hκ _,
    lt_min (lt_min one_pos (hδ _)) (lt_min (hδ₀ _) (hδ₀ _)),
      Eventually.of_forall fun m l hl hle => ?_⟩
  have hl1 : l ≤ 1 := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hlp (p) : l ≤ δ p := hle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (hp₂ p)))
  have hlr (r : Bool) : l ≤ δ₀ r := by
    refine hle.trans ((min_le_right _ _).trans ?_)
    cases r
    · exact min_le_left _ _
    · exact min_le_right _ _
  have h3 (r : Bool) : E r l + l * h r (l / Rigidity.cumulativeRadius v) =
      l * orientationLimit v (neighbourLabelling σ r) l := by
    have h4 := scale_labelledStep hv (hg r)
    have h5 : (insertionTerm v (1 / 2) (neighbourLabelling σ r)).scale =
        1 / 2 * (insertionTerm v 1 (neighbourLabelling σ r)).scale := by
      simp only [insertionTerm, one_mul]
    rw [← h2 r l hl (hlr r), h5, ← h4, orientationLimit]
    change l * (_ * ((insertionTerm v 1 _).value - wedgeKernel (insertionTerm v 1 _).opening
      ((insertionTerm v 1 _).offset - (insertionTerm v 1 _).slope * _))) = _
    ring
  have h4 : l * ∑ x, (1 / 2 : ℝ) * (S x).drift m (ε x * l) -
      (E false l + E true l + l * (h false (l / Rigidity.cumulativeRadius v) +
        h true (l / Rigidity.cumulativeRadius v))) = ∑ p : Bool × Bool, 1 / 2 * l *
          ((S (e (p, true))).drift m l + (S (e (p, false))).drift m (-l) -
            orientationLimit v (neighbourLabelling σ p.1) l) := by
    rw [hsum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    linear_combination -(h3 false) - h3 true
  refine (le_of_eq (congrArg (fun y => l ^ 2 * |y|) h4)).trans ?_
  rw [sum_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (sq_nonneg l)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / 2 * l), mul_left_comm]
  refine (mul_le_of_le_one_left (by positivity) (by linarith)).trans
    ((h1 p m l hl (hlp p)).trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hC p)
  have h5 := mul_le_mul_of_nonneg_right (hp₁ p) (sq_nonneg (m : ℝ))
  linarith

end HearingTetrahedra.InsertionGerm
