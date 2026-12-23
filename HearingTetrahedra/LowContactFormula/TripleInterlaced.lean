import HearingTetrahedra.InsertionGerm.RelabelledSteps
import HearingTetrahedra.LowContactFormula.TripleAssembly

/-!
# The orders which separate a merged pair

If the triangle of the merged pair has a right angle at the merged side, the two orders which
separate the pair have a diameter in common with the triangle, and their sums have only terms of
even degree.  In the other cases these orders have smaller balls.
-/

noncomputable section

open Finset Module Filter
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm TetraGram CumulativeOrders ContactTypes InsertionGerm LowContact

variable {a : Fin 4 → Point}

/-- An order of smaller radius has no terms of any degree. -/
theorem evenOrder_of_small (ha : ∑ i, a i = 0) {σ : Equiv.Perm (Fin 3)}
    (B : EnclosingBall fun l : Fin (3 + 1) => orderPoint a σ l) {R : ℝ} (hB : B.radius < R) :
    EvenOrder a R σ := by
  refine ⟨fun _ _ => 0, offParity_zero 1, fun J => ?_⟩
  obtain ⟨C, -, h⟩ := exists_small_order ha B hB J
  refine ⟨fun _ => C, moderate_const C, h.mono fun m h N hN => ?_⟩
  rw [sub_zero]
  exact h N hN

/-- An order with a diameter and strict interior points has only terms of even degree. -/
theorem evenOrder_of_diameter (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin 3 => a j.succ) {σ : Equiv.Perm (Fin 3)}
    {k f : Fin (3 + 1)} (hkf : k ≠ f) (h : ∀ l : Fin (3 + 1), (l = k ∨ l = f) ∨
      0 < ⟪orderPoint a σ l - orderPoint a σ k, orderPoint a σ f - orderPoint a σ l⟫)
    {y : Point} (hm : 0 < gramMinor (cutDirection a σ k f) y) {R : ℝ} (hR : 0 ≤ R)
    (hRs : R ^ 2 = ‖cutDirection a σ k f‖ ^ 2 / 4) :
    (∃ B : EnclosingBall fun l : Fin (3 + 1) => orderPoint a σ l, B.radius ≤ R) ∧
      EvenOrder a R σ := by
  have h' (l : Fin (3 + 1)) : 0 ≤ ⟪orderPoint a σ l - orderPoint a σ k,
      orderPoint a σ f - orderPoint a σ l⟫ := by
    rcases h l with (h | h) | h
    · rw [h, sub_self, inner_zero_left]
    · rw [h, sub_self, inner_zero_right]
    · exact h.le
  obtain ⟨e₀, he₀, p₁, p₂⟩ := exists_normal (V := Point) finrank_euclideanSpace_fin hm
  obtain ⟨e₁, he, p₃, -, h5, hsplit⟩ := exists_plane_frame (V := Point)
    finrank_euclideanSpace_fin hm he₀ p₁ p₂
  have hD : 0 < ‖cutDirection a σ k f‖ := by
    refine (norm_nonneg _).lt_of_ne fun h0 => ?_
    rw [← h0, zero_mul] at h5
    exact (Real.sqrt_pos.mpr hm).ne h5
  have hrad : (diameterBall (fun l : Fin (3 + 1) => orderPoint a σ l) hkf h').radius = R := by
    have h6 : (diameterBall (fun l : Fin (3 + 1) => orderPoint a σ l) hkf h').radius =
      ‖cutDirection a σ k f‖ / 2 := rfl
    rw [h6]
    refine (sq_eq_sq₀ (by positivity) hR).mp ?_
    rw [hRs]
    ring
  refine ⟨⟨_, hrad.le⟩, ?_⟩
  have F := diameterFrame (a := a) (σ := σ) hkf h' (r := 2) (e := ![e₁, e₀]) rfl
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
    (fun v => by rw [Fin.sum_univ_two]; exact hsplit v)
    (fun c => by fin_cases c; exacts [p₃, p₁]) (norm_pos_iff.mp hD)
  obtain ⟨E, hE, h7⟩ := exists_even_order_error ha hb he
    ((diameterBall_weight_pos hkf h').mpr (Or.inl rfl)) (fun l hl => by
      rw [diameterBall_weight_eq_zero] at hl
      rw [diameterBall_slack]
      exact (h l).resolve_left hl) F
  rw [hrad] at h7
  exact ⟨E, hE, h7⟩

/-- The two orders which separate the pair. -/
theorem interlaced_cases {τ : Equiv.Perm (Fin 3)} (hτ : τ ∉ pairOrders) :
    τ = Equiv.swap 0 1 ∨ τ = reversed (Equiv.swap 0 1) := by
  revert τ
  decide

/-- The cumulative points of the two orders. -/
theorem interlaced_points (ha : a 0 + a 1 + a 2 + a 3 = 0) {τ : Equiv.Perm (Fin 3)}
    (hτ : τ ∉ pairOrders) : ∃ s : Bool, orderPoint a τ ((0 : Fin 4) : ℕ) = a 0 ∧
      orderPoint a τ ((1 : Fin 4) : ℕ) = a 0 + otherStep a s ∧
        orderPoint a τ ((2 : Fin 4) : ℕ) = -lastStep a s ∧
          orderPoint a τ ((3 : Fin 4) : ℕ) = 0 := by
  obtain ⟨p0, p1, p2, p3⟩ := orderPoint_values a τ
  rcases interlaced_cases hτ with rfl | rfl
  · have e0 : ((Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0).succ = (2 : Fin 4) := by decide
    have e1 : ((Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1).succ = (1 : Fin 4) := by decide
    have e2 : ((Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2).succ = (3 : Fin 4) := by decide
    have ha' : a 0 + a 2 + a 1 + a 3 = 0 := by rw [← ha]; abel
    rw [e0] at p1
    rw [e0, e1] at p2
    rw [e0, e1, e2, ha'] at p3
    exact ⟨true, p0, p1, p2.trans (eq_neg_of_add_eq_zero_left ha'), p3⟩
  · have e0 : ((reversed (Equiv.swap 0 1) : Equiv.Perm (Fin 3)) 0).succ = (3 : Fin 4) := by decide
    have e1 : ((reversed (Equiv.swap 0 1) : Equiv.Perm (Fin 3)) 1).succ = (1 : Fin 4) := by decide
    have e2 : ((reversed (Equiv.swap 0 1) : Equiv.Perm (Fin 3)) 2).succ = (2 : Fin 4) := by decide
    have ha' : a 0 + a 3 + a 1 + a 2 = 0 := by rw [← ha]; abel
    rw [e0] at p1
    rw [e0, e1] at p2
    rw [e0, e1, e2, ha'] at p3
    exact ⟨false, p0, p1, p2.trans (eq_neg_of_add_eq_zero_left ha'), p3⟩

namespace TripleSteps

variable (P : TripleSteps a)

include P

/-- If the single step `x` is orthogonal to the merged side, its components on the pair are small.
    -/
private theorem side_small (s : Bool) (h : ⟪otherStep a s, a 2 + a 3⟫ = 0) :
    ⟪a 1, otherStep a s⟫ = -⟪a 0, otherStep a s⟫ ∧
      |⟪a 0, otherStep a s⟫| < ⟪a 0, a 1⟫ ∧
        ‖a 0 + a 1‖ ^ 2 * (‖a 2‖ ^ 2 * ‖a 3‖ ^ 2) / (4 * gramMinor (a 2) (a 3)) =
          ‖lastStep a s‖ ^ 2 / 4 := by
  have hsum := P.sum_steps s
  have hm := TripleSteps.minor_steps (a := a) s
  have hi := TripleSteps.inner_steps (a := a) s
  have hpos := P.retained_minor
  have hstrict := P.strict
  have hcross : |crossMinor (a 0) (a 1) (a 2) (a 3)| =
      |crossMinor (a 0) (a 1) (otherStep a s) (lastStep a s)| := by
    cases s
    · change |crossMinor (a 0) (a 1) (a 2) (a 3)| = |crossMinor (a 0) (a 1) (a 3) (a 2)|
      rw [← abs_neg]
      congr 1
      rw [crossMinor, crossMinor]
      ring
    · rfl
  have hnorm : ‖a 2‖ ^ 2 * ‖a 3‖ ^ 2 = ‖otherStep a s‖ ^ 2 * ‖lastStep a s‖ ^ 2 := by
    cases s
    · exact mul_comm _ _
    · rfl
  have h23 : a 2 + a 3 = -(a 0 + a 1) := by
    rw [eq_neg_iff_add_eq_zero, ← P.sum]
    abel
  rw [abs_mul, hcross, ← hi, ← hm] at hstrict
  rw [← hm] at hpos
  rw [hnorm, ← hm]
  rw [h23, inner_neg_right, neg_eq_zero] at h
  generalize otherStep a s = x at *
  generalize lastStep a s = y at *
  have hy : y = -(a 0 + a 1) - x := by
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← hsum]
    abel
  have h1 : ⟪a 1, x⟫ = -⟪a 0, x⟫ := by
    rw [inner_add_right, real_inner_comm, real_inner_comm (a 1)] at h
    linarith
  have h2 : ⟪x, y⟫ = -‖x‖ ^ 2 := by
    rw [hy, inner_sub_right, inner_neg_right, h, real_inner_self_eq_norm_sq]
    ring
  have h3 : ‖y‖ ^ 2 = ‖a 0 + a 1‖ ^ 2 + ‖x‖ ^ 2 := by
    rw [hy, norm_sub_sq_real, norm_neg, inner_neg_left, real_inner_comm, h]
    ring
  have h4 : gramMinor x y = ‖x‖ ^ 2 * ‖a 0 + a 1‖ ^ 2 := by
    rw [gramMinor, h2, h3]
    ring
  have h5 : crossMinor (a 0) (a 1) x y = -(⟪a 0, x⟫ * ‖a 0 + a 1‖ ^ 2) := by
    rw [crossMinor, hy, norm_add_sq_real]
    simp only [inner_sub_right, inner_neg_right, inner_add_right, h1, real_inner_self_eq_norm_sq,
      real_inner_comm (a 0) (a 1)]
    ring
  rw [h4] at hpos
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, h5, h4, abs_neg, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖),
      abs_of_nonneg (sq_nonneg ‖a 0 + a 1‖)] at hstrict
    refine lt_of_mul_lt_mul_right (a := ‖x‖ ^ 2 * ‖a 0 + a 1‖ ^ 2) ?_ hpos.le
    linarith
  · have h6 : ‖x‖ ≠ 0 := fun h0 =>
      left_ne_zero_of_mul hpos.ne' (by rw [h0, zero_pow two_ne_zero])
    have h7 : ‖a 0 + a 1‖ ≠ 0 := fun h0 =>
      right_ne_zero_of_mul hpos.ne' (by rw [h0, zero_pow two_ne_zero])
    rw [h4]
    field_simp

/-- **Right angles at the merged side.** -/
theorem interlaced_of_right (hb : LinearIndependent ℝ fun j : Fin 3 => a j.succ) {R : ℝ}
    (hR : 0 ≤ R)
    (hRs : R ^ 2 = ‖a 0 + a 1‖ ^ 2 * (‖a 2‖ ^ 2 * ‖a 3‖ ^ 2) / (4 * gramMinor (a 2) (a 3)))
    (h : ⟪a 2, a 2 + a 3⟫ = 0 ∨ ⟪a 3, a 2 + a 3⟫ = 0) {τ : Equiv.Perm (Fin 3)}
    (hτ : τ ∉ pairOrders) :
    (∃ B : EnclosingBall fun l : Fin (3 + 1) => orderPoint a τ l, B.radius ≤ R) ∧
      EvenOrder a R τ := by
  have ha : ∑ i, a i = 0 := by rw [Fin.sum_univ_four]; exact P.sum
  obtain ⟨s, p0, p1, p2, p3⟩ := interlaced_points P.sum hτ
  have h' : ⟪otherStep a s, a 2 + a 3⟫ = 0 ∨ ⟪lastStep a s, a 2 + a 3⟫ = 0 := by
    cases s
    · exact h.symm
    · exact h
  have hsum := P.sum_steps s
  rcases h' with h | h
  · -- the last step is the diameter
    obtain ⟨g1, g2, g3⟩ := P.side_small s h
    rw [abs_lt] at g2
    have hdir : cutDirection a τ 3 2 = -lastStep a s := by
      rw [cutDirection]
      exact (congrArg₂ (· - ·) p2 p3).trans (sub_zero _)
    refine evenOrder_of_diameter ha hb (k := 3) (f := 2) (by decide) (fun l => ?_)
      (y := a 0 + a 1) (by rw [hdir, gramMinor_comm]; exact P.side_minor_pos s) hR
      (by rw [hdir, norm_neg, hRs, g3])
    fin_cases l
    · refine Or.inr (lt_of_lt_of_eq (?_ : 0 < ⟪a 0 - 0, -lastStep a s - a 0⟫)
        (congrArg₂ (inner ℝ) (congrArg₂ (· - ·) p0 p3) (congrArg₂ (· - ·) p2 p0)).symm)
      have e : -lastStep a s - a 0 = a 1 + otherStep a s := by
        rw [sub_eq_iff_eq_add, neg_eq_iff_add_eq_zero, ← hsum]
        abel
      rw [sub_zero, e, inner_add_right]
      linarith
    · refine Or.inr (lt_of_lt_of_eq (?_ : 0 < ⟪a 0 + otherStep a s - 0,
        -lastStep a s - (a 0 + otherStep a s)⟫)
        (congrArg₂ (inner ℝ) (congrArg₂ (· - ·) p1 p3) (congrArg₂ (· - ·) p2 p1)).symm)
      have e : -lastStep a s - (a 0 + otherStep a s) = a 1 := by
        rw [sub_eq_iff_eq_add, neg_eq_iff_add_eq_zero, ← hsum]
        abel
      rw [sub_zero, e, inner_add_left, real_inner_comm (a 1) (otherStep a s), g1]
      linarith
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)
  · -- the first single step is the diameter
    have ho : otherStep a (!s) = lastStep a s ∧ lastStep a (!s) = otherStep a s := by
      cases s <;> exact ⟨rfl, rfl⟩
    obtain ⟨g1, g2, g3⟩ := P.side_small (!s) (by rw [ho.1]; exact h)
    rw [ho.1] at g1 g2
    rw [ho.2] at g3
    rw [abs_lt] at g2
    have hdir : cutDirection a τ 0 1 = otherStep a s := by
      rw [cutDirection]
      exact (congrArg₂ (· - ·) p1 p0).trans (add_sub_cancel_left _ _)
    refine evenOrder_of_diameter ha hb (k := 0) (f := 1) (by decide) (fun l => ?_)
      (y := lastStep a s) (by rw [hdir, TripleSteps.minor_steps]; exact P.retained_minor) hR
      (by rw [hdir, hRs, g3])
    fin_cases l
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · refine Or.inr (lt_of_lt_of_eq (?_ : 0 < ⟪-lastStep a s - a 0,
        a 0 + otherStep a s - -lastStep a s⟫)
        (congrArg₂ (inner ℝ) (congrArg₂ (· - ·) p2 p0) (congrArg₂ (· - ·) p1 p2)).symm)
      have e : a 0 + otherStep a s - -lastStep a s = -a 1 := by
        rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', sub_neg_eq_add, eq_neg_iff_add_eq_zero, ← hsum]
        abel
      rw [e, ← neg_add', inner_neg_neg, inner_add_left, real_inner_comm (a 1) (lastStep a s), g1]
      linarith
    · refine Or.inr (lt_of_lt_of_eq (?_ : 0 < ⟪0 - a 0, a 0 + otherStep a s - 0⟫)
        (congrArg₂ (inner ℝ) (congrArg₂ (· - ·) p3 p0) (congrArg₂ (· - ·) p1 p3)).symm)
      have e : a 0 + otherStep a s = -(a 1 + lastStep a s) := by
        rw [eq_neg_iff_add_eq_zero, ← hsum]
        abel
      rw [zero_sub, sub_zero, e, inner_neg_neg, inner_add_right]
      linarith

end TripleSteps

/-! ### Smaller balls -/

/-- The relabelling which puts the single steps before the pair. -/
def pairSwap : Equiv.Perm Face := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

/-- The separating orders have the radius of the third order of the exchanged labels. -/
theorem exists_interlaced_row {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (g : Row (cumulativeOrdersOfSteps (steps v ∘ (pairSwap.trans σ)) 2))
    {τ : Equiv.Perm (Fin 3)} (hτ : τ ∉ pairOrders) :
    ∃ B : EnclosingBall fun l : Fin (3 + 1) => orderPoint (labelledStep v σ) τ l,
      B.radius = (3 * TetraGram.volume v)⁻¹ * g.radius := by
  have hV := volume_pos v hv
  set s := (3 * TetraGram.volume v)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hsum := relabel_balance v σ
  have ha : labelledStep v σ 0 + labelledStep v σ 1 + labelledStep v σ 2 + labelledStep v σ 3 = 0 :=
    by rw [← Fin.sum_univ_four]; exact sum_labelledStep hv σ
  have e0 : pairSwap 0 = 2 := by decide
  have e1 : pairSwap 1 = 3 := by decide
  have e2 : pairSwap 2 = 0 := by decide
  let x : Fin 4 → Point := fun i => steps v (σ i)
  have hx : x 0 + x 1 + x 2 + x 3 = 0 := hsum
  have hst (i : Fin 4) : labelledStep v σ i = s • x i := labelledStep_eq v σ i
  have hp : cumulativeOrdersOfSteps (steps v ∘ (pairSwap.trans σ)) 2 =
      ![0, x 2, x 2 + x 0, -x 1] := by
    have h1 : x 2 + x 3 + x 0 = -x 1 := by
      rw [eq_neg_iff_add_eq_zero, ← hx]
      abel
    funext i
    fin_cases i
    · rfl
    · change steps v (σ (pairSwap 0)) = _
      rw [e0]
      rfl
    · change steps v (σ (pairSwap 0)) - -steps v (σ (pairSwap 2)) = _
      rw [e0, e2, sub_neg_eq_add]
      rfl
    · change steps v (σ (pairSwap 0)) + steps v (σ (pairSwap 1)) - -steps v (σ (pairSwap 2)) = _
      rw [e0, e1, e2, sub_neg_eq_add]
      exact h1
  obtain ⟨p0, p1, p2, p3⟩ := orderPoint_values (labelledStep v σ) τ
  rcases interlaced_cases hτ with rfl | rfl
  · obtain ⟨b, q0, q1, q2, q3⟩ := interlaced_points ha hτ
    have hb : b = true := by
      have c0 : ((Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0).succ = (2 : Fin 4) := by decide
      cases b
      · rw [c0, q1] at p1
        have h2 := add_left_cancel p1
        have h3 : labelledStep v σ 3 = labelledStep v σ 2 := h2
        have h4 := (linearIndependent_labelledStep hv σ).injective (a₁ := 2) (a₂ := 1) h3
        exact absurd h4 (by decide)
      · rfl
    subst hb
    let E : Fin 4 ≃ Fin 4 := Equiv.swap 0 1 * Equiv.swap 2 3
    refine ⟨(ballOfRow g).transport E (-s) (s • (x 0 + x 2)) fun l => ?_, ?_⟩
    · rw [hp]
      fin_cases l
      · have c : E 0 = 1 := by decide
        refine q0.trans ?_
        change _ = -s • (![0, x 2, x 2 + x 0, -x 1] : Fin 4 → Point) (E 0) + _
        rw [c, hst]
        change _ = -s • x 2 + _
        module
      · have c : E 1 = 0 := by decide
        refine q1.trans ?_
        change _ = -s • (![0, x 2, x 2 + x 0, -x 1] : Fin 4 → Point) (E 1) + _
        rw [c]
        change labelledStep v σ 0 + labelledStep v σ 2 = -s • (0 : Point) + _
        rw [hst, hst]
        module
      · have c : E 2 = 3 := by decide
        refine q2.trans ?_
        change _ = -s • (![0, x 2, x 2 + x 0, -x 1] : Fin 4 → Point) (E 2) + _
        rw [c]
        change -labelledStep v σ 3 = -s • -x 1 + _
        have h3 : x 3 = -(x 0 + x 1 + x 2) := eq_neg_of_add_eq_zero_right hx
        rw [hst, h3]
        module
      · have c : E 3 = 2 := by decide
        refine q3.trans ?_
        change _ = -s • (![0, x 2, x 2 + x 0, -x 1] : Fin 4 → Point) (E 3) + _
        rw [c]
        change (0 : Point) = -s • (x 2 + x 0) + _
        module
    · change |-s| * g.radius = _
      rw [abs_neg, abs_of_pos hs0]
  · obtain ⟨b, q0, q1, q2, q3⟩ := interlaced_points ha hτ
    have hb : b = false := by
      have c0 : ((reversed (Equiv.swap 0 1) : Equiv.Perm (Fin 3)) 0).succ = (3 : Fin 4) := by
        decide
      cases b
      · rfl
      · rw [c0, q1] at p1
        have h2 := add_left_cancel p1
        have h3 : labelledStep v σ 2 = labelledStep v σ 3 := h2
        have h4 := (linearIndependent_labelledStep hv σ).injective (a₁ := 1) (a₂ := 2) h3
        exact absurd h4 (by decide)
    subst hb
    let E : Fin 4 ≃ Fin 4 := Equiv.swap 0 2 * Equiv.swap 1 3
    refine ⟨(ballOfRow g).transport E s (-(s • x 2)) fun l => ?_, ?_⟩
    · rw [hp]
      fin_cases l
      · have c : E 0 = 2 := by decide
        refine q0.trans ?_
        change _ = s • (![0, x 2, x 2 + x 0, -x 1] : Fin 4 → Point) (E 0) + _
        rw [c, hst]
        change _ = s • (x 2 + x 0) + _
        module
      · have c : E 1 = 3 := by decide
        refine q1.trans ?_
        change _ = s • (![0, x 2, x 2 + x 0, -x 1] : Fin 4 → Point) (E 1) + _
        rw [c]
        change labelledStep v σ 0 + labelledStep v σ 3 = s • -x 1 + _
        have h3 : x 3 = -(x 0 + x 1 + x 2) := eq_neg_of_add_eq_zero_right hx
        rw [hst, hst, h3]
        module
      · have c : E 2 = 0 := by decide
        refine q2.trans ?_
        change _ = s • (![0, x 2, x 2 + x 0, -x 1] : Fin 4 → Point) (E 2) + _
        rw [c]
        change -labelledStep v σ 2 = s • (0 : Point) + _
        rw [hst]
        module
      · have c : E 3 = 1 := by decide
        refine q3.trans ?_
        change _ = s • (![0, x 2, x 2 + x 0, -x 1] : Fin 4 → Point) (E 3) + _
        rw [c]
        change (0 : Point) = s • x 2 + _
        module
    · change |s| * g.radius = _
      rw [abs_of_pos hs0]

end HearingTetrahedra.LowContactFormula
