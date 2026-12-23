import HearingTetrahedra.CrossMoment.OUPathCoupling
import HearingTetrahedra.CrossMoment.OUGridLaw

/-! # Stop and weight on the Brownian grid path

A finite noise tape and the deterministic sampled path give exactly the
same first-observed-exit calculation. The definition counts the step entering
the exit point but never continues to earn weights after it.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace HearingTetrahedra.CrossMoment.OUPathPayoff
open OUStopped OUGridLaw OUNoiseLaw OUPathCoupling

open Classical in
/-- A direct path payoff, with all observations in order. -/
def observed (D : Set Plane) (w : ℝ) (f : Plane → ℝ) : ℕ → (ℕ → Plane) → ℝ
  | 0,Y => f (Y 0)
  | n+1,Y => if Y 0 ∈ D then w * observed D w f n (fun k => Y (k+1)) else f (Y 0)

/-- Only the jump equalities are needed to identify the two finite
payoff calculations, even when the exit is the last observed node. -/
theorem payoff_eq_observed (D : Set Plane) (h w : ℝ) (f : Plane → ℝ)
    (n : ℕ) (Y : ℕ → Plane) (q : Tape n)
    (hj : ∀ i : Fin n, Y (i.val+1) = jump h (Y i.val) (q i)) :
    payoff D h w f n (Y 0) q = observed D w f n Y := by
  classical
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    have h0 := hj (0 : Fin (n+1))
    change Y 1 = jump h (Y 0) (q 0) at h0
    have htail (i : Fin n) :
        (fun k => Y (k+1)) (i.val+1) =
          jump h ((fun k => Y (k+1)) i.val) (tail q i) := by
      have H := hj i.succ
      simpa [tail,Fin.succAbove_zero, Nat.add_assoc] using H
    by_cases hy : Y 0 ∈ D
    · simp only [payoff,observed,if_pos hy,← h0]
      exact congrArg (fun z => w*z) (ih (fun k => Y (k+1)) (tail q) htail)
    · simp [payoff,observed,hy]

/-- Surviving all nodes means receiving exactly the full time weight. -/
theorem observed_live (D : Set Plane) (w : ℝ) (f : Plane → ℝ)
    (n : ℕ) (Y : ℕ → Plane) (h : ∀ k ≤ n, Y k ∈ D) :
    observed D w f n Y = w^n * f (Y n) := by
  classical
  induction n generalizing Y with
  | zero => simp [observed]
  | succ n ih =>
    rw [observed,if_pos (h 0 (Nat.zero_le _)),ih (fun k => Y (k+1))
      (fun k hk => h (k+1) (Nat.succ_le_succ hk))]
    rw [pow_succ]
    ring

/-- At the first rejected node, the accumulated weight is exactly w^j.
The proof uses previous observations, not an arbitrary exit position. -/
theorem observed_first (D : Set Plane) (w : ℝ) (f : Plane → ℝ)
    (n j : ℕ) (Y : ℕ → Plane) (hj : j ≤ n) (hout : Y j ∉ D)
    (hpre : ∀ k < j, Y k ∈ D) :
    observed D w f n Y = w^j * f (Y j) := by
  classical
  induction n generalizing j Y with
  | zero =>
    have : j=0 := by omega
    simp [observed,this]
  | succ n ih =>
    cases j with
    | zero => simp [observed,hout]
    | succ j =>
      have hy := hpre 0 (Nat.zero_lt_succ _)
      rw [observed,if_pos hy,ih j (fun k => Y (k+1)) (Nat.le_of_succ_le_succ hj)
        hout (fun k hk => hpre (k+1) (Nat.succ_lt_succ hk)),pow_succ]
      ring

open Classical in
/-- Specialization to killing, with zero exit payout. -/
theorem observed_killed (D : Set Plane) (w : ℝ) (f : Plane → ℝ)
    (n : ℕ) (Y : ℕ → Plane) :
    observed D w (D.indicator f) n Y =
      if (∀ k ≤ n, Y k ∈ D) then w^n * f (Y n) else 0 := by
  classical
  by_cases H : ∀ k ≤ n, Y k ∈ D
  · rw [if_pos H,observed_live D w _ n Y H,indicator_of_mem (H _ le_rfl)]
  · rw [if_neg H]
    push Not at H
    have hn := Nat.find_spec H
    have hp : ∀ k < Nat.find H, Y k ∈ D := by
      intro k hk
      by_contra hk'
      exact Nat.find_min H hk ⟨(le_of_lt hk).trans hn.1,hk'⟩
    rw [observed_first D w _ n (Nat.find H) Y hn.1 hn.2 hp,
      indicator_of_notMem hn.2,mul_zero]

end HearingTetrahedra.CrossMoment.OUPathPayoff
