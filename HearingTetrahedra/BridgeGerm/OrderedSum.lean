import HearingTetrahedra.BridgeGerm.ScheduleExponent
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sums over anchors as sums over orders

A sum over all choices of anchors is rewritten as a sum over the position of the first anchor and
the positions of the others relative to it, turned around the circle.  The relative positions are
then separated according to their order.
-/

noncomputable section

open scoped ENNReal

namespace HearingTetrahedra.BridgeGerm

variable {n : ℕ}

/-- The relative positions of the other anchors. -/
def relative (g : Fin (n + 1) → ℤ) (j : Fin n) : ℕ := (g j.succ).toNat

/-- The anchors obtained by turning the relative positions by the first position. -/
def turned (N : ℕ) (g : Fin (n + 1) → ℤ) (i : Fin (n + 1)) : ℕ :=
  ((g 0).toNat + (Fin.cons 0 (relative g) : Fin (n + 1) → ℕ) i) % N

/-- The integer points used for a bridge of given length. -/
def InBox (N : ℕ) (g : Fin (n + 1) → ℤ) : Prop := ∀ i, 0 ≤ g i ∧ g i < N

/-- The contribution of one order to a sum over anchors. -/
def orderTerm (f : (Fin (n + 1) → ℕ) → ℝ≥0∞) (σ : Equiv.Perm (Fin n)) (N : ℕ)
    (g : Fin (n + 1) → ℤ) : ℝ≥0∞ := by
  classical
  exact if InBox N g ∧ σ = Tuple.sort (relative g) then f (turned N g) else 0

/-- Relative positions of a point in the box are smaller than the length. -/
theorem relative_lt {N : ℕ} {g : Fin (n + 1) → ℤ} (hg : InBox N g) (j : Fin n) :
    relative g j < N := by
  have := hg j.succ
  rw [relative]
  omega

/-- **Sum over anchors as a sum over orders.** -/
theorem sum_anchors_eq (f : (Fin (n + 1) → ℕ) → ℝ≥0∞) {N : ℕ} (hN : 0 < N) :
    ∑ t : Fin (n + 1) → Fin N, f (fun i => t i) = ∑ σ, ∑' g, orderTerm f σ N g := by
  classical
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  have hsum (g : Fin (n + 1) → ℤ) : ∑ σ, orderTerm f σ N g =
      if InBox N g then f (turned N g) else 0 := by
    by_cases hg : InBox N g
    · simp [orderTerm, hg]
    · simp [orderTerm, hg]
  simp_rw [hsum]
  let e : (Fin (n + 1) → Fin N) → Fin (n + 1) → ℤ := fun t =>
    Fin.cons ((t 0 : ℕ) : ℤ) fun j => (((t j.succ + (N - t 0)) % N : ℕ) : ℤ)
  have he0 (t : Fin (n + 1) → Fin N) : e t 0 = ((t 0 : ℕ) : ℤ) := rfl
  have hes (t : Fin (n + 1) → Fin N) (j : Fin n) :
      e t j.succ = (((t j.succ + (N - t 0)) % N : ℕ) : ℤ) := rfl
  have hbox (t : Fin (n + 1) → Fin N) : InBox N (e t) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [he0]
      have := (t 0).2
      omega
    · rw [hes]
      have := Nat.mod_lt ((t j.succ : ℕ) + (N - t 0)) hN
      omega
  have hleft (t : Fin (n + 1) → Fin N) : turned N (e t) = fun i => (t i : ℕ) := by
    have h0 := (t 0).2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [turned, he0, Fin.cons_zero, add_zero, Int.toNat_natCast, Nat.mod_eq_of_lt h0]
    · rw [turned, he0, Fin.cons_succ, relative, hes, Int.toNat_natCast, Int.toNat_natCast,
        Nat.add_mod_mod, show (t 0 : ℕ) + (t j.succ + (N - t 0)) = t j.succ + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (t j.succ).2]
  have hinj : Function.Injective e := fun s t hst => by
    funext i
    have h1 := congrFun ((hleft s).symm.trans ((congrArg (turned N) hst).trans (hleft t))) i
    exact Fin.ext h1
  have hsupp : Function.support (fun g => if InBox N g then f (turned N g) else 0) ⊆
      Set.range e := by
    intro g hg
    have hb : InBox N g := by
      by_contra h
      exact hg (if_neg h)
    have h0 := hb 0
    refine ⟨fun i => ⟨turned N g i, Nat.mod_lt _ hN⟩, ?_⟩
    have ht0 : turned N g 0 = (g 0).toNat := by
      rw [turned, Fin.cons_zero, add_zero, Nat.mod_eq_of_lt (by omega)]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((turned N g 0 : ℕ) : ℤ) = g 0
      rw [ht0]
      omega
    · have hj := hb j.succ
      change (((turned N g j.succ + (N - turned N g 0)) % N : ℕ) : ℤ) = g j.succ
      rw [ht0, turned, Fin.cons_succ, relative, Nat.mod_add_mod,
        show (g 0).toNat + (g j.succ).toNat + (N - (g 0).toNat) = (g j.succ).toNat + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [← hinj.tsum_eq hsupp, tsum_fintype]
  exact Finset.sum_congr rfl fun t _ => by rw [if_pos (hbox t), hleft]

end HearingTetrahedra.BridgeGerm
