import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reading the coefficients of a finite combination of germs

If there is a linear functional that vanishes on constants and on all but one of finitely many
germs, then the coefficients of a finite combination are determined by the combination. The
existence of the functionals is a hypothesis of this file; `Wave.KeySeparation.waveKernelSeparation`
proves it for the wedge kernels.
-/

open scoped BigOperators
noncomputable section
namespace HearingTetrahedra.ActiveRow.GermReading

variable {K E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For every nonempty finite set of keys there are a key `k` in the set and a linear functional
that is one on the germ of `k` and zero on constants and on the germs of the other keys in the set.
-/
def HasRead (G : K → E) (oneG : E) : Prop :=
  ∀ s : Finset K, s.Nonempty → ∃ k ∈ s, ∃ R : E →ₗ[ℝ] ℝ,
    R oneG = 0 ∧ R (G k) = 1 ∧ ∀ j ∈ s, j ≠ k → R (G j) = 0

/-- If a finite combination of the germs is constant, then all its coefficients are zero. -/
theorem zeroCoeffs (G : K → E) (oneG : E) (read : HasRead G oneG)
    (s : Finset K) (a : K → ℝ) (d : ℝ)
    (h : (∑ j ∈ s, a j • G j) + d • oneG = 0) : ∀ j ∈ s, a j = 0 := by
  classical
  intro j hj
  by_contra hn
  let t := s.filter (fun i => a i ≠ 0)
  have ht : t.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hn⟩⟩
  obtain ⟨k, hkt, R, hR0, hR1, hR⟩ := read t ht
  have hk : k ∈ s ∧ a k ≠ 0 := Finset.mem_filter.mp hkt
  have hs : (∑ i ∈ s, a i * R (G i)) = a k := by
    calc
      _ = a k * R (G k) := by
        apply Finset.sum_eq_single k
        · intro i hi hik
          by_cases hz : a i = 0
          · simp [hz]
          · simp [hR i (Finset.mem_filter.mpr ⟨hi,hz⟩) hik]
        · intro hnot
          exact (hnot hk.1).elim
      _ = _ := by rw [hR1, mul_one]
  apply hk.2
  calc
    a k = ∑ i ∈ s, a i * R (G i) := hs.symm
    _ = R ((∑ i ∈ s, a i • G i) + d • oneG) := by simp [hR0, smul_eq_mul]
    _ = 0 := by rw [h, map_zero]

/-- The combination of the germs of the keys in `s` with the coefficients `a`, minus the constant
`c`. -/
def jet (G : K → E) (oneG : E) (s : Finset K) (a : K → ℕ) (c : ℝ) : E :=
  (∑ j ∈ s, (a j : ℝ) • G j) - c • oneG

/-- Equality of grouped expressions recovers every key weight. -/
theorem recover (G : K → E) (oneG : E) (read : HasRead G oneG) (s : Finset K)
    (a b : K → ℕ) (c d : ℝ) (h : jet G oneG s a c = jet G oneG s b d) :
    ∀ j ∈ s, a j = b j := by
  have h' : (∑ i ∈ s, ((a i : ℝ) - (b i : ℝ)) • G i) + (d-c) • oneG = 0 := by
    calc
      _ = jet G oneG s a c - jet G oneG s b d := by
        simp only [jet, sub_smul, Finset.sum_sub_distrib]
        abel
      _ = 0 := sub_eq_zero.mpr h
  intro j hj
  have hx := zeroCoeffs G oneG read s _ _ h' j hj
  exact Nat.cast_injective (sub_eq_zero.mp hx)

/-- A combination with a positive coefficient is not zero, whatever the constant is. -/
theorem jet_ne_zero (G : K → E) (oneG : E) (read : HasRead G oneG)
    (s : Finset K) (a : K → ℕ) (c : ℝ) {k : K}
    (hk : k ∈ s) (hp : 0 < a k) : jet G oneG s a c ≠ 0 := by
  intro h
  have hz : jet G oneG s (fun _ => 0) 0 = 0 := by simp [jet]
  have hc := recover G oneG read s a (fun _ => 0) c 0 (h.trans hz.symm) k hk
  exact (Nat.ne_of_gt hp) hc

end HearingTetrahedra.ActiveRow.GermReading
