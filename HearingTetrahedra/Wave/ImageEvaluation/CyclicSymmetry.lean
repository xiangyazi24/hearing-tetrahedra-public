import HearingTetrahedra.Wave.PeriodicTrace.CyclicTrace

/-!
# Congruence and relabelling of the marked cyclic trace

The marked cyclic trace depends only on the values of the weight at positions in the set
that carries the modes, and it does not change when the marks are relabelled cyclically.
-/

noncomputable section

open MeasureTheory Complex
open scoped ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m : ℕ} {f : ℕ → Point → ℂ} {freq : ℕ → ℝ}

/-- All modes vanish almost everywhere off the set. -/
def CarriedBy (f : ℕ → Point → ℂ) (U : Set Point) : Prop :=
  ∀ n, ∀ᵐ x : Point, x ∉ U → f n x = 0

/-- Almost every marked tuple with a mark off the carrying set has a vanishing mode at every
such mark. -/
theorem CarriedBy.ae_marks {U : Set Point} (h : CarriedBy f U) (n : Fin (m + 1) → ℕ) :
    ∀ᵐ z : MarkedPoint m, ∀ j, z.1 j ∉ U → f (n j) (z.1 j) = 0 := by
  rw [ae_all_iff]
  intro j
  have h1 : Measure.QuasiMeasurePreserving (fun z : MarkedPoint m => z.1 j) :=
    (Measure.quasiMeasurePreserving_eval _ j).comp Measure.quasiMeasurePreserving_fst
  exact h1.ae (h (n j))

/-- The cyclic relabelling of a marked tuple that starts at the mark `i`. -/
def rotate (i : Fin (m + 1)) (z : MarkedPoint m) : MarkedPoint m :=
  (fun j => z.1 (j + i), fun j => z.2 (j + i))

private theorem rotate_measurePreserving (i : Fin (m + 1)) :
    ∃ e : MarkedPoint m ≃ᵐ MarkedPoint m, MeasurePreserving e ∧ ∀ z, e z = rotate i z := by
  let σ : Fin (m + 1) ≃ Fin (m + 1) := (Equiv.addRight i).symm
  have h1 : MeasurePreserving (MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl Point)) :=
    volume_preserving_arrowCongr' σ _ (MeasurePreserving.id _)
  have h2 : MeasurePreserving (MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl ℝ)) :=
    volume_preserving_arrowCongr' σ _ (MeasurePreserving.id _)
  exact ⟨MeasurableEquiv.prodCongr (MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl Point))
    (MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl ℝ)), h1.prod h2, fun z => rfl⟩

/-- The marked trace is invariant under cyclic relabelling of the marks. -/
theorem cyclicTrace_rotate (i : Fin (m + 1)) (w : MarkedPoint m → ℂ) (k : ℝ) :
    cyclicTrace f freq (fun z => w (rotate i z)) k = cyclicTrace f freq w k := by
  obtain ⟨e, he, hz⟩ := rotate_measurePreserving (m := m) i
  unfold cyclicTrace
  rw [← Equiv.tsum_eq ((Equiv.addRight i).arrowCongr (Equiv.refl ℕ))]
  congr 1
  funext n
  unfold cyclicMode
  congr 1
  refine Eq.trans ?_ (he.integral_comp e.measurableEmbedding _)
  congr 1
  funext z
  rw [hz]
  congr 2
  · unfold modeKernel
    rw [← Equiv.prod_comp (Equiv.addRight i)]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [rotate, Equiv.arrowCongr, add_right_comm]
  · unfold delayPhase
    congr 3
    rw [← Equiv.sum_comp (Equiv.addRight i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [rotate, Equiv.arrowCongr]

end HearingTetrahedra.Wave.ImageEvaluation
