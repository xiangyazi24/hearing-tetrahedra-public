import HearingTetrahedra.GermFormula.BlockRecord
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Stabilization of countable threshold tests

A rational-time threshold hit has a finite-time witness. Expanding
the observation windows therefore stabilizes each hit/no-hit predicate
pointwise, including at thresholds where a supremum is not attained.
No continuous modification of the Brownian path is used in this step.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Filter Set
open scoped Topology

/-- Threshold hit for any real-valued path on rational times. -/
def rationalHit (g : ℚ → ℝ) (I : Set ℚ) (b : ℝ) : Prop :=
  ∃ s ∈ I, b ≤ g s

theorem rationalHit_mono {g : ℚ → ℝ} {I J : Set ℚ} {b : ℝ} (hIJ : I ⊆ J) :
    rationalHit g I b → rationalHit g J b := by
  rintro ⟨s,hs,hb⟩
  exact ⟨s,hIJ hs,hb⟩

/-- All finite past hits are eventually included in the expanding past. -/
theorem pastHit_eventually (g : ℚ → ℝ) (b : ℝ) {J : ℕ → ℕ}
    (hJ : Tendsto J atTop atTop) :
    ∀ᶠ n in atTop,
      rationalHit g (Icc (-(J n:ℚ)) 0) b ↔ rationalHit g (Iic 0) b := by
  by_cases h : rationalHit g (Iic 0) b
  · obtain ⟨s,hs,hb⟩ := h
    obtain ⟨M,hM⟩ := exists_nat_gt (-s)
    filter_upwards [hJ.eventually (eventually_ge_atTop M)] with n hn
    constructor
    · exact rationalHit_mono (fun _ ht => ht.2)
    · intro _
      have hn' : (M:ℚ) ≤ J n := by exact_mod_cast hn
      exact ⟨s,⟨by linarith,hs⟩,hb⟩
  · apply Eventually.of_forall
    intro n
    constructor
    · exact rationalHit_mono (fun _ ht => ht.2)
    · intro hh
      exact False.elim (h hh)

/-- Expanding both the past and future recovers the full-line threshold
event. It is enough for each endpoint of the window to diverge
independently. -/
theorem fullHit_eventually (g : ℚ → ℝ) (b : ℝ) {J K : ℕ → ℕ}
    (hJ : Tendsto J atTop atTop) (hK : Tendsto K atTop atTop) :
    ∀ᶠ n in atTop,
      rationalHit g (Icc (-(J n:ℚ)) (K n:ℚ)) b ↔ rationalHit g univ b := by
  by_cases h : rationalHit g univ b
  · obtain ⟨s,_,hb⟩ := h
    obtain ⟨M,hM⟩ := exists_nat_gt |s|
    filter_upwards [hJ.eventually (eventually_ge_atTop M),
      hK.eventually (eventually_ge_atTop M)] with n hJn hKn
    constructor
    · exact rationalHit_mono (subset_univ _)
    · intro _
      have hj : (M:ℚ) ≤ J n := by exact_mod_cast hJn
      have hk : (M:ℚ) ≤ K n := by exact_mod_cast hKn
      exact ⟨s,⟨by linarith [neg_abs_le s],by linarith [le_abs_self s]⟩,hb⟩
  · apply Eventually.of_forall
    intro n
    constructor
    · exact rationalHit_mono (subset_univ _)
    · intro hh
      exact False.elim (h hh)

/-- The finite-window pivot record and the other label's full crossing
stabilize jointly. No independence of the two labelled functions is needed. -/
theorem recordHit_eventually (g h : ℚ → ℝ) (a b : ℝ)
    {J K : ℕ → ℕ} (hJ : Tendsto J atTop atTop) (hK : Tendsto K atTop atTop) :
    ∀ᶠ n in atTop,
      (rationalHit g (Icc 0 1) a ∧ ¬rationalHit g (Icc (-(J n:ℚ)) 0) a ∧
        rationalHit h (Icc (-(J n:ℚ)) (K n:ℚ)) b) ↔
      (rationalHit g (Icc 0 1) a ∧ ¬rationalHit g (Iic 0) a ∧ rationalHit h univ b) := by
  filter_upwards [pastHit_eventually g a hJ,fullHit_eventually h b hJ hK] with n hp hf
  rw [hp,hf]

end HearingTetrahedra.GermFormula.BlockAmplitude
