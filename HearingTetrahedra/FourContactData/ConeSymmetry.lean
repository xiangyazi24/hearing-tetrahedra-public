import HearingTetrahedra.BridgeGerm.ConeMass

/-!
# Gaussian masses of full cones and half-spaces

If every optimal weight is positive, the admissible cone is the whole space.  If exactly one
weight is zero, central reflection splits the Gaussian integral into two equal parts; the
hyperplane fixed by the reflection has measure zero.
-/

noncomputable section

namespace HearingTetrahedra.FourContactData

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology

open BridgeGerm

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

/-- With no zero optimal weight, the Gaussian mass of the gap cone is one. -/
theorem coneMass_eq_one_of_weights_pos
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (hp : ∀ k, 0 < B.weight k) (hfin : ∫⁻ z, directionWeight a z ≠ ⊤) :
    coneMass B = 1 := by
  have hc : gapCone B = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z k hk
    exact (hp k).ne' hk |>.elim
  rw [coneMass, hc, setLIntegral_univ]
  exact ENNReal.div_self (lintegral_directionWeight_ne_zero a) hfin

/-- A nonzero gap functional vanishes only on a set of measure zero. -/
theorem setLIntegral_gapMap_eq_zero (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (k : Fin (n + 1)) (f : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ z in {z | gapMap σ k z = 0}, f z = 0 := by
  have hker : LinearMap.ker (gapMap σ k) ≠ ⊤ := by
    intro h
    refine gapMap_ne_zero hn σ k (LinearMap.ext fun z => ?_)
    have hz : z ∈ LinearMap.ker (gapMap σ k) := by rw [h]; trivial
    exact LinearMap.mem_ker.mp hz
  have hμ : (volume : Measure (Fin n → ℝ)) {z | gapMap σ k z = 0} = 0 := by
    change (volume : Measure (Fin n → ℝ)) (LinearMap.ker (gapMap σ k)) = 0
    exact Measure.addHaar_submodule (volume : Measure (Fin n → ℝ))
      (LinearMap.ker (gapMap σ k)) hker
  have hr : (volume : Measure (Fin n → ℝ)).restrict {z | gapMap σ k z = 0} = 0 :=
    Measure.restrict_eq_zero.mpr hμ
  change ∫⁻ z, f z ∂(volume : Measure (Fin n → ℝ)).restrict {z | gapMap σ k z = 0} = 0
  rw [hr]
  simp

/-- The direction weight is invariant under central reflection. -/
theorem directionWeight_neg (a : Fin (n + 1) → V) (z : Fin n → ℝ) :
    directionWeight a (-z) = directionWeight a z := by
  simp [directionWeight, directionForm, neg_smul, Finset.sum_neg_distrib]

/-- With one zero optimal weight, the full Gaussian integral is twice the
integral over the closed half-space admitted by that weight. -/
theorem lintegral_eq_two_mul_gapCone (hn : 0 < n)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (i : Fin (n + 1))
    (hi : ∀ j, B.weight j = 0 ↔ j = i) :
    ∫⁻ z, directionWeight a z = 2 * ∫⁻ z in gapCone B, directionWeight a z := by
  let A : Set (Fin n → ℝ) := {z | 0 < gapMap σ i z}
  let N : Set (Fin n → ℝ) := {z | gapMap σ i z < 0}
  let Z : Set (Fin n → ℝ) := {z | gapMap σ i z = 0}
  have hcont : Continuous (gapMap σ i) := LinearMap.continuous_of_finiteDimensional _
  have hA : MeasurableSet A := (isOpen_lt continuous_const hcont).measurableSet
  have hN : MeasurableSet N := (isOpen_lt hcont continuous_const).measurableSet
  have hZ : MeasurableSet Z := (isClosed_eq hcont continuous_const).measurableSet
  have hc : gapCone B = A ∪ Z := by
    ext z
    simp only [gapCone, Set.mem_ofPred_eq, Set.mem_union]
    rw [show (∀ k, B.weight k = 0 → 0 ≤ orderGap 0 z σ k) ↔ 0 ≤ gapMap σ i z by
      constructor
      · intro h
        exact h i ((hi i).mpr rfl)
      · intro h k hk
        rw [hi k |>.mp hk]
        exact h]
    simp only [A, Z, Set.mem_ofPred_eq]
    constructor
    · intro h
      rcases le_iff_lt_or_eq.mp h with h | h
      · exact Or.inl h
      · exact Or.inr h.symm
    · intro h
      rcases h with h | h
      · exact h.le
      · exact h.symm.le
  have hAZ : Disjoint A Z := by
    apply Set.disjoint_left.mpr
    intro z hzA hzZ
    simp only [A, Z, Set.mem_ofPred_eq] at hzA hzZ
    linarith
  have hclosed : ∫⁻ z in gapCone B, directionWeight a z =
      ∫⁻ z in A, directionWeight a z := by
    rw [hc, lintegral_union hZ hAZ, setLIntegral_gapMap_eq_zero hn, add_zero]
  have hmem (z : Fin n → ℝ) : -z ∈ A ↔ z ∈ N := by
    change 0 < gapMap σ i (-z) ↔ gapMap σ i z < 0
    rw [map_neg]
    exact neg_pos
  have hneg : ∫⁻ z in N, directionWeight a z = ∫⁻ z in A, directionWeight a z := by
    rw [← lintegral_indicator hN, ← lintegral_indicator hA]
    calc
      ∫⁻ z, N.indicator (directionWeight a) z =
          ∫⁻ z, A.indicator (directionWeight a) (-z) := by
        apply lintegral_congr
        intro z
        by_cases hz : z ∈ N
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem ((hmem z).mpr hz),
            directionWeight_neg]
        · rw [Set.indicator_of_notMem hz,
            Set.indicator_of_notMem (fun h => hz ((hmem z).mp h))]
      _ = ∫⁻ z, A.indicator (directionWeight a) z := by
        rw [← lintegral_map ((measurable_directionWeight a).indicator hA) measurable_neg,
          (Measure.measurePreserving_neg (volume : Measure (Fin n → ℝ))).map_eq]
  have hcomp : Aᶜ = N ∪ Z := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_union]
    change ¬0 < gapMap σ i z ↔ z ∈ N ∨ z ∈ Z
    simp only [N, Z, Set.mem_ofPred_eq, not_lt]
    exact le_iff_lt_or_eq
  have hNZ : Disjoint N Z := by
    apply Set.disjoint_left.mpr
    intro z hzN hzZ
    simp only [N, Z, Set.mem_ofPred_eq] at hzN hzZ
    linarith
  have hcompl : ∫⁻ z in Aᶜ, directionWeight a z = ∫⁻ z in A, directionWeight a z := by
    rw [hcomp, lintegral_union hZ hNZ, setLIntegral_gapMap_eq_zero hn, add_zero, hneg]
  calc
    ∫⁻ z, directionWeight a z = ∫⁻ z in A ∪ Aᶜ, directionWeight a z := by simp
    _ = (∫⁻ z in A, directionWeight a z) + ∫⁻ z in Aᶜ, directionWeight a z :=
      lintegral_union hA.compl disjoint_compl_right
    _ = 2 * ∫⁻ z in A, directionWeight a z := by rw [hcompl, two_mul]
    _ = 2 * ∫⁻ z in gapCone B, directionWeight a z := by rw [hclosed]

/-- With exactly one zero optimal weight, the real Gaussian mass of the gap
cone is one half. -/
theorem coneMass_toReal_eq_half_of_unique_zero (hn : 0 < n)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (i : Fin (n + 1))
    (hi : ∀ j, B.weight j = 0 ↔ j = i) (hfin : ∫⁻ z, directionWeight a z ≠ ⊤) :
    (coneMass B).toReal = 1 / 2 := by
  let I : ℝ≥0∞ := ∫⁻ z in gapCone B, directionWeight a z
  have htotal : ∫⁻ z, directionWeight a z = 2 * I := lintegral_eq_two_mul_gapCone hn B i hi
  have hI0 : I ≠ 0 := by
    intro h
    apply lintegral_directionWeight_ne_zero a
    rw [htotal, h, mul_zero]
  have hItop : I ≠ ⊤ := by
    intro h
    apply hfin
    rw [htotal, h]
    simp
  have hIpos : 0 < I.toReal := ENNReal.toReal_pos hI0 hItop
  rw [coneMass, ENNReal.toReal_div, htotal, ENNReal.toReal_mul]
  norm_num only [ENNReal.toReal_ofNat]
  exact div_eq_iff (mul_ne_zero (by norm_num) hIpos.ne') |>.mpr (by ring)

end HearingTetrahedra.FourContactData
