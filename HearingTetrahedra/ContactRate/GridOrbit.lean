import HearingTetrahedra.ContactRate.GridEnergy
import HearingTetrahedra.ContactRate.Cases
import HearingTetrahedra.ContactTypes.OrderTransport

/-! # All chronological orders of the physical Gaussian score

Sort by time even in the presence of equal marks. An order fixes a row
and a vertex permutation for every mesh size and every set of times;
no extremizing order or positivity of contact weights is assumed.
-/

noncomputable section

namespace HearingTetrahedra.ContactRate.GridOrbit

open TetraGram CumulativeOrders ContactTypes WithLp
open scoped BigOperators

/-- The coefficients before chronological sorting. -/
def faceWeight (v : Face → Point) (i : Face) (r : Fin 3) : ℝ :=
  ((3 * volume v)⁻¹ • steps v i) r

private theorem exponent_centered (p : Face → Point) (g : Face → ℝ) {Z : ℝ}
    (hZ : 0 < Z) (hg : ∑ i, g i = Z) :
    gapExponent p g Z =
      ∑ i, g i * ‖p i - mean p (fun j => g j / Z)‖^2 := by
  have h0 (i : Face) : g i - Z * (g i / Z) = 0 := by
    field_simp [hZ.ne']
    ring
  have he := gapVariance_eq p g (fun j => g j / Z) (N := Z) (R := 0) hZ hg
  simp only [h0] at he
  have hz : mean p (fun _ => 0) = 0 := by simp [mean]
  simpa [hz, mul_neg, Finset.sum_neg_distrib] using he

/-- A signed translation and simultaneous vertex relabeling preserve the
geometric exponent. Durations must be pulled back by the inverse map. -/
theorem transport (p q : Face → Point) (g : Face → ℝ) {Z e : ℝ}
    (hZ : 0 < Z) (hg : ∑ i, g i = Z) (he : |e| = 1)
    (a : Point) (τ : Equiv.Perm Face) (hq : ∀ i, q i = e • p (τ i) + a) :
    gapExponent q g Z = gapExponent p (g ∘ τ.symm) Z := by
  let w : Face → ℝ := fun i => g i/Z
  let c : Point := mean p (fun j => g (τ.symm j)/Z)
  have hw : ∑ i, w i = 1 := by
    dsimp [w]
    rw [← Finset.sum_div,hg,div_self hZ.ne']
  have hc : (∑ i, w i • p (τ i)) = c := by
    simpa only [c,mean,w,Equiv.symm_apply_apply] using
      (Equiv.sum_comp τ (fun j => (g (τ.symm j)/Z) • p j))
  have hm : mean q w = e • c + a := by
    calc
      _ = ∑ i, (e • (w i • p (τ i)) + w i • a) := by
        change (∑ i, w i • q i) = _
        apply Finset.sum_congr rfl
        intro i _
        rw [hq,smul_add,smul_comm (w i) e]
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.smul_sum,hc,← Finset.sum_smul,hw,one_smul]
  have hd (i : Face) : ‖q i - mean q w‖ = ‖p (τ i) - c‖ := by
    rw [hq,hm,add_sub_add_right_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,he,one_mul]
  have hg' : (∑ i, (g ∘ τ.symm) i) = Z := (Equiv.sum_comp τ.symm g).trans hg
  rw [exponent_centered _ _ hZ hg,exponent_centered _ _ hZ hg']
  change (∑ i, g i * ‖q i - mean q w‖^2) =
    ∑ j, g (τ.symm j) * ‖p j - c‖^2
  simp_rw [hd]
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.sum_comp τ (fun j => g (τ.symm j) * ‖p j - c‖^2))

/-- The unpermuted order on the relabeled faces is row one, whose closing
normal is enforced by the outward-area balance. -/
private def orderedPoints (v : Face → Point) (π : Equiv.Perm Face) (i : Face) : Point :=
  (3 * volume v)⁻¹ • cumulativeOrdersOfSteps (steps v ∘ π) 1 i

private theorem balanced (v : Face → Point) :
    steps v 0 + steps v 1 + steps v 2 + steps v 3 = 0 := by
  have hb := congrArg (toLp 2) (AreaNormals.outward_balance v (Equiv.refl Face))
  simpa only [steps,Equiv.refl_apply,toLp_add,toLp_zero] using hb

private theorem ordered_weights (v : Face → Point) (π : Equiv.Perm Face) :
    (faceWeight v ∘ π) = GridEnergy.weights (orderedPoints v π) := by
  have hb : steps v (π 0) + steps v (π 1) + steps v (π 2) + steps v (π 3) = 0 := by
    simpa only [Fin.sum_univ_four,balanced] using Equiv.sum_comp π (steps v)
  funext i r
  have hr := congrArg (fun x : Point => x r) hb
  simp only [PiLp.add_apply,PiLp.zero_apply] at hr
  have h3 : steps v (π 3) r = -steps v (π 0) r - steps v (π 1) r - steps v (π 2) r := by
    linarith only [hr]
  fin_cases i <;> simp [Function.comp_apply,faceWeight,GridEnergy.weights,
    orderedPoints,cumulativeOrdersOfSteps,cumulativeOrders,Matrix.cons_val,smul_eq_mul,h3]
  ring

/-- Uniform physical row and vertex orbit for a chronological label order.
The witnesses do not depend on the times or even the grid size. -/
theorem labelled_energy (v : Face → Point) (π : Equiv.Perm Face) :
    ∃ (k : Fin 3) (τ : Equiv.Perm Face), ∀ {N : ℕ}, 0 < N →
      ∀ t : Face → Fin N, Monotone (t ∘ π) →
        GridGaussian.energy (gridCoeff (faceWeight v) t) =
          gapExponent (normalizedPoints v k) (GridEnergy.duration (t ∘ π) ∘ τ.symm) N := by
  obtain ⟨κ,H⟩ := orderRel_perm (steps v) (balanced v) π
  obtain ⟨e,a,τ,he,hq⟩ := H 1
  refine ⟨κ 1,τ,?_⟩
  intro N hN t ht
  let c : ℝ := (3 * volume v)⁻¹
  have hQ (i : Face) : orderedPoints v π i =
      e • normalizedPoints v (κ 1) (τ i) + c • a := by
    change c • cumulativeOrdersOfSteps (steps v ∘ π) 1 i =
      e • (c • cumulativeOrdersOfSteps (steps v) (κ 1) (τ i)) + c • a
    rw [hq, smul_add, smul_comm c e]
  have hs : (GridGaussian.step (faceWeight v) (fun i => (t i).val) :
        Fin N × Fin 3 → ℝ) =
      GridGaussian.step (faceWeight v ∘ π) (fun i => ((t ∘ π) i).val) := by
    funext j
    exact (Equiv.sum_comp π
      (fun i => if j.1.val < (t i).val then faceWeight v i j.2 else 0)).symm
  unfold gridCoeff
  rw [hs,ordered_weights,GridEnergy.energy_eq hN _ (t ∘ π) ht]
  exact transport _ _ _ (by exact_mod_cast hN) (GridEnergy.duration_total _) he _ τ hQ

/-- The real durations and the bounded integer schedule code agree exactly,
also on the tied strata. -/
theorem duration_chrono {N : ℕ} (s : Face → Fin N) (hs : Monotone s) (j : Face) :
    GridEnergy.duration s j = (chronoGap s j : ℝ) := by
  have h01 : (s 0).val ≤ (s 1).val := hs (by decide : (0:Face) ≤ 1)
  have h12 : (s 1).val ≤ (s 2).val := hs (by decide : (1:Face) ≤ 2)
  have h23 : (s 2).val ≤ (s 3).val := hs (by decide : (2:Face) ≤ 3)
  have h03 : (s 0).val ≤ (s 3).val := h01.trans (h12.trans h23)
  have hb : (s 3).val - (s 0).val ≤ N :=
    (Nat.sub_le _ _).trans (s 3).isLt.le
  rw [GridEnergy.duration_values s hs]
  fin_cases j <;> simp [chronoGap,Matrix.cons_val,Nat.cast_sub hb,
    Nat.cast_sub h01,Nat.cast_sub h12,Nat.cast_sub h23,Nat.cast_sub h03]
  ring

/-- All labelled schedules are bounded by the corresponding twenty-four physical gap sums. No
schedule-to-row identification remains a hypothesis. -/
theorem physical_anchor_bound (v : Face → Point) :
    ∃ row : Equiv.Perm Face → Fin 3, ∀ {N : ℕ}, 0 < N →
      (∑ t : Face → Fin N, Real.exp (GridGaussian.energy (gridCoeff (faceWeight v) t))) ≤
        ∑ π : Equiv.Perm Face, ∑ _u : Fin N, ∑ g ∈ gapSimplex N,
          Real.exp (gapExponent (normalizedPoints v (row π)) (fun i => ((g i).val:ℝ)) N) := by
  classical
  choose k τ h using labelled_energy v
  refine ⟨k,?_⟩
  intro N hN
  apply anchorSum_le_physicalRows v (faceWeight v) N k (fun π => (τ π).symm)
  intro π t ht
  rw [h π hN t (stableClass_mono ht)]
  congr 1
  funext i
  exact duration_chrono _ (stableClass_mono ht) ((τ π).symm i)

end HearingTetrahedra.ContactRate.GridOrbit
