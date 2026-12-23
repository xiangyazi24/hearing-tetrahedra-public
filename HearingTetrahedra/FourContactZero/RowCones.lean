import HearingTetrahedra.BridgeGerm.ConeMass
import HearingTetrahedra.FourContactZero.GaussianSectors
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The cone of a row of points

The admissible displacements of an order are the balanced combinations of its cumulative points with
nonnegative coefficients at the points of weight zero.  The Gaussian mass of these displacements is the
Gaussian measure of this cone, and does not change under signed translations of the points.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.FourContactZero

open BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Balanced combinations of points with nonnegative coefficients at the points of weight zero. -/
def rowCone {K : Type*} [Fintype K] (p : K → V) (w : K → ℝ) : Set V :=
  {y | ∃ g : K → ℝ, ∑ k, g k = 0 ∧ (∀ k, w k = 0 → 0 ≤ g k) ∧ ∑ k, g k • p k = y}

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The Gaussian measure of the cone of a row does not change under a reindexed similarity. -/
theorem gaussMeasure_rowCone_transport {K : Type*} [Fintype K] {p q : K → V} (w : K → ℝ)
    (τ : Equiv.Perm K) {e : ℝ} (he : e ≠ 0) (t : V) (hq : ∀ k, q k = e • p (τ k) + t) :
    gaussMeasure V (rowCone q (w ∘ τ)) = gaussMeasure V (rowCone p w) := by
  have hsum {g : K → ℝ} (hg : ∑ k, g k = 0) :
      ∑ k, g k • q k = e • ∑ k, g (τ.symm k) • p k := by
    simp only [hq, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hg, zero_smul, add_zero]
    rw [Finset.smul_sum, ← Equiv.sum_comp τ fun k => e • g (τ.symm k) • p k]
    exact Finset.sum_congr rfl fun k _ => by rw [Equiv.symm_apply_apply, smul_comm]
  -- positive factors
  have key {e' : ℝ} (he' : 0 < e') (p' : K → V) (hsum' : ∀ g : K → ℝ, ∑ k, g k = 0 →
      ∑ k, g k • q k = e' • ∑ k, g (τ.symm k) • p' k) : rowCone q (w ∘ τ) = rowCone p' w := by
    ext y
    constructor
    · rintro ⟨g, hg, hg0, rfl⟩
      refine ⟨fun k => e' * g (τ.symm k), ?_, fun k hk => ?_, ?_⟩
      · rw [← Finset.mul_sum, Equiv.sum_comp τ.symm g, hg, mul_zero]
      · exact mul_nonneg he'.le (hg0 _ (by rw [Function.comp_apply, Equiv.apply_symm_apply, hk]))
      · rw [hsum' g hg, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => mul_smul _ _ _
    · rintro ⟨g, hg, hg0, rfl⟩
      have h0 : ∑ k, e'⁻¹ * g (τ k) = 0 := by
        rw [← Finset.mul_sum, Equiv.sum_comp τ g, hg, mul_zero]
      refine ⟨fun k => e'⁻¹ * g (τ k), h0, fun k hk => ?_, ?_⟩
      · exact mul_nonneg (inv_pos.mpr he').le (hg0 _ hk)
      · rw [hsum' _ h0, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Equiv.apply_symm_apply, smul_smul, mul_inv_cancel_left₀ he'.ne']
  rcases lt_or_gt_of_ne he with h | h
  · rw [key (neg_pos.mpr h) (fun k => -p k) fun g hg => by
      rw [hsum hg]
      simp only [smul_neg, Finset.sum_neg_distrib, neg_smul, neg_neg], ← gaussMeasure_neg]
    congr 1
    ext y
    constructor
    · rintro ⟨g, hg, hg0, hy⟩
      refine ⟨g, hg, hg0, ?_⟩
      simp only [smul_neg, Finset.sum_neg_distrib, neg_inj] at hy
      exact hy
    · rintro ⟨g, hg, hg0, hy⟩
      refine ⟨g, hg, hg0, ?_⟩
      simp only [smul_neg, Finset.sum_neg_distrib, neg_inj]
      exact hy
  · rw [key h p fun g hg => hsum hg]

variable {n : ℕ} {a : Fin (n + 1) → V}

/-- The Gaussian weight in the coordinates of a basis is a multiple of the Gaussian measure. -/
theorem exists_directionWeight_scale (hdim : Module.finrank ℝ V = n)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      ∀ S : Set V, ∫⁻ z in {z : Fin n → ℝ | ∑ j, z j • a j.succ ∈ S}, directionWeight a z =
        c * gaussMeasure V S := by
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hb (by rw [hdim, Fintype.card_fin])
  let L : (Fin n → ℝ) ≃ₗ[ℝ] V := b.equivFun.symm
  have hL (z : Fin n → ℝ) : L z = ∑ j, z j • a j.succ := by
    simp [L, b, Module.Basis.equivFun_symm_apply]
  have hemb : MeasurableEmbedding L := L.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  let μ : Measure V := (volume : Measure (Fin n → ℝ)).map L
  have hμ : Measure.IsAddHaarMeasure μ := Measure.MapLinearEquiv.isAddHaarMeasure volume L
  refine ⟨Measure.addHaarScalarFactor μ volume, ?_, ENNReal.coe_ne_top, fun S => ?_⟩
  · rw [Ne, ENNReal.coe_eq_zero]
    exact (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne'
  have h1 : μ = Measure.addHaarScalarFactor μ volume • (volume : Measure V) :=
    Measure.isAddLeftInvariant_eq_smul μ volume
  have h2 : {z : Fin n → ℝ | ∑ j, z j • a j.succ ∈ S} = L ⁻¹' S := by
    ext z
    rw [mem_preimage, hL]
    rfl
  have h3 (z : Fin n → ℝ) : directionWeight a z = ENNReal.ofReal (Real.exp (-‖L z‖ ^ 2)) := by
    rw [hL]
    rfl
  rw [h2, gaussMeasure_apply]
  simp only [h3]
  rw [← hemb.lintegral_map (μ := volume.restrict (L ⁻¹' S))
    (fun y => ENNReal.ofReal (Real.exp (-‖y‖ ^ 2))), ← hemb.restrict_map]
  change ∫⁻ y in S, ENNReal.ofReal (Real.exp (-‖y‖ ^ 2)) ∂μ = _
  refine (congrArg (fun ν : Measure V => ∫⁻ y in S, ENNReal.ofReal (Real.exp (-‖y‖ ^ 2)) ∂ν) h1).trans ?_
  rw [Measure.restrict_smul, lintegral_smul_measure]
  rfl

/-- The Gaussian measure is finite if the Gaussian weight is integrable. -/
theorem gaussMeasure_univ_ne_top (hdim : Module.finrank ℝ V = n)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (hfin : ∫⁻ z, directionWeight a z ≠ ⊤) : gaussMeasure V univ ≠ ⊤ := by
  obtain ⟨c, hc, -, h⟩ := exists_directionWeight_scale hdim hb
  have h1 := h univ
  simp only [mem_univ, ofPred_true, Measure.restrict_univ] at h1
  intro h2
  rw [h2, ENNReal.mul_top hc] at h1
  exact hfin h1

/-- **The mass of an order as the measure of the cone of its cumulative points.** -/
theorem coneMass_eq_rowCone (ha : ∑ i, a i = 0) (hdim : Module.finrank ℝ V = n)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) {σ : Equiv.Perm (Fin n)}
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) :
    coneMass B = gaussMeasure V (rowCone (fun k : Fin (n + 1) => orderPoint a σ k) B.weight) /
      gaussMeasure V univ := by
  obtain ⟨c, hc, hc', h⟩ := exists_directionWeight_scale hdim hb
  have h1 := h univ
  simp only [mem_univ, ofPred_true, Measure.restrict_univ] at h1
  have h2 : gapCone B = {z : Fin n → ℝ | ∑ j, z j • a j.succ ∈
      {y | -y ∈ rowCone (fun k : Fin (n + 1) => orderPoint a σ k) B.weight}} := by
    ext z
    constructor
    · intro hz
      exact ⟨fun k => orderGap 0 z σ k, sum_orderGap _ _ σ, hz, sum_orderGap_smul ha 0 z σ⟩
    · rintro ⟨g, hg, hg0, hy⟩ k hk
      have h3 := orderGap_positions g σ hg
      have h4 := sum_orderGap_smul ha 0 (positions g σ) σ
      simp only [h3] at h4
      have h5 : ∑ j, (positions g σ j - z j) • a j.succ = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [sub_eq_zero, ← neg_inj, ← h4]
        exact hy
      have h6 : positions g σ = z :=
        funext fun j => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hb _ h5 j)
      rw [← h6, h3]
      exact hg0 k hk
  rw [coneMass, h1, h2, h, gaussMeasure_neg]
  exact ENNReal.mul_div_mul_left _ _ hc hc'

end HearingTetrahedra.FourContactZero
