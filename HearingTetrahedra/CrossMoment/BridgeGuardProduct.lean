import HearingTetrahedra.CrossMoment.BridgePlanarDensity
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace HearingTetrahedra.CrossMoment.BridgeGuardProduct
open OUGaussianKernel BridgeInnovations BridgePlanarDensity BridgeChainDensity

def state {n : ℕ} (m : Plane) (y : Positions n) : Fin (n+1) → Plane := Fin.cons m y

private theorem state_prior {n : ℕ} (m : Plane) (y : Positions n) (i : Fin n) :
    state m y i.castSucc = prior m y i := by
  by_cases h : i.val=0
  · have hg : i.castSucc = 0 := Fin.ext h
    simp [state,prior,h,hg]
  · let j : Fin n := ⟨i.val-1,by omega⟩
    have hg : i.castSucc = j.succ := Fin.ext (by dsimp [j]; omega)
    simp only [state,prior,if_neg h,hg,Fin.cons_succ]; rfl

private def stepHeat {n : ℕ} (m : Plane) (t : Fin (n+1) → ℝ≥0)
    (y : Positions n) (i : Fin n) :=
  heat ((t i.succ:ℝ)-t i.castSucc) (state m y i.castSucc) (y i)

/-- The n consecutive observed segments and the last segment to the pinned endpoint. -/
def segments {n : ℕ} (m : Plane) (T : ℝ≥0) (t : Fin (n+1) → ℝ≥0)
    (y : Positions n) : Fin (n+1) → ℝ := Fin.snoc (stepHeat m t y)
      (heat ((T:ℝ)-t (Fin.last n)) (state m y (Fin.last n)) m)

private theorem telescope {n : ℕ} (f : Fin (n+1) → ℝ) (hf : ∀ i, 0 < f i) :
    (∏ i : Fin n, f i.succ / f i.castSucc) = f (Fin.last n)/f 0 := by
  rw [Finset.prod_div_distrib]
  have hd : (∏ i : Fin n, f i.castSucc) ≠ 0 :=
    (Finset.prod_pos (fun i _ ↦ hf i.castSucc)).ne'
  apply (div_eq_div_iff hd (hf 0).ne').2
  have hh := (Fin.prod_univ_succ f).symm.trans (Fin.prod_univ_castSucc f)
  nlinarith only [hh]

/-- Dividing by the initial return density is the complete finite normalization;
all interior potentials and all lower-triangular Jacobians have canceled. -/
theorem array_closed {n : ℕ} (m : Plane) (T : ℝ≥0) (t : Fin (n+1) → ℝ≥0)
    (h0 : t 0 = 0) (hm : StrictMono t) (ht : ∀ i, t i < T) (y : Positions n) :
    ENNReal.ofReal (heat T m m) * arrayDensity m T t y =
      ENNReal.ofReal (∏ i : Fin (n+1), segments m T t y i) := by
  let F (i : Fin (n+1)) := heat ((T:ℝ)-t i) (state m y i) m
  let K (i : Fin n) := transition ((t i.succ:ℝ)-t i.castSucc) ((T:ℝ)-t i.succ)
    m (prior m y i) (y i)
  have hF (i) : 0 < F i := heat_pos (sub_pos.mpr (by exact_mod_cast ht i)) _ _
  have hK (i : Fin n) : 0 ≤ K i := by
    have h₁ : 0 < (t i.succ:ℝ)-t i.castSucc := sub_pos.mpr (by exact_mod_cast hm (Fin.castSucc_lt_succ : i.castSucc < i.succ))
    have h₂ : 0 < (T:ℝ)-t i.succ := sub_pos.mpr (by exact_mod_cast ht i.succ)
    have hv := BridgeChainDensity.variance_pos h₁ h₂
    dsimp only [K,transition,normal]; positivity
  have loc (i : Fin n) : K i = stepHeat m t y i * (F i.succ / F i.castSucc) := by
    have h₁ : 0 < (t i.succ:ℝ)-t i.castSucc := sub_pos.mpr (by exact_mod_cast hm (Fin.castSucc_lt_succ : i.castSucc < i.succ))
    have h₂ : 0 < (T:ℝ)-t i.succ := sub_pos.mpr (by exact_mod_cast ht i.succ)
    have H := heat_split h₁ h₂ (state m y i.castSucc) (y i) m
    rw [show ((t i.succ:ℝ)-t i.castSucc)+((T:ℝ)-t i.succ) = (T:ℝ)-t i.castSucc by ring] at H
    have H' : stepHeat m t y i * F i.succ = F i.castSucc * K i := by
      have es : state m y i.succ = y i := by simp only [state,Fin.cons_succ]
      rw [state_prior] at H
      simp only [stepHeat,F,K,state_prior,es]
      exact H
    field_simp [(hF i.castSucc).ne']; linarith only [H']
  have hinit : F 0 = heat T m m := by simp [F,state,h0]
  change ENNReal.ofReal (heat T m m) * (∏ i, ENNReal.ofReal (K i)) = _
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hK i),← hinit,
    ← ENNReal.ofReal_mul (hF 0).le]
  apply congrArg ENNReal.ofReal
  simp_rw [loc]
  rw [Finset.prod_mul_distrib,telescope F hF,segments,Fin.prod_snoc]
  change F 0 * (_ * (F (Fin.last n)/F 0)) = _ * F (Fin.last n)
  field_simp [(hF 0).ne']

/-- On every strictly ordered deterministic interior mesh, the free planar return
kernel times the probability that the pinned Brownian samples stay in
the test set is the integral of all consecutive heat kernels, including the
last segment back to the pinned point. -/
theorem guard_free_product {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal B P) {n : ℕ}
    (m : Plane) (T : ℝ≥0) (t : Fin (n+1) → ℝ≥0) (h0 : t 0 = 0)
    (hm : StrictMono t) (ht : ∀ k, t k < T) {D : Set Plane} (hD : MeasurableSet D) :
    ENNReal.ofReal (heat T m m) * (Measure.pi fun _ : Fin 2 ↦ P)
      {w | ∀ i : Fin n, (fun j : Fin 2 ↦ pinned B (m j) T (t i.succ) (w j)) ∈ D} =
    ∫⁻ y in Set.univ.pi (fun _ : Fin n ↦ D),
      ENNReal.ofReal (∏ i : Fin (n+1), segments m T t y i) := by
  rw [guard_mass h m T t h0 hm ht hD]
  calc
    _ = ∫⁻ y in Set.univ.pi (fun _ : Fin n ↦ D),
          ENNReal.ofReal (heat T m m) * arrayDensity m T t y :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = _ := lintegral_congr (array_closed m T t h0 hm ht)

end HearingTetrahedra.CrossMoment.BridgeGuardProduct
