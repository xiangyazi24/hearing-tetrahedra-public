import HearingTetrahedra.CrossMoment.OUWarpedGrid
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace HearingTetrahedra.CrossMoment.OUGridFlatten
open OUGaussianKernel OUKilledDyadic OUWarpedGrid

def step (b : ℝ → ℝ) (s r : ℝ) (x z : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (BridgeChainDensity.heat (b r-b s) x z)

theorem step_meas (b : ℝ → ℝ) (s r : ℝ) :
    Measurable (fun p : Plane × Plane ↦ step b s r p.1 p.2) := by
  unfold step BridgeChainDensity.heat OUBridge.planarDensity OUGaussianKernel.sq
  fun_prop

attribute [local irreducible] step

/-- The empty interior list still includes the closing heat leg. -/
def line (θ : ℝ) (b : ℝ → ℝ) : List ℝ → ℝ → ℝ → Plane → Plane → ℝ≥0∞
  | [], s, r, x, z => step b s r x z
  | a::us, s, r, x, z => ∫⁻ y in wedge θ, step b s a x y * line θ b us a r y z

theorem line_meas (θ : ℝ) (b : ℝ → ℝ) (us : List ℝ) (s r : ℝ) :
    Measurable (fun p : Plane × Plane ↦ line θ b us s r p.1 p.2) := by
  induction us generalizing s r with
  | nil => exact step_meas b s r
  | cons a us ih =>
    have hL : Measurable (fun p : (Plane × Plane) × Plane ↦ step b s a p.1.1 p.2) :=
      (step_meas b s a).comp (measurable_fst.fst.prodMk measurable_snd)
    have hR : Measurable (fun p : (Plane × Plane) × Plane ↦ line θ b us a r p.2 p.1.2) :=
      (ih a r).comp (measurable_snd.prodMk measurable_fst.snd)
    exact (hL.mul hR).lintegral_prod_right' (ν := volume.restrict (wedge θ))

theorem line_append (θ : ℝ) (b : ℝ → ℝ) (us vs : List ℝ) (s m r : ℝ) (x z : Plane) :
    line θ b (us ++ m::vs) s r x z =
      ∫⁻ v in wedge θ, line θ b us s m x v * line θ b vs m r v z := by
  induction us generalizing s x with
  | nil => rfl
  | cons a us ih =>
    let A := step b s a x
    let B := line θ b us a m
    let C := fun v ↦ line θ b vs m r v z
    let μ := (volume : Measure Plane).restrict (wedge θ)
    have hA : Measurable A := (step_meas b s a).comp (measurable_const.prodMk measurable_id)
    have hB : Measurable (fun p : Plane × Plane ↦ B p.1 p.2) := line_meas θ b us a m
    have hC : Measurable C := (line_meas θ b vs m r).comp (measurable_id.prodMk measurable_const)
    have hj : Measurable (fun p : Plane × Plane ↦ A p.1 * (B p.1 p.2 * C p.2)) :=
      (hA.comp measurable_fst).mul (hB.mul (hC.comp measurable_snd))
    change (∫⁻ y, A y * line θ b (us ++ m::vs) a r y z ∂μ) =
      ∫⁻ v, (∫⁻ y, A y * B y v ∂μ) * C v ∂μ
    calc
      _ = ∫⁻ y, ∫⁻ v, A y * (B y v * C v) ∂μ ∂μ := by
        apply lintegral_congr
        intro y
        rw [ih a y,lintegral_const_mul (A y)
          (show Measurable (fun v => B y v * C v) from
            (hB.comp (measurable_const.prodMk measurable_id)).mul hC)]
      _ = ∫⁻ v, ∫⁻ y, A y * (B y v * C v) ∂μ ∂μ :=
        lintegral_lintegral_swap (f := fun y v ↦ A y * (B y v * C v)) hj.aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro v
        simp_rw [← mul_assoc]
        exact lintegral_mul_const (C v) (hA.mul (hB.comp (measurable_id.prodMk measurable_const)))

def marks : ℕ → ℝ → ℝ → List ℝ
  | 0, _, _ => []
  | n+1, s, r => marks n s ((s+r)/2) ++ ((s+r)/2)::marks n ((s+r)/2) r

theorem brownGrid_line (θ : ℝ) (b : ℝ → ℝ) (n : ℕ) (s r : ℝ) (x z : Plane) :
    brownGrid θ b n s r x z = line θ b (marks n s r) s r x z := by
  induction n generalizing s r x z with
  | zero => with_unfolding_all rfl
  | succ n ih =>
    change (∫⁻ v in wedge θ, brownGrid θ b n s ((s+r)/2) x v *
      brownGrid θ b n ((s+r)/2) r v z) = _
    simp only [marks,line_append]
    exact lintegral_congr (fun v ↦ congrArg₂ (·*·) (ih s _ x v) (ih _ r v z))

def pathMass (b : ℝ → ℝ) :
    (us : List ℝ) → ℝ → ℝ → Plane → Plane → (Fin us.length → Plane) → ℝ≥0∞
  | [], s, r, x, z, _ => step b s r x z
  | a::us, s, r, x, z, Y => step b s a x (Y 0) *
      pathMass b us a r (Y 0) z (fun i ↦ Y i.succ)

theorem pathMass_meas {α : Type*} [MeasurableSpace α] (b : ℝ → ℝ)
    (us : List ℝ) (s r : ℝ) (x z : α → Plane) (hx : Measurable x) (hz : Measurable z)
    (Y : α → Fin us.length → Plane) (hY : ∀ i, Measurable (fun w ↦ Y w i)) :
    Measurable (fun w ↦ pathMass b us s r (x w) (z w) (Y w)) := by
  induction us generalizing s x with
  | nil => exact (step_meas b s r).comp (hx.prodMk hz)
  | cons a us ih =>
    exact ((step_meas b s a).comp (hx.prodMk (hY 0))).mul
      (ih a (fun w ↦ Y w 0) (hY 0) (fun w i ↦ Y w i.succ) (fun i ↦ hY i.succ))

/-- Tonelli on the product of restricted Lebesgue measures. -/
theorem line_productMeasure (θ : ℝ) (b : ℝ → ℝ) (us : List ℝ) (s r : ℝ) (x z : Plane) :
    line θ b us s r x z =
      ∫⁻ Y : Fin us.length → Plane, pathMass b us s r x z Y
        ∂Measure.pi (fun _ ↦ (volume : Measure Plane).restrict (wedge θ)) := by
  let μ := (volume : Measure Plane).restrict (wedge θ)
  induction us generalizing s x with
  | nil =>
    change step b s r x z = ∫⁻ _ : Fin 0 → Plane, step b s r x z ∂Measure.pi (fun _ ↦ μ)
    rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ μ)]
    simp
  | cons a us ih =>
    let G := fun p : Plane × (Fin us.length → Plane) ↦
      step b s a x p.1 * pathMass b us a r p.1 z p.2
    have hQ : Measurable (fun p : Plane × (Fin us.length → Plane) ↦
        pathMass b us a r p.1 z p.2) :=
      pathMass_meas b us a r _ _ measurable_fst measurable_const _ (fun i ↦
        (measurable_pi_apply i).comp measurable_snd)
    have hG : Measurable G :=
      ((step_meas b s a).comp (measurable_const.prodMk measurable_fst)).mul hQ
    have hP := measurePreserving_piFinSuccAbove (fun _ : Fin (us.length+1) ↦ μ) 0
    change (∫⁻ y, step b s a x y * line θ b us a r y z ∂μ) =
      ∫⁻ Y : Fin (us.length+1) → Plane, step b s a x (Y 0) *
        pathMass b us a r (Y 0) z (fun i ↦ Y i.succ) ∂Measure.pi (fun _ ↦ μ)
    calc
      _ = ∫⁻ y, ∫⁻ Z : Fin us.length → Plane, G (y,Z) ∂Measure.pi (fun _ ↦ μ) ∂μ := by
        apply lintegral_congr
        intro y
        dsimp only [G]
        rw [ih a y,lintegral_const_mul (step b s a x y)
          (pathMass_meas b us a r _ _ measurable_const measurable_const _ (fun i ↦ measurable_pi_apply i))]
      _ = ∫⁻ p, G p ∂μ.prod (Measure.pi (fun _ : Fin us.length ↦ μ)) :=
        (lintegral_prod _ hG.aemeasurable).symm
      _ = _ := (hP.lintegral_comp hG).symm

/-- Full-dimensional wedge cylinder. -/
theorem brownGrid_array (θ : ℝ) (b : ℝ → ℝ) (n : ℕ) (s r : ℝ) (x z : Plane) :
    brownGrid θ b n s r x z =
      ∫⁻ Y : Fin (marks n s r).length → Plane in univ.pi (fun _ ↦ wedge θ),
        pathMass b (marks n s r) s r x z Y := by
  rw [brownGrid_line, line_productMeasure]
  change (∫⁻ Y, _ ∂Measure.pi (fun _ : Fin (marks n s r).length ↦
      (volume : Measure Plane).restrict (wedge θ))) =
    ∫⁻ Y, _ ∂(Measure.pi (fun _ : Fin (marks n s r).length ↦ (volume : Measure Plane))).restrict _
  rw [Measure.restrict_pi_pi]

private theorem uncurry_tail {α : Type*} {n : ℕ} (u : Fin (n+1) → α) :
    Fin.cons (u 0) (fun j ↦ u j.succ) = u := by
  funext j
  exact Fin.cases (by simp) (fun i ↦ by simp) j

/-- The N consecutive interior arrival factors, followed by the closing factor. -/
theorem pathMass_product (b : ℝ → ℝ) (us : List ℝ) (s r : ℝ) (x z : Plane)
    (Y : Fin us.length → Plane) :
    pathMass b us s r x z Y =
      (∏ i : Fin us.length, step b (Fin.cons (α := fun _ => ℝ) s us.get i.castSucc) (us.get i)
        (Fin.cons (α := fun _ => Plane) x Y i.castSucc) (Y i)) *
      step b (Fin.cons (α := fun _ => ℝ) s us.get (Fin.last us.length)) r
        (Fin.cons (α := fun _ => Plane) x Y (Fin.last us.length)) z := by
  induction us generalizing s x with
  | nil => simp [pathMass]
  | cons a us ih =>
    have hlist : (a::us).get = Fin.cons a us.get := by
      funext i
      exact Fin.cases (by simp) (fun j ↦ by simp) i
    rw [pathMass,ih a (Y 0) (fun i ↦ Y i.succ),uncurry_tail Y]
    simp only [List.length_cons,Fin.prod_univ_succ]
    simp only [hlist,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,
      Fin.castSucc_succ,Fin.cons_last]
    ac_rfl

end HearingTetrahedra.CrossMoment.OUGridFlatten
