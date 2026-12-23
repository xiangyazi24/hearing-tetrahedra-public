import HearingTetrahedra.CrossMoment.OUKilledDyadic
import HearingTetrahedra.CrossMoment.OUBridgeGauge
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Conjugation of the integrated OU mesh at every pair of endpoints.
The mesh is dyadic in original physical OU time, not in Brownian time. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace HearingTetrahedra.CrossMoment.OUWarpedGrid
open OUGaussianKernel OUKilledDyadic OUBridge

theorem smul_wedge {d : ℝ} (hd : 0 < d) (θ : ℝ) (x : Plane) :
    d • x ∈ wedge θ ↔ x ∈ wedge θ := by
  change (0 < d*x 0 ∧ 0 < Real.sin θ*(d*x 1)-Real.cos θ*(d*x 0)) ↔
    (0 < x 0 ∧ 0 < Real.sin θ*x 1-Real.cos θ*x 0)
  rw [show Real.sin θ*(d*x 1)-Real.cos θ*(d*x 0) =
    d*(Real.sin θ*x 1-Real.cos θ*x 0) by ring]
  simp only [mul_pos_iff_of_pos_left hd]

/-- Change variables on the wedge. The full area Jacobian is d². -/
theorem dilate_integral {d : ℝ} (hd : 0 < d) (θ : ℝ)
    (f : Plane → ℝ≥0∞) (hf : Measurable f) :
    ENNReal.ofReal (d^2) * (∫⁻ y in wedge θ, f (d • y)) = ∫⁻ z in wedge θ, f z := by
  let g := (wedge θ).indicator f
  have hg : Measurable g := hf.indicator (wedge_measurable θ)
  have hi (y : Plane) : (wedge θ).indicator (fun x : Plane ↦ f (d • x)) y = g (d • y) := by
    by_cases hy : y ∈ wedge θ
    · simp [g,hy,(smul_wedge hd θ y).2 hy]
    · have h' : d • y ∉ wedge θ := fun h ↦ hy ((smul_wedge hd θ y).1 h)
      simp [g,hy,h']
  have hsub : (∫⁻ y in wedge θ, f (d • y)) =
      ENNReal.ofReal ((d^2)⁻¹) * ∫⁻ z in wedge θ, f z := by
    calc
      _ = ∫⁻ y : Plane, g (d • y) := by
        rw [← lintegral_indicator (wedge_measurable θ)]
        exact lintegral_congr hi
      _ = ∫⁻ z, g z ∂Measure.map (fun y : Plane ↦ d • y) volume :=
        (lintegral_map hg (by fun_prop)).symm
      _ = _ := by
        rw [Measure.map_addHaar_smul volume hd.ne', Module.finrank_fin_fun,
          abs_of_pos (inv_pos.mpr (sq_pos_of_pos hd)), lintegral_smul_measure, smul_eq_mul]
        rw [show (∫⁻ z, g z) = ∫⁻ z in wedge θ, f z from
          lintegral_indicator (wedge_measurable θ) f]
  rw [hsub,← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg _),mul_inv_cancel₀ (pow_ne_zero _ hd.ne')]
  simp

/-- Ordered Brownian-time mesh obtained by evaluating b at physical binary subdivisions. -/
def brownGrid (θ : ℝ) (b : ℝ → ℝ) : ℕ → ℝ → ℝ → Plane → Plane → ℝ≥0∞
  | 0, s, r, x, z => ENNReal.ofReal (BridgeChainDensity.heat (b r-b s) x z)
  | n+1, s, r, x, z => ∫⁻ y in wedge θ,
      brownGrid θ b n s ((s+r)/2) x y * brownGrid θ b n ((s+r)/2) r y z

theorem measurable_brownGrid (θ : ℝ) (b : ℝ → ℝ) (n : ℕ) (s r : ℝ) :
    Measurable (fun p : Plane × Plane ↦ brownGrid θ b n s r p.1 p.2) := by
  induction n generalizing s r with
  | zero =>
    simp only [brownGrid, BridgeChainDensity.heat]
    unfold OUBridge.planarDensity OUGaussianKernel.sq
    fun_prop
  | succ n ih =>
    let m := (s+r)/2
    have hL : Measurable (fun p : (Plane × Plane) × Plane ↦ brownGrid θ b n s m p.1.1 p.2) :=
      (ih s m).comp (measurable_fst.fst.prodMk measurable_snd)
    have hR : Measurable (fun p : (Plane × Plane) × Plane ↦ brownGrid θ b n m r p.2 p.1.2) :=
      (ih m r).comp (measurable_snd.prodMk measurable_fst.snd)
    exact (hL.mul hR).lintegral_prod_right' (ν := volume.restrict (wedge θ))

def coeff (d : ℝ → ℝ) (V : ℝ → Plane → ℝ) (s r : ℝ) (x z : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal ((d r)^2 * V r z / V s x)

private theorem coeff_split (d : ℝ → ℝ) (V : ℝ → Plane → ℝ) {s m r : ℝ}
    (x y z : Plane) (hs : 0 < V s x) (hm : 0 < V m y) (hr : 0 < V r z) :
    coeff d V s m x y * coeff d V m r y z =
      ENNReal.ofReal ((d m)^2) * coeff d V s r x z := by
  unfold coeff
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (sq_nonneg _)]
  apply congrArg ENNReal.ofReal
  field_simp [hs.ne',hm.ne']

/-- The hypothesis is only the pointwise free one-step identity. -/
theorem grid_transport (θ T : ℝ) (b d : ℝ → ℝ) (V : ℝ → Plane → ℝ)
    (hd : ∀ s ∈ Icc (0:ℝ) T, 0 < d s)
    (hV : ∀ s ∈ Icc (0:ℝ) T, ∀ x, 0 < V s x)
    (h0 : ∀ s ∈ Icc (0:ℝ) T, ∀ r ∈ Icc (0:ℝ) T, s < r → ∀ x z,
      free (r-s) x z = coeff d V s r x z *
        brownGrid θ b 0 s r (d s • x) (d r • z))
    (n : ℕ) (s r : ℝ) (hs : s ∈ Icc (0:ℝ) T) (hr : r ∈ Icc (0:ℝ) T)
    (hsr : s < r) (x z : Plane) :
    grid θ n (r-s) x z =
      coeff d V s r x z * brownGrid θ b n s r (d s • x) (d r • z) := by
  induction n generalizing s r x z with
  | zero => exact h0 s hs r hr hsr x z
  | succ n ih =>
    let m := (s+r)/2
    have hsm : s<m := by dsimp [m]; linarith
    have hmr : m<r := by dsimp [m]; linarith
    have hm : m ∈ Icc (0:ℝ) T := ⟨hs.1.trans hsm.le,hmr.le.trans hr.2⟩
    let F := fun y : Plane ↦ brownGrid θ b n s m (d s • x) y *
      brownGrid θ b n m r y (d r • z)
    have hF : Measurable F :=
      ((measurable_brownGrid θ b n s m).comp (measurable_const.prodMk measurable_id)).mul
      ((measurable_brownGrid θ b n m r).comp (measurable_id.prodMk measurable_const))
    change (∫⁻ y in wedge θ, grid θ n ((r-s)/2) x y * grid θ n ((r-s)/2) y z) =
      coeff d V s r x z * ∫⁻ y in wedge θ, F y
    calc
      _ = ∫⁻ y in wedge θ, coeff d V s r x z *
          (ENNReal.ofReal ((d m)^2) * F (d m • y)) := by
        apply lintegral_congr
        intro y
        have hL := ih s m hs hm hsm x y
        have hR := ih m r hm hr hmr y z
        rw [show m-s=(r-s)/2 by dsimp [m]; ring] at hL
        rw [show r-m=(r-s)/2 by dsimp [m]; ring] at hR
        rw [hL,hR]
        calc
          _ = (coeff d V s m x y * coeff d V m r y z) * F (d m • y) := by
            dsimp only [F]; ac_rfl
          _ = _ := by rw [coeff_split d V x y z (hV s hs x) (hV m hm y) (hV r hr z)]; ac_rfl
      _ = _ := by
        rw [lintegral_const_mul' _ _ (show coeff d V s r x z ≠ ∞ from ENNReal.ofReal_ne_top),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,dilate_integral (hd m hm) θ F hF]

def elapsed (T s : ℝ) := OUBridgeGauge.duration (Real.exp T) (Real.exp s)
def dil (T s : ℝ) := OUBridgeGauge.dilation (Real.exp T) (Real.exp s)
def Vphys (T s : ℝ) (x : Plane) := OUBridgeGauge.gauge (Real.exp T) (Real.exp s) x

theorem grid_gauge (θ : ℝ) {T : ℝ} (hT : 0<T)
    (n : ℕ) {s r : ℝ} (hs : s ∈ Icc (0:ℝ) T) (hr : r ∈ Icc (0:ℝ) T)
    (hsr : s < r) (x z : Plane) :
    grid θ n (r-s) x z = coeff (dil T) (Vphys T) s r x z *
      brownGrid θ (elapsed T) n s r (dil T s • x) (dil T r • z) := by
  have hc : 1 < Real.exp T := Real.one_lt_exp_iff.mpr hT
  have ha {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : 1 ≤ Real.exp t ∧ Real.exp t ≤ Real.exp T :=
    ⟨Real.one_le_exp_iff.mpr ht.1,Real.exp_le_exp.mpr ht.2⟩
  have hV {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (y : Plane) : 0 < Vphys T t y := by
    change 0 < OUBridge.scale (Real.exp T) (OUBridgeGauge.fraction (Real.exp T) (Real.exp t)) * Real.exp _
    exact mul_pos (OUBridge.scale_pos (Real.exp_pos _) (OUBridgeGauge.fraction_mem hc (ha ht).1 (ha ht).2))
      (Real.exp_pos _)
  apply grid_transport θ T (elapsed T) (dil T) (Vphys T)
    (fun t ht ↦ OUBridgeGauge.dilation_pos hc (ha ht).1 (ha ht).2) (fun _ ht ↦ hV ht) _ n s r hs hr hsr x z
  intro a hA b hB hab u v
  unfold free
  rw [OUBridgeGauge.exponential_contraction, OUBridgeGauge.segment hc (ha hA).1
    (Real.exp_lt_exp.mpr hab) (ha hB).2]
  change ENNReal.ofReal ((dil T b)^2 *
      (BridgeChainDensity.heat (elapsed T b-elapsed T a) (dil T a • u) (dil T b • v) *
        (Vphys T b v / Vphys T a u))) =
    ENNReal.ofReal ((dil T b)^2 * Vphys T b v / Vphys T a u) *
      ENNReal.ofReal (BridgeChainDensity.heat _ _ _)
  rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (sq_nonneg _) (hV hB v).le) (hV hA u).le)]
  apply congrArg ENNReal.ofReal
  ring

theorem grid_diagonal (θ : ℝ) {T : ℝ} (hT : 0 < T) (n : ℕ) (x : Plane) :
    grid θ n T x x =
      ENNReal.ofReal (Real.exp T * Real.exp (-(Real.exp T-1)^2 * OUGaussianKernel.sq x /
        (4*brownTime (Real.exp T)))) * brownGrid θ (elapsed T) n 0 T x x := by
  have p := OUBridgeGauge.endpoints (Real.one_lt_exp_iff.mpr hT) x
  have h := grid_gauge θ hT n (s:=0) (r:=T) ⟨le_rfl,hT.le⟩ ⟨hT.le,le_rfl⟩ hT x x
  have h0 : dil T 0=1 := by simpa only [dil, Real.exp_zero] using p.1
  have h1 : dil T T=1 := p.2.1
  simp only [sub_zero,h0,h1,one_smul] at h
  rw [h]; congr 1
  unfold coeff
  rw [h1,one_pow,one_mul]
  simpa only [Vphys, Real.exp_zero] using congrArg ENNReal.ofReal p.2.2.2.2

end HearingTetrahedra.CrossMoment.OUWarpedGrid
