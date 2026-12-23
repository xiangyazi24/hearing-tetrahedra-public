import HearingTetrahedra.GermFormula.BlockFiniteBarrier
import HearingTetrahedra.GermFormula.BlockElapsedGrid
import HearingTetrahedra.GermFormula.BlockWallOffDiagonal

/-! # Endpoint tests on the unpinned one-wall dyadic path

The terminal test is arbitrary Borel and bounded by one, enough to identify
the endpoint subprobability measure on every Borel set. The input samples
are the scalar motion at elapsed physical times, not a pinned bridge.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Filter Finset Set MeasureTheory BridgeLaw
open scoped ENNReal Topology BigOperators

private theorem endpoint_measurable_last (n : ℕ) : Measurable (lastPoint n) := by
  cases n <;> first | exact measurable_const | exact measurable_pi_apply _

private theorem endpoint_measurable_mark (b : ℝ) : Measurable (safeMark b) :=
  measurable_const.indicator measurableSet_Iic

private theorem endpoint_measurable_init (n : ℕ) :
    Measurable (Fin.init : (Fin (n+1) → ℝ) → Fin n → ℝ) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply i.castSucc

private theorem endpoint_measurable_mass (b h : ℝ) (n : ℕ) : Measurable (pathMass b h n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (((ih.comp (endpoint_measurable_init n)).mul
      ((measurable_gaussDensity h).comp ((measurable_pi_apply _).sub
      ((endpoint_measurable_last n).comp (endpoint_measurable_init n))))).mul
      ((endpoint_measurable_mark b).comp (measurable_pi_apply _)))

private lemma endpoint_init_positions {n : ℕ} (d : Fin (n+1) → ℝ) :
    Fin.init (positions d) = positions (Fin.init d) := by
  funext i
  simp only [positions,Fin.init_def]
  exact (Fin.partialSum_init (f := d) i.succ).symm

private lemma endpoint_last_positions {n : ℕ} (d : Fin n → ℝ) :
    lastPoint n (positions d) = Fin.partialSum d (Fin.last n) := by
  cases n with
  | zero => simp [lastPoint]
  | succ n => simp only [lastPoint,positions,Fin.succ_last]

private theorem endpoint_measured_product {n : ℕ} (b h : ℝ) (d : Fin n → ℝ) :
    pathMass b h n (positions d) =
      (∏ i, gaussDensity h (d i)) * (∏ i, safeMark b (positions d i)) := by
  induction n with
  | zero => simp [pathMass]
  | succ n ih =>
    rw [pathMass,endpoint_init_positions,ih,Fin.prod_univ_castSucc (fun i => gaussDensity h (d i)),
      Fin.prod_univ_castSucc (fun i => safeMark b (positions d i))]
    have hstep : positions d (Fin.last n)-lastPoint n (positions (Fin.init d)) = d (Fin.last n) := by
      rw [endpoint_last_positions,Fin.partialSum_init,positions,Fin.partialSum_succ,add_sub_cancel_left]
    rw [hstep]
    have hi (i : Fin n) : positions (Fin.init d) i = positions d i.castSucc :=
      congrFun (endpoint_init_positions d).symm i
    simp_rw [hi]
    ac_rfl

/-- Increments telescope exactly to the true position at a grid node. -/
theorem endpoint_positions_elapsed (h : ℝ) (n : ℕ) (w : BridgeSpace ℝ) (i : Fin n) :
    positions (elapsedIncrement h n w) i = motion (((i:ℝ)+1)*h) w := by
  have aux (j : Fin (n+1)) :
      Fin.partialSum (elapsedIncrement h n w) j = motion ((j:ℝ)*h) w := by
    induction j using Fin.induction with
    | zero => simp [motion_zero]
    | succ j ih =>
      rw [Fin.partialSum_succ,ih]
      simp only [elapsedIncrement,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
      abel
  simpa [positions] using aux i.succ

/-- An elapsed positive mesh and its terminal sample, with no pinning. -/
theorem block_endpoint_wall_grid (b : ℝ) {h : ℝ} (hh : 0<h) (m : ℕ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w, (∏ i : Fin (m+1), safeMark b (motion (((i:ℝ)+1)*h) w)) *
      F (motion (((m+1:ℕ):ℝ)*h) w) ∂bridgeProb ℝ) =
      ∫⁻ x in Iic b, halfLine b h m x * F x := by
  let n := m+1
  let P := fun d : Fin n → ℝ =>
    (∏ i, safeMark b (positions d i)) * F (lastPoint n (positions d))
  let K := fun y : Fin n → ℝ => pathMass b h n y * F (lastPoint n y)
  have hpos : Measurable (positions (n:=n)) :=
    measurable_pi_lambda _ (fun _ => measurable_partialSum _)
  have hP : Measurable P := (Finset.measurable_prod _ (fun i _ =>
    (endpoint_measurable_mark b).comp (measurable_partialSum i.succ))).mul
      (hF.comp ((endpoint_measurable_last n).comp hpos))
  have hK : Measurable K := (endpoint_measurable_mass _ _ _).mul (hF.comp (endpoint_measurable_last _))
  have := isProbabilityMeasure_gaussMeasure (V:=ℝ) hh
  calc
    _ = ∫⁻ w, P (elapsedIncrement h n w) ∂bridgeProb ℝ := by
      apply lintegral_congr
      intro w
      dsimp only [P,n,lastPoint]
      simp only [endpoint_positions_elapsed,Fin.val_last,Nat.cast_add,Nat.cast_one]
    _ = ∫⁻ d, P d ∂Measure.pi (fun _ : Fin n => gaussMeasure ℝ h) := by
      rw [← lintegral_map hP (measurable_elapsedIncrement _ _),map_elapsedIncrement hh]
    _ = ∫⁻ d : Fin n → ℝ, K (positions d) := by
      have : IsProbabilityMeasure ((volume : Measure ℝ).withDensity (gaussDensity h)) :=
        isProbabilityMeasure_gaussMeasure (V:=ℝ) hh
      change (∫⁻ d, P d ∂Measure.pi (fun _ : Fin n =>
        (volume : Measure ℝ).withDensity (gaussDensity h))) = _
      rw [lintegral_pi_withDensity _ (measurable_gaussDensity h) (fun _ => ENNReal.ofReal_lt_top)
        n hP,← volume_pi]
      apply lintegral_congr
      intro d
      simp only [K,P,endpoint_measured_product,mul_assoc]
    _ = ∫⁻ y : Fin n → ℝ, K y := by
      rw [volume_pi]
      have H := lintegral_partialSum (volume : Measure ℝ) n 0 hK
      simp only [zero_add] at H
      exact H
    _ = _ := positions_kernel b h m hF

private theorem endpoint_density_le {T : ℝ} (hT : 0<T) (b x : ℝ) {n : ℕ} (hn : n≠0) :
    halfLine b (T/n) (n-1) x ≤ gaussDensity T x := by
  have hp : (0:ℝ)<n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hi : n-1+1=n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)
  have hh := halfLine_le_free_any b (div_pos hT hp) (n-1) x
  rwa [hi,show (n:ℝ)*(T/n)=T by field_simp] at hh

/-- The pointwise half-line image formula, in nonnegative-density form. -/
theorem endpoint_density_limit {T b x : ℝ} (hT : 0<T) (hb : 0≤b) (hx : x≤b) :
    Tendsto (fun k : ℕ => halfLine b (T/(2^k:ℕ)) (2^k-1) x) atTop
      (𝓝 (ENNReal.ofReal (gaussKernel T x-gaussKernel T (2*b-x)))) := by
  have hr := wallGrid_tendsto_reflection hT (sub_nonneg.mpr hx) hb
  have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
  have he : b-(b-x)=x := by ring
  have he' : b-x+b=2*b-x := by ring
  have hf (k : ℕ) : halfLine b (T/(2^k:ℕ)) (2^k-1) x ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (endpoint_density_le hT b x (pow_ne_zero k two_ne_zero))
  simpa only [Function.comp_def,wallGrid,he,he',ENNReal.ofReal_toReal (hf _)] using hc

/-- Uniform Gaussian domination allows passage under an arbitrary bounded
Borel test. -/
theorem endpoint_test_wall_limit {T b : ℝ} (hT : 0<T) (hb : 0≤b)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) (hF1 : ∀ x, F x≤1) :
    Tendsto (fun k : ℕ => ∫⁻ x in Iic b, halfLine b (T/(2^k:ℕ)) (2^k-1) x * F x)
      atTop (𝓝 (∫⁻ x in Iic b, ENNReal.ofReal (gaussKernel T x-gaussKernel T (2*b-x))*F x)) := by
  have := isProbabilityMeasure_gaussMeasure (V:=ℝ) hT
  have mass : (∫⁻ x : ℝ, gaussDensity T x) = 1 := by
    have hm : gaussMeasure ℝ T Set.univ = 1 := measure_univ
    simpa [gaussMeasure,withDensity_apply _ MeasurableSet.univ] using hm
  apply tendsto_lintegral_of_dominated_convergence (fun x : ℝ => gaussDensity T x)
  · intro k
    exact (measurable_halfLine _ _ _).mul hF
  · intro k
    refine ae_of_all _ (fun x => ?_)
    exact (mul_le_mul' (endpoint_density_le hT b x (pow_ne_zero k two_ne_zero))
      (hF1 x)).trans_eq (mul_one _)
  · exact ne_top_of_le_ne_top (by simp [mass]) (setLIntegral_le_lintegral _ _)
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    exact ENNReal.Tendsto.mul_const (endpoint_density_limit hT hb hx)
      (Or.inr (ne_top_of_le_ne_top (by simp) (hF1 x)))

/-- Direct convergence of the finite Gaussian path laws tested at
the terminal point. -/
theorem block_dyadic_wall_endpoint {T b : ℝ} (hT : 0<T) (hb : 0≤b)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) (hF1 : ∀ x, F x≤1) :
    Tendsto (fun k : ℕ => ∫⁻ w, (∏ i : Fin (2^k),
        safeMark b (motion (((i:ℝ)+1)*(T/(2^k:ℕ))) w)) *
        F (motion T w) ∂bridgeProb ℝ) atTop
      (𝓝 (∫⁻ x in Iic b, ENNReal.ofReal (gaussKernel T x-gaussKernel T (2*b-x))*F x)) := by
  convert endpoint_test_wall_limit hT hb hF hF1 using 1
  funext k
  have key : ∀ m n : ℕ, n = m+1 →
      (∫⁻ w, (∏ i : Fin n, safeMark b (motion (((i:ℝ)+1)*(T/(n:ℝ))) w)) *
        F (motion T w) ∂bridgeProb ℝ) = ∫⁻ x in Iic b, halfLine b (T/(n:ℝ)) (n-1) x * F x := by
    intro m n hn
    subst hn
    have hm0 : ((m+1:ℕ):ℝ) ≠ 0 := by positivity
    have H := block_endpoint_wall_grid b (h := T/((m+1:ℕ):ℝ)) (div_pos hT (by positivity)) m hF
    rw [show ((m+1:ℕ):ℝ)*(T/((m+1:ℕ):ℝ)) = T by field_simp] at H
    simpa only [Nat.add_sub_cancel] using H
  exact key (2^k-1) (2^k) (by have := Nat.one_le_two_pow (n:=k); omega)

end HearingTetrahedra.GermFormula.BlockAmplitude
