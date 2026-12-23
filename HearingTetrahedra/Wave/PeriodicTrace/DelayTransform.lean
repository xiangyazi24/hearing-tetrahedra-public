import HearingTetrahedra.Wave.PeriodicTrace.CyclicTrace

/-!
# The delay transform of a joint weight

At fixed positions a joint weight is integrated against one oscillation in each delay. The
result decays faster than every power of every frequency, uniformly in the positions.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff
open HearingTetrahedra.TetraGram

namespace HearingTetrahedra.Wave.PeriodicTrace

variable {m : ℕ}

/-- The integral of a joint weight against the delay oscillation at fixed positions. -/
def delayTransform (w : MarkedPoint m → ℂ) (l : Fin (m + 1) → ℝ)
    (x : Fin (m + 1) → Point) : ℂ :=
  ∫ s, w (x, s) * delayPhase l s

/-- The delay oscillation has modulus one. -/
theorem norm_delayPhase (l s : Fin (m + 1) → ℝ) : ‖delayPhase l s‖ = 1 := by
  rw [delayPhase, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The delay oscillation is jointly continuous. -/
theorem continuous_delayPhase :
    Continuous fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) => delayPhase p.1 p.2 := by
  unfold delayPhase
  fun_prop

/-- A joint test vanishes at delays outside the projection of its support. -/
theorem weight_eq_zero {w : MarkedPoint m → ℂ} {x : Fin (m + 1) → Point}
    {s : Fin (m + 1) → ℝ} (hs : s ∉ Prod.snd '' tsupport w) : w (x, s) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hs ⟨_, h, rfl⟩

/-- The delay transform is an integral over one compact set of delays. -/
theorem delayTransform_eq_setIntegral (w : MarkedPoint m → ℂ) (l : Fin (m + 1) → ℝ)
    (x : Fin (m + 1) → Point) :
    delayTransform w l x = ∫ s in Prod.snd '' tsupport w, w (x, s) * delayPhase l s :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
    rw [weight_eq_zero hs, zero_mul]).symm

/-- The delay transform is jointly continuous in frequencies and positions. -/
theorem continuous_delayTransform {w : MarkedPoint m → ℂ} (h : JointTest w) :
    Continuous fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → Point) => delayTransform w p.1 p.2 := by
  simp only [delayTransform_eq_setIntegral]
  apply continuous_parametric_integral_of_continuous _ (h.2.isCompact.image continuous_snd)
  exact (h.1.continuous.comp (by fun_prop)).mul (continuous_delayPhase.comp
    (f := fun q : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → Point)) × (Fin (m + 1) → ℝ) =>
      (q.1.1, q.2)) (by fun_prop))

/-- At fixed positions the tested oscillation is integrable. -/
theorem integrable_delay {w : MarkedPoint m → ℂ} (h : JointTest w)
    (l : Fin (m + 1) → ℝ) (x : Fin (m + 1) → Point) :
    Integrable (fun s => w (x, s) * delayPhase l s) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (h.1.continuous.comp (by fun_prop)).mul (continuous_delayPhase.comp
      (f := fun s : Fin (m + 1) → ℝ => (l, s)) (by fun_prop))
  · exact HasCompactSupport.intro (h.2.isCompact.image continuous_snd) fun s hs => by
      rw [weight_eq_zero hs, zero_mul]

private theorem phase_hasFDerivAt (l s : Fin (m + 1) → ℝ) :
    HasFDerivAt (delayPhase l) (delayPhase l s • (Complex.I • Complex.ofRealCLM.comp
      (∑ j, l j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j))) s := by
  let p : (Fin (m + 1) → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp
    (∑ j, l j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j)
  have h := ((p.hasFDerivAt (x := s)).const_mul Complex.I).cexp
  have hp (u) : p u = ((∑ j, l j * u j : ℝ) : ℂ) := by
    simp [p]
  have he : delayPhase l = fun u => Complex.exp (Complex.I * p u) := by
    funext u
    rw [hp, delayPhase]
  rw [he]
  exact h

private theorem phase_fderiv (l s : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    fderiv ℝ (delayPhase l) s (Pi.single j 1) = Complex.I * l j * delayPhase l s := by
  rw [(phase_hasFDerivAt l s).fderiv]
  simp [Pi.single_apply]
  ring

private theorem transform_deriv {w : MarkedPoint m → ℂ} (h : JointTest w)
    (l : Fin (m + 1) → ℝ) (x : Fin (m + 1) → Point) (j : Fin (m + 1)) :
    delayTransform (delayDeriv j w) l x = -(Complex.I * l j) * delayTransform w l x := by
  have hd (s : Fin (m + 1) → ℝ) :
      HasFDerivAt (fun s => w (x, s)) ((fderiv ℝ w (x, s)).comp
        (ContinuousLinearMap.inr ℝ (Fin (m + 1) → Point) (Fin (m + 1) → ℝ))) s := by
    have h1 := ((h.1.differentiable (by simp)) (x, s)).hasFDerivAt
    exact h1.comp s (hasFDerivAt_prodMk_right x s)
  have hf (s : Fin (m + 1) → ℝ) : fderiv ℝ (fun s => w (x, s)) s (Pi.single j 1) =
      delayDeriv j w (x, s) := by
    rw [(hd s).fderiv]
    simp [delayDeriv]
  have h1 := integrable_delay (h.delayDeriv j) l x
  have h0 := integrable_delay h l x
  have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := delayPhase l) (g := fun s => w (x, s)) (v := Pi.single j 1)
    ((h0.const_mul (Complex.I * l j)).congr (.of_forall fun s => by
      simp only [phase_fderiv]
      ring))
    (h1.congr (.of_forall fun s => by
      simp only [hf]
      ring))
    (h0.congr (.of_forall fun s => mul_comm _ _))
    (fun s _ => (phase_hasFDerivAt l s).differentiableAt) (fun s _ => (hd s).differentiableAt)
  simp only [hf, phase_fderiv] at hb
  unfold delayTransform
  rw [← integral_const_mul]
  calc
    _ = ∫ s, delayPhase l s * delayDeriv j w (x, s) := by
      congr 1
      funext s
      ring
    _ = _ := by
      rw [hb, ← integral_neg]
      congr 1
      funext s
      ring

private theorem transform_sharpen {w : MarkedPoint m → ℂ} (h : JointTest w)
    (l : Fin (m + 1) → ℝ) (x : Fin (m + 1) → Point) (j : Fin (m + 1)) :
    delayTransform (fun z => w z - delayDeriv j (delayDeriv j w) z) l x =
      ((1 + l j ^ 2 : ℝ) : ℂ) * delayTransform w l x := by
  have h1 := integrable_delay h l x
  have h2 := integrable_delay ((h.delayDeriv j).delayDeriv j) l x
  have h3 : delayTransform (fun z => w z - delayDeriv j (delayDeriv j w) z) l x =
      delayTransform w l x - delayTransform (delayDeriv j (delayDeriv j w)) l x := by
    unfold delayTransform
    rw [← integral_sub h1 h2]
    congr 1
    funext s
    ring
  rw [h3, transform_deriv (h.delayDeriv j), transform_deriv h]
  push_cast
  linear_combination (l j : ℂ) ^ 2 * delayTransform w l x * (-Complex.I_sq)

private theorem transform_decay_list (L : List (Fin (m + 1))) : ∀ {w : MarkedPoint m → ℂ},
    JointTest w → ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Fin (m + 1) → ℝ) (x : Fin (m + 1) → Point),
      (L.map (fun j => 1 + l j ^ 2)).prod * ‖delayTransform w l x‖ ≤ C := by
  induction L with
  | nil =>
    intro w h
    obtain ⟨M, hM⟩ := h.2.exists_bound_of_continuous h.1.continuous
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hS : IsCompact (Prod.snd '' tsupport w) := h.2.isCompact.image continuous_snd
    refine ⟨M * volume.real (Prod.snd '' tsupport w), by positivity, fun l x => ?_⟩
    rw [List.map_nil, List.prod_nil, one_mul, delayTransform_eq_setIntegral]
    apply norm_setIntegral_le_of_norm_le_const hS.measure_lt_top
    intro s _
    rw [norm_mul, norm_delayPhase, mul_one]
    exact hM _
  | cons j L ih =>
    intro w h
    obtain ⟨C, hC, hb⟩ := ih (h.sub ((h.delayDeriv j).delayDeriv j))
    refine ⟨C, hC, fun l x => ?_⟩
    have := hb l x
    rw [transform_sharpen h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at this
    rw [List.map_cons, List.prod_cons]
    linarith

/-- The delay transform decays faster than every power of every frequency,
uniformly in the positions. -/
theorem delayTransform_decay {w : MarkedPoint m → ℂ} (h : JointTest w) (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Fin (m + 1) → ℝ) (x : Fin (m + 1) → Point),
      ‖delayTransform w l x‖ ≤ C * ∏ j, ((1 + l j ^ 2) ^ P)⁻¹ := by
  let L := (List.replicate P (Finset.univ : Finset (Fin (m + 1))).toList).flatten
  obtain ⟨C, hC, hb⟩ := transform_decay_list L h
  refine ⟨C, hC, fun l x => ?_⟩
  have hL : (L.map (fun j => 1 + l j ^ 2)).prod = ∏ j, (1 + l j ^ 2) ^ P := by
    simp only [L]
    rw [Finset.prod_pow]
    clear hb
    induction P with
    | zero => simp
    | succ P ih =>
      rw [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append, ih,
        Finset.prod_map_toList, pow_succ, mul_comm]
  have hP : 0 < ∏ j, (1 + l j ^ 2) ^ P := Finset.prod_pos fun j _ => by positivity
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hP, ← hL, mul_comm]
  exact hb l x

end HearingTetrahedra.Wave.PeriodicTrace
