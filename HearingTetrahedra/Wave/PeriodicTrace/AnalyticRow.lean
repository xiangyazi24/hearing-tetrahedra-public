import HearingTetrahedra.Wave.FirstArrival.WedgeAngular

/-!
# The analytic germ of a physical row

The even average of the wedge kernel extends analytically through zero for every key. When the
denominator vanishes at the centre its zero is simple, and the two principal parts cancel in the
average. The file also reads the derivatives at zero of `x ↦ F (c x)` and `u ↦ F (u²)` in terms
of those of `F`.
-/

noncomputable section

open Filter Complex
open scoped Topology
open HearingTetrahedra.ActiveRow
open HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- The divided difference of an analytic germ is analytic. -/
theorem analyticAt_dslope {F : ℂ → ℂ} (h : AnalyticAt ℂ F 0) :
    AnalyticAt ℂ (dslope F 0) 0 := by
  obtain ⟨p, hp⟩ := h
  exact ⟨_, hp.has_fpower_series_dslope_fslope⟩

/-- A function is its value at zero plus the variable times the divided difference. -/
theorem eq_add_mul_dslope (F : ℂ → ℂ) (z : ℂ) : F z = F 0 + z * dslope F 0 z := by
  have h := sub_smul_dslope F 0 z
  rw [sub_zero, smul_eq_mul] at h
  rw [h]
  ring

/-- Multiplication by the variable shifts the derivatives at zero. -/
theorem iteratedDeriv_succ_smul_self {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] (n : ℕ) : ∀ {f : 𝕜 → E}, AnalyticAt 𝕜 f 0 →
      iteratedDeriv (n + 1) (fun x => x • f x) 0 = ((n : 𝕜) + 1) • iteratedDeriv n f 0 := by
  induction n with
  | zero =>
    intro f hf
    have h := (hasDerivAt_id (0 : 𝕜)).smul hf.differentiableAt.hasDerivAt
    rw [iteratedDeriv_one, iteratedDeriv_zero]
    simpa using! h.deriv
  | succ n ih =>
    intro f hf
    have he : deriv (fun x => x • f x) =ᶠ[𝓝 0] fun x => f x + x • deriv f x := by
      filter_upwards [hf.eventually_analyticAt] with x hx
      have h := (hasDerivAt_id x).smul hx.differentiableAt.hasDerivAt
      have h' : HasDerivAt (fun x => x • f x) (x • deriv f x + (1 : 𝕜) • f x) x := h
      rw [h'.deriv, one_smul, add_comm]
    have hd := hf.deriv
    have hm : AnalyticAt 𝕜 (fun x => x • deriv f x) 0 := analyticAt_id.smul hd
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq,
      iteratedDeriv_fun_add hf.contDiffAt hm.contDiffAt, ih hd,
      ← iteratedDeriv_succ']
    push_cast
    module

/-- Derivatives at zero under a linear change of variable. -/
theorem iteratedDeriv_comp_linear (c : ℂ) (n : ℕ) : ∀ {F : ℂ → ℂ}, AnalyticAt ℂ F 0 →
    iteratedDeriv n (fun z => F (c * z)) 0 = c ^ n * iteratedDeriv n F 0 := by
  induction n with
  | zero => intro F _; simp
  | succ n ih =>
    intro F hF
    have hs := analyticAt_dslope hF
    have hc : AnalyticAt ℂ (fun z => c * dslope F 0 (c * z)) 0 :=
      analyticAt_const.mul (AnalyticAt.fun_comp (by simpa using hs) (by fun_prop))
    have h1 : (fun z => F (c * z)) = fun z => F 0 + z • (c * dslope F 0 (c * z)) := by
      funext z
      rw [eq_add_mul_dslope F (c * z), smul_eq_mul]
      ring
    have h2 : F = fun z => F 0 + z • dslope F 0 z := by
      funext z
      rw [smul_eq_mul]
      exact eq_add_mul_dslope F z
    have h3 : iteratedDeriv (n + 1) F 0 = ((n : ℂ) + 1) • iteratedDeriv n (dslope F 0) 0 := by
      conv_lhs => rw [h2]
      rw [iteratedDeriv_const_add (Nat.succ_pos n), iteratedDeriv_succ_smul_self n hs]
    rw [h1, iteratedDeriv_const_add (Nat.succ_pos n), iteratedDeriv_succ_smul_self n hc,
      iteratedDeriv_const_mul_field, ih hs, h3, smul_eq_mul, smul_eq_mul]
    ring

/-- An analytic germ evaluated at the square of a real variable is analytic. -/
theorem analyticAt_comp_sq {F : ℂ → ℂ} (h : AnalyticAt ℂ F 0) :
    AnalyticAt ℝ (fun u : ℝ => F ((u : ℂ) ^ 2)) 0 := by
  have h1 : AnalyticAt ℝ (fun u : ℝ => (u : ℂ) ^ 2) 0 :=
    (Complex.ofRealCLM.analyticAt 0).pow 2
  exact AnalyticAt.fun_comp (f := fun u : ℝ => (u : ℂ) ^ 2) (by simpa using h.restrictScalars) h1

/-- Even derivatives at zero of a function of the square. -/
theorem iteratedDeriv_comp_sq (n : ℕ) : ∀ {F : ℂ → ℂ}, AnalyticAt ℂ F 0 →
    (n.factorial : ℂ) * iteratedDeriv (2 * n) (fun u : ℝ => F ((u : ℂ) ^ 2)) 0 =
      ((2 * n).factorial : ℂ) * iteratedDeriv n F 0 := by
  induction n with
  | zero => intro F _; simp
  | succ n ih =>
    intro F hF
    have hs := analyticAt_dslope hF
    have hq := analyticAt_comp_sq hs
    have hm : AnalyticAt ℝ (fun u : ℝ => u • dslope F 0 ((u : ℂ) ^ 2)) 0 :=
      analyticAt_id.smul hq
    have h1 : (fun u : ℝ => F ((u : ℂ) ^ 2)) =
        fun u : ℝ => F 0 + u • (u • dslope F 0 ((u : ℂ) ^ 2)) := by
      funext u
      rw [eq_add_mul_dslope F ((u : ℂ) ^ 2), Complex.real_smul, Complex.real_smul]
      ring
    have h2 : F = fun z => F 0 + z • dslope F 0 z := by
      funext z
      rw [smul_eq_mul]
      exact eq_add_mul_dslope F z
    have h3 : iteratedDeriv (n + 1) F 0 = ((n : ℂ) + 1) • iteratedDeriv n (dslope F 0) 0 := by
      conv_lhs => rw [h2]
      rw [iteratedDeriv_const_add (Nat.succ_pos n), iteratedDeriv_succ_smul_self n hs]
    rw [h1, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      iteratedDeriv_const_add (Nat.succ_pos _),
      iteratedDeriv_succ_smul_self (2 * n + 1) hm,
      iteratedDeriv_succ_smul_self (2 * n) hq, h3]
    simp only [Complex.real_smul, smul_eq_mul, Nat.factorial_succ]
    have h := ih hs
    push_cast
    linear_combination ((n : ℂ) + 1) * (2 * n + 1 + 1) * (2 * n + 1) * h

/-- At a zero of the angular denominator the sine does not vanish. -/
private theorem sin_ne_of_den {K : Key} {t : ℝ} (h : K.den t = 0) :
    Real.sin (2 * K.nu * Real.arctan t) ≠ 0 := by
  intro hs
  have hc : Real.cos (2 * K.nu * Real.arctan t) = Real.cos (Real.pi * K.nu) := sub_eq_zero.mp h
  have h0 : Real.sin (Real.pi * K.nu) = 0 := by
    have h1 := Real.sin_sq_add_cos_sq (2 * K.nu * Real.arctan t)
    have h2 := Real.sin_sq_add_cos_sq (Real.pi * K.nu)
    rw [hs, hc] at h1
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h0
  apply K.active n
  have := mul_right_cancel₀ Real.pi_ne_zero (hn.trans (mul_comm _ _))
  exact this.symm

/-- The angular denominator along the scaled variable. -/
private def scaledDen (K : Key) (w : ℂ) : ℂ :=
  WedgeAngular.denC K ((K.c₀ : ℂ) + (K.c₁ : ℂ) * w)

private theorem scaledDen_ofReal (K : Key) (t : ℝ) :
    scaledDen K (t : ℂ) = (K.den (K.c₀ + K.c₁ * t) : ℂ) := by
  rw [scaledDen, ← WedgeAngular.denC_ofReal]
  push_cast
  rfl

private theorem scaledDen_analyticAt (K : Key) : AnalyticAt ℂ (scaledDen K) 0 := by
  have hm : AnalyticAt ℂ (fun z => 2 * (K.nu : ℂ) * WedgeAngular.arctanC z) (K.c₀ : ℂ) :=
    analyticAt_const.mul (WedgeAngular.arctanC_analyticAt_real K.c₀)
  have hd : AnalyticAt ℂ (WedgeAngular.denC K) (K.c₀ : ℂ) :=
    (Complex.analyticAt_cos.comp hm).sub analyticAt_const
  exact AnalyticAt.fun_comp (f := fun w : ℂ => (K.c₀ : ℂ) + (K.c₁ : ℂ) * w)
    (by simpa using hd) (by fun_prop)

/-- A central zero of the denominator is simple. -/
private theorem deriv_scaledDen_ne {K : Key} (h : K.den K.c₀ = 0) :
    deriv (scaledDen K) 0 ≠ 0 := by
  have h1 : HasDerivAt (fun t : ℝ => K.c₀ + K.c₁ * t) K.c₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul K.c₁).const_add K.c₀
  have h2 := (((h1.arctan).const_mul (2 * K.nu)).cos).sub_const (Real.cos (Real.pi * K.nu))
  have h3 := h2.ofReal_comp
  have h4 : HasDerivAt (scaledDen K) (deriv (scaledDen K) 0) ((0 : ℝ) : ℂ) := by
    simpa using (scaledDen_analyticAt K).differentiableAt.hasDerivAt
  have h5 := h4.comp_ofReal
  have he : (fun t : ℝ => scaledDen K (t : ℂ)) = fun t : ℝ =>
      ((Real.cos (2 * K.nu * Real.arctan (K.c₀ + K.c₁ * t)) -
        Real.cos (Real.pi * K.nu) : ℝ) : ℂ) := by
    funext t
    rw [scaledDen_ofReal]
    rfl
  rw [he] at h5
  rw [h5.unique h3]
  apply Complex.ofReal_ne_zero.mpr
  have hs := sin_ne_of_den h
  have hn : K.nu ≠ 0 := (div_pos Real.pi_pos K.anglePos).ne'
  have hc : K.c₁ ≠ 0 := (div_pos K.skewPos K.Qpos).ne'
  have hd : (1 + K.c₀ ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [mul_zero, add_zero]
  exact mul_ne_zero (neg_ne_zero.mpr hs)
    (mul_ne_zero (mul_ne_zero two_ne_zero hn) (mul_ne_zero (div_ne_zero one_ne_zero hd) hc))

/-- The even average of the wedge kernel agrees with that of an analytic germ,
also at an optical centre. -/
private theorem exists_even_part (K : Key) : ∃ s : ℂ → ℂ, AnalyticAt ℂ s 0 ∧
    ∀ t : ℝ, t ≠ 0 →
      (((K.wedge (K.c₀ + K.c₁ * t) + K.wedge (K.c₀ - K.c₁ * t)) / 2 : ℝ) : ℂ) =
        (s (t : ℂ) + s (-(t : ℂ))) / 2 := by
  have hW (t : ℝ) : (K.wedge (K.c₀ + K.c₁ * t) : ℂ) = (K.e : ℂ) / scaledDen K (t : ℂ) := by
    rw [scaledDen_ofReal, Key.wedge, Complex.ofReal_div]
  have hW' (t : ℝ) : (K.wedge (K.c₀ - K.c₁ * t) : ℂ) = (K.e : ℂ) / scaledDen K (-(t : ℂ)) := by
    have h := hW (-t)
    rw [show K.c₀ + K.c₁ * -t = K.c₀ - K.c₁ * t by ring] at h
    rw [h]
    push_cast
    rfl
  have hv0 : scaledDen K 0 = (K.den K.c₀ : ℂ) := by simpa using scaledDen_ofReal K 0
  by_cases h : K.den K.c₀ = 0
  · let q := dslope (scaledDen K) 0
    have hq : AnalyticAt ℂ q 0 := analyticAt_dslope (scaledDen_analyticAt K)
    have hq0 : q 0 ≠ 0 := by
      change dslope (scaledDen K) 0 0 ≠ 0
      rw [dslope_same]
      exact deriv_scaledDen_ne h
    have hf (w : ℂ) : scaledDen K w = w * q w := by
      have := eq_add_mul_dslope (scaledDen K) w
      rwa [hv0, h, Complex.ofReal_zero, zero_add] at this
    let p : ℂ → ℂ := fun w => (K.e : ℂ) / q w
    have hp : AnalyticAt ℂ p 0 := analyticAt_const.div hq hq0
    refine ⟨dslope p 0, analyticAt_dslope hp, fun t ht => ?_⟩
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have e1 : (K.e : ℂ) / scaledDen K (t : ℂ) = p t / t := by
      rw [hf, div_mul_eq_div_div_swap]
    have e2 : (K.e : ℂ) / scaledDen K (-(t : ℂ)) = p (-(t : ℂ)) / (-(t : ℂ)) := by
      rw [hf, div_mul_eq_div_div_swap]
    have p1 := eq_add_mul_dslope p t
    have p2 := eq_add_mul_dslope p (-(t : ℂ))
    push_cast
    rw [hW, hW', e1, e2, p1, p2]
    field_simp
    ring
  · refine ⟨fun w => (K.e : ℂ) / scaledDen K w,
      analyticAt_const.div (scaledDen_analyticAt K) ?_, fun t _ => ?_⟩
    · rw [hv0]
      exact Complex.ofReal_ne_zero.mpr h
    · push_cast
      rw [hW, hW']

/-- The varying part of a row minus its frozen part extends analytically
through zero, for every physical key. -/
theorem exists_row_germ (r : Row) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    ∀ x : ℝ, 0 < x → g (x : ℂ) = (r.term waveVaryingFn waveOneFn x : ℂ) := by
  obtain ⟨s, hs, he⟩ := exists_even_part r.key
  refine ⟨fun z => (r.coeff : ℂ) * (WedgeAngular.evenDescend s z - (r.fixed.value : ℂ)),
    analyticAt_const.mul ((WedgeAngular.evenDescend_analyticAt hs).sub analyticAt_const), ?_⟩
  intro x hx
  have hsq : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by exact_mod_cast Real.sq_sqrt hx.le
  have h := he (Real.sqrt x) (Real.sqrt_pos.mpr hx).ne'
  dsimp only
  rw [WedgeAngular.evenDescend_of_sq s hsq, ← h]
  simp [Row.term, waveVaryingFn, waveOneFn]

end HearingTetrahedra.Wave.PeriodicTrace
