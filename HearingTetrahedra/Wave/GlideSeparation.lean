import HearingTetrahedra.Wave.GlideAmplitude

/-!
# Reading an integer expansion as a half-power expansion

A bounded tower consists of the successive divided remainders with respect
to inverse frequency. Interleaving their coefficients with zeros gives the expansion in powers of `k^{1/2}`.
-/

noncomputable section

open Filter MeasureTheory Complex
open scoped Topology BigOperators FourierTransform SchwartzMap ContDiff

namespace HearingTetrahedra.Wave.GlideResidual

/-- Successive remainders after multiplying by the integer power of frequency
at the current order. Their bounds may depend on the order. -/
structure Tower where
  value : ℕ → ℝ → ℂ
  coeff : ℕ → ℂ
  step : ∀ j k, 0 < k → value (j+1) k = (k:ℂ) * (value j k - coeff j)
  bound : ∀ j, ∃ C : ℝ, ∀ k : ℝ, 1 ≤ k → ‖value j k‖ ≤ C

/-- Scale the full coefficient sequence and every remainder by one constant. -/
def scale (a : ℂ) (U : Tower) : Tower where
  value j k := a * U.value j k
  coeff j := a * U.coeff j
  step j k h := by rw [U.step j k h]; ring
  bound j := by
    obtain ⟨C,h⟩ := U.bound j
    exact ⟨‖a‖ * C, fun k hk => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h k hk) (norm_nonneg _)⟩

/-- Add two towers with independent bounds. -/
def plus (U V : Tower) : Tower where
  value j k := U.value j k + V.value j k
  coeff j := U.coeff j + V.coeff j
  step j k h := by rw [U.step j k h, V.step j k h]; ring
  bound j := by
    obtain ⟨C,h⟩ := U.bound j
    obtain ⟨D,h'⟩ := V.bound j
    exact ⟨C+D, fun k hk => (norm_add_le _ _).trans (add_le_add (h k hk) (h' k hk))⟩

/-- Dividing by frequency inserts a zero as the first integer-order coefficient. -/
def delay (U : Tower) : Tower where
  value j k := match j with
    | 0 => U.value 0 k / k
    | n+1 => U.value n k
  coeff j := match j with
    | 0 => 0
    | n+1 => U.coeff n
  step j k hk := by
    cases j with
    | zero =>
      change U.value 0 k = (k:ℂ) * (U.value 0 k / k - 0)
      have h : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
      rw [sub_zero, mul_div_cancel₀ _ h]
    | succ j => exact U.step j k hk
  bound j := by
    cases j with
    | zero =>
      obtain ⟨C,h⟩ := U.bound 0
      refine ⟨C, fun k hk => ?_⟩
      change ‖U.value 0 k / (k:ℂ)‖ ≤ C
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact (div_le_self (norm_nonneg _) hk).trans (h k hk)
    | succ j => exact U.bound j

/-- Insert zero coefficients at all odd half-orders. -/
def interleave (c : ℕ → ℂ) (j : ℕ) : ℂ := if j % 2 = 0 then c (j/2) else 0

@[simp] theorem interleave_even (c : ℕ → ℂ) (j : ℕ) : interleave c (2*j) = c j := by
  simp [interleave]

@[simp] theorem interleave_odd (c : ℕ → ℂ) (j : ℕ) : interleave c (2*j+1) = 0 := by
  have h : (2*j+1)%2 ≠ 0 := by omega
  simp [interleave]

private lemma bounded_div_limit (v : ℝ → ℂ) (g : ℝ → ℝ) (hg : Tendsto g atTop atTop)
    (hv : ∃ C : ℝ, ∀ k : ℝ, 1 ≤ k → ‖v k‖ ≤ C) :
    Tendsto (fun k => v k / (g k : ℂ)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hv
  have hh : Tendsto (fun k => C/g k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hh ε hε, eventually_ge_atTop (1:ℝ),
    hg.eventually (eventually_gt_atTop (0:ℝ))] with k hk hk1 hk0
  rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0]
  exact (div_le_div_of_nonneg_right (hC k hk1) hk0.le).trans_lt
    ((le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hk))

private lemma level_limit (U : Tower) (j : ℕ) :
    Tendsto (U.value j) atTop (𝓝 (U.coeff j)) := by
  have hz := bounded_div_limit _ id tendsto_id (U.bound (j+1))
  have hh := hz.add_const (U.coeff j)
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  simp only [id_eq, U.step j k hk]
  have hn : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  field_simp; ring

private lemma start_power {k : ℝ} (hk : 0 < k) :
    k ^ (-(1:ℝ)/2) = (Real.sqrt k)⁻¹ := by
  rw [show -(1:ℝ)/2 = -(1/2) by ring, Real.rpow_neg hk.le, Real.sqrt_eq_rpow]

/-- A bounded tower for the normalized symbol implies the all-orders
half-power expansion. In particular boundedness at the next integer order,
not just a limit of the current remainder, controls the odd residual. -/
theorem read (U : Tower) (f : ℝ → ℂ)
    (h₀ : ∀ k : ℝ, 0 < k → f k / (Real.sqrt k : ℂ) = U.value 0 k) :
    Rigidity.FullExpansionFrom 1 f (interleave U.coeff) := by
  let d := interleave U.coeff
  have he : ∀ j k, 0 < k → Rigidity.halfResidualFrom 1 f d (2*j) k = U.value j k := by
    intro j
    induction j with
    | zero =>
      intro k hk
      change ((k ^ (-((1:ℕ):ℝ)/2) : ℝ) : ℂ) * f k = U.value 0 k
      rw [Nat.cast_one, start_power hk, Complex.ofReal_inv, ← h₀ k hk, div_eq_mul_inv]
      exact mul_comm _ _
    | succ j ih =>
      intro k hk
      rw [show 2*(j+1) = (2*j+1)+1 by omega]
      change (Real.sqrt k:ℂ) * ((Real.sqrt k:ℂ) *
        (Rigidity.halfResidualFrom 1 f d (2*j) k - interleave U.coeff (2*j)) -
          interleave U.coeff (2*j+1)) = _
      rw [ih k hk, interleave_even, interleave_odd, sub_zero, U.step j k hk,
        ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hk.le]
  have ho : ∀ j k, 0 < k →
      Rigidity.halfResidualFrom 1 f d (2*j+1) k = U.value (j+1) k / (Real.sqrt k:ℂ) := by
    intro j k hk
    change (Real.sqrt k:ℂ) * (Rigidity.halfResidualFrom 1 f d (2*j) k - interleave U.coeff (2*j)) = _
    rw [he j k hk, interleave_even, U.step j k hk]
    have hn : (Real.sqrt k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hk).ne'
    apply (eq_div_iff hn).mpr
    have hs : (Real.sqrt k:ℂ)^2 = (k:ℂ) := by exact_mod_cast Real.sq_sqrt hk.le
    linear_combination (U.value j k - U.coeff j) * hs
  intro m n _
  by_cases h : n%2 = 0
  · have heq : n = 2*(n/2) := by omega
    rw [show interleave U.coeff n = U.coeff (n/2) from if_pos h]
    apply (level_limit U (n/2)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    exact (he (n/2) k hk).symm.trans (congrArg (fun i => Rigidity.halfResidualFrom 1 f d i k) heq.symm)
  · have heq : n = 2*(n/2)+1 := by omega
    rw [show interleave U.coeff n = 0 from if_neg h]
    apply (bounded_div_limit _ _ Real.tendsto_sqrt_atTop (U.bound (n/2+1))).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    exact (ho (n/2) k hk).symm.trans (congrArg (fun i => Rigidity.halfResidualFrom 1 f d i k) heq.symm)

open GlideAmplitude QuadraticPhase

private def factor (t : ℝ) : ℂ := (I * (t:ℂ)) ^ (1/2:ℂ)

private lemma factor_ne {t : ℝ} (ht : 0 < t) : factor t ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr ht.ne')))

private lemma factor_mul {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    factor (a*k) = (Real.sqrt k:ℂ) * factor a := by
  have h₁ : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have h₂ : I*(a:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')
  unfold factor
  rw [show I*((a*k:ℝ):ℂ) = (k:ℂ) * (I*(a:ℂ)) by push_cast; ring,
    Complex.cpow_def_of_ne_zero (mul_ne_zero h₁ h₂), Complex.log_ofReal_mul hk h₂,
    Complex.ofReal_log hk.le, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero h₁, ← Complex.cpow_def_of_ne_zero h₂,
    Real.sqrt_eq_rpow, Complex.ofReal_cpow hk.le]; norm_num

private def coeffAt (a : ℝ) (g : SchwartzMap ℝ ℂ) (j : ℕ) : ℂ :=
  ((Real.pi/a:ℝ):ℂ)^j * moment (𝓕⁻ g) j

private def packet (a : ℝ) (g : SchwartzMap ℝ ℂ) (j : ℕ) (k : ℝ) : ℂ :=
  (k:ℂ)^j * (factor (a*k) * pairing (I * ((a*k:ℝ):ℂ)) g -
    ∑ l ∈ Finset.range j, (((Real.pi/a:ℝ):ℂ)/(k:ℂ))^l * moment (𝓕⁻ g) l)

private lemma packet_step {a k : ℝ} (hk : 0 < k) (g : SchwartzMap ℝ ℂ) (j : ℕ) :
    packet a g (j+1) k = (k:ℂ) * (packet a g j k - coeffAt a g j) := by
  have hn : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hP : (k:ℂ)^j * (((Real.pi/a:ℝ):ℂ)/(k:ℂ))^j = ((Real.pi/a:ℝ):ℂ)^j := by
    rw [← mul_pow]
    congr 1
    field_simp
  simp only [packet, coeffAt, Finset.sum_range_succ, pow_succ]
  linear_combination -(k:ℂ) * moment (𝓕⁻ g) j * hP

/-- The bounded remainder tower for a Schwartz integral, with its
fixed sequence of inverse-Fourier moments at every order. -/
def quadraticTower (a : ℝ) (ha : 0 < a) (g : SchwartzMap ℝ ℂ) : Tower where
  value := packet a g
  coeff := coeffAt a g
  step j _ h := packet_step h g j
  bound j := by
    obtain ⟨D,_,hD⟩ := schwartz_expansion g j
    refine ⟨D * |Real.pi/a|^j, fun k hk => ?_⟩
    have hk' : 0 < k := by linarith
    have hr : Real.pi/(a*k) = (Real.pi/a)/k := by ring
    have ht := hD (a*k) (mul_pos ha hk')
    rw [hr] at ht
    simp only [Complex.ofReal_div] at ht
    unfold packet
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk']
    calc
      _ ≤ k^j * (D * |(Real.pi/a)/k|^j) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [factor, Complex.ofReal_div] using ht
      _ = D * |Real.pi/a|^j := by
        rw [abs_div, abs_of_pos hk', div_pow]
        have hj : k^j ≠ 0 := pow_ne_zero _ hk'.ne'
        field_simp

private lemma scalar_frame (r L Q P X Y : ℂ) (hr : r ≠ 0) (hQ : Q ≠ 0) (hP : P ≠ 0) :
    (r^2*L*X-I*Y)/Q/r = (Q*P)⁻¹ * (L * (r*P*X) + -I * ((r*P*Y)/r^2)) := by
  field_simp; ring

end HearingTetrahedra.Wave.GlideResidual

namespace HearingTetrahedra.Rigidity

open Wave.GlideResidual Wave.GlideAmplitude Wave.QuadraticPhase

/-- The demodulated physical glide has an all-orders half-power expansion
with nonzero leading term at every positive length. -/
theorem glideProfileSeparation : GlideProfileSeparation := by
  intro L hL
  let a : ℝ := L / (2*Real.pi)
  have ha : 0 < a := div_pos hL (by positivity)
  have hA : ContDiff ℝ ∞ plain := contDiff_const
  have hB : ContDiff ℝ ∞ raised := by unfold raised; fun_prop
  let A := test plain hA
  let B := test raised hB
  let P := factor a
  let Q : ℂ := 2 * (Real.pi:ℂ)
  have hQ : Q ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hP : P ≠ 0 := factor_ne ha
  let U := scale ((Q*P)⁻¹)
    (plus (scale (L:ℂ) (quadraticTower a ha B))
      (scale (-I) (delay (quadraticTower a ha A))))
  refine ⟨interleave U.coeff, ?_, Wave.GlideResidual.read U _ ?_⟩
  · have hB₀ : moment (𝓕⁻ B) 0 = 1 := by
      simpa [B,raised] using zeroth_moment raised hB
    have hc : interleave U.coeff 0 = (Q*P)⁻¹ * (L:ℂ) := by
      simp [interleave,U,scale,plus,delay,quadraticTower,coeffAt,hB₀]
    rw [hc]
    exact mul_ne_zero (inv_ne_zero (mul_ne_zero hQ hP)) (Complex.ofReal_ne_zero.mpr hL.ne')
  · intro k hk
    have hfk : freq L k = a*k := by dsimp [freq,a]; ring
    have hr : (Real.sqrt k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hk).ne'
    have hs : (Real.sqrt k:ℂ)^2 = (k:ℂ) := by exact_mod_cast Real.sq_sqrt hk.le
    rw [profile_pairings,hfk]
    change _ = (Q*P)⁻¹ * ((L:ℂ)*packet a B 0 k + -I*(packet a A 0 k / k))
    simp only [packet, pow_zero, Finset.range_zero, Finset.sum_empty, sub_zero,
      one_mul, factor_mul ha hk, Complex.ofReal_mul]
    have h := scalar_frame (Real.sqrt k) L Q P
      (pairing (I * ((a:ℂ)*(k:ℂ))) (amplitude raised))
      (pairing (I * ((a:ℂ)*(k:ℂ))) (amplitude plain)) hr hQ hP
    rw [hs] at h
    exact h

end HearingTetrahedra.Rigidity
