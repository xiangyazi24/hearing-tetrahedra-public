import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Powers of self-adjoint contractions with increasing loss forms

Let `T j` be self-adjoint contractions of a complex Hilbert space and let `s j > 0`. The loss
form of `T j` at step `s j` is `⟪(1 - T j) u, u⟫ / s j`. If these forms increase with `j`, then
the solutions `u j` of `u j + (u j - T j (u j)) / s j = f` converge in norm, and the limit has
bounded loss forms. If the limit for `f = e` is `(1 + μ)⁻¹ • e`, then the powers `T j ^ (2 ^ j)`
with `s j = τ / 2 ^ j`, applied to `e`, converge to `exp (-τ μ) • e`. The second statement is
an elementary form of Chernoff's product formula at an eigenvector.
-/

noncomputable section
namespace HearingTetrahedra.HeatTrace

open Filter
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The loss form `⟪(1 - T) u, u⟫ / s` of an operator at step `s`. -/
def lossForm (T : H →L[ℂ] H) (s : ℝ) (u : H) : ℝ := (inner ℂ (u - T u) u).re / s

/-- The loss form of a contraction is nonnegative. -/
theorem lossForm_nonneg {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {s : ℝ} (hs : 0 < s) (u : H) :
    0 ≤ lossForm T s u := by
  have h1 : (inner ℂ (T u) u).re ≤ ‖u‖ * ‖u‖ :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (T.le_of_opNorm_le hT u |>.trans_eq (one_mul _)) (norm_nonneg _)))
  have h2 : (inner ℂ u u).re = ‖u‖ * ‖u‖ := by
    rw [inner_self_eq_norm_sq_to_K, ← sq]
    norm_cast
  apply div_nonneg _ hs.le
  rw [inner_sub_left, Complex.sub_re, h2]
  linarith

/-- The loss form at `w` controls the pairing of `w` with the difference quotient of `T` at any
other vector `p`. -/
theorem re_inner_quotient_le {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    (hsym : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y)) {s : ℝ} (hs : 0 < s) (p w : H) :
    -2 * (inner ℂ ((s : ℂ)⁻¹ • (T p - p)) w).re + (inner ℂ ((s : ℂ)⁻¹ • (T p - p)) p).re ≤
      lossForm T s w := by
  have h1 := lossForm_nonneg hT hs (p - w)
  have h2 : (inner ℂ (T w) p).re = (inner ℂ (T p) w).re := by
    rw [hsym, ← inner_conj_symm, Complex.conj_re]
  have h3 : (inner ℂ w p).re = (inner ℂ p w).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have h4 (x : H) : (inner ℂ ((s : ℂ)⁻¹ • (T p - p)) x).re =
      s⁻¹ * ((inner ℂ (T p) x).re - (inner ℂ p x).re) := by
    rw [inner_smul_left, ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.re_ofReal_mul,
      inner_sub_left, Complex.sub_re]
  rw [h4, h4]
  simp only [lossForm, map_sub, inner_sub_left, inner_sub_right, Complex.sub_re, h2, h3,
    div_eq_inv_mul] at h1 ⊢
  linarith

/-- A second-order expansion in the time step gives convergence of difference quotients. -/
theorem tendsto_quotient_of_norm_le {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (P : H →L[ℂ] K) {g : ℕ → H} {f l : H} {s : ℕ → ℝ} (hs : ∀ j, 0 < s j)
    (hs0 : Tendsto s atTop (𝓝 0)) {C : ℝ}
    (hb : ∀ j, ‖P (g j - f - (s j : ℂ) • l)‖ ≤ C * s j ^ 2) :
    Tendsto (fun j => (s j : ℂ)⁻¹ • P (g j - f)) atTop (𝓝 (P l)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (g := fun j => C * s j) (fun _ => norm_nonneg _)
  · intro j
    have hsc : (s j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs j).ne'
    have h := hb j
    rw [map_sub, map_smul] at h
    have he : (s j : ℂ)⁻¹ • P (g j - f) - P l =
        (s j : ℂ)⁻¹ • (P (g j - f) - (s j : ℂ) • P l) := by
      rw [smul_sub, inv_smul_smul₀ hsc]
    rw [he, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs j),
      inv_mul_le_iff₀ (hs j)]
    calc _ ≤ C * s j ^ 2 := h
      _ = _ := by ring
  · simpa using hs0.const_mul C

/-- The loss form is continuous. -/
theorem continuous_lossForm (T : H →L[ℂ] H) (s : ℝ) : Continuous (lossForm T s) := by
  unfold lossForm
  fun_prop

/-- The equation `u + (u - T u) / s = f` is solvable for a contraction `T`. -/
theorem exists_step_solution [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {s : ℝ}
    (hs : 0 < s) (f : H) : ∃ u : H, u + (s⁻¹ : ℂ) • (u - T u) = f := by
  have hs1 : (0 : ℝ) < 1 + s := by linarith
  have ht : ‖((1 + s : ℝ) : ℂ)⁻¹ • T‖ < 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs1]
    calc (1 + s)⁻¹ * ‖T‖ ≤ (1 + s)⁻¹ * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ (by linarith)
  let A := Units.oneSub (((1 + s : ℝ) : ℂ)⁻¹ • T) ht
  let u : H := (↑A⁻¹ : H →L[ℂ] H) (((s : ℂ) * ((1 + s : ℝ) : ℂ)⁻¹) • f)
  have hA : (A : H →L[ℂ] H) u = ((s : ℂ) * ((1 + s : ℝ) : ℂ)⁻¹) • f := by
    change ((A : H →L[ℂ] H) * (↑A⁻¹ : H →L[ℂ] H)) _ = _
    rw [Units.mul_inv]
    rfl
  have hA' : u - ((1 + s : ℝ) : ℂ)⁻¹ • T u = ((s : ℂ) * ((1 + s : ℝ) : ℂ)⁻¹) • f := hA
  have hc : ((1 + s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs1.ne'
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  refine ⟨u, ?_⟩
  have h := congrArg (fun x => ((s : ℂ)⁻¹ * ((1 + s : ℝ) : ℂ)) • x) hA'
  simp only [smul_sub, smul_smul] at h ⊢
  have e1 : (s : ℂ)⁻¹ * ((1 + s : ℝ) : ℂ) * ((1 + s : ℝ) : ℂ)⁻¹ = (s : ℂ)⁻¹ := by
    field_simp
  have e2 : (s : ℂ)⁻¹ * ((1 + s : ℝ) : ℂ) * ((s : ℂ) * ((1 + s : ℝ) : ℂ)⁻¹) = 1 := by
    field_simp
  have e3 : (s : ℂ)⁻¹ * ((1 + s : ℝ) : ℂ) = 1 + (s : ℂ)⁻¹ := by
    push_cast
    field_simp
    ring
  rw [e1, e2, one_smul, e3, add_smul, one_smul] at h
  rw [← h]
  abel

/-- A solution minimizes its quadratic functional, with an exact remainder. -/
theorem lossForm_add_norm_sq {T : H →L[ℂ] H} (hsym : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    {s : ℝ} {f u : H} (hu : u + (s⁻¹ : ℂ) • (u - T u) = f) (d : H) :
    lossForm T s (u + d) + ‖u + d‖ ^ 2 - 2 * (inner ℂ f (u + d)).re =
      -(inner ℂ f u).re + lossForm T s d + ‖d‖ ^ 2 := by
  have hn (x : H) : ‖x‖ ^ 2 = (inner ℂ x x).re := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hre (x y : H) : (inner ℂ x y).re = (inner ℂ y x).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have h1 : (inner ℂ (T d) u).re = (inner ℂ (T u) d).re := by rw [hsym, hre]
  have h2 : (inner ℂ d u).re = (inner ℂ u d).re := hre _ _
  have hf (x : H) : (inner ℂ f x).re =
      (inner ℂ u x).re + s⁻¹ * ((inner ℂ u x).re - (inner ℂ (T u) x).re) := by
    rw [← hu, inner_add_left, inner_smul_left, inner_sub_left, Complex.add_re]
    congr 1
    rw [← Complex.ofReal_inv, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.sub_re]
  simp only [lossForm, hn, hf, map_add, inner_sub_left, inner_add_left, inner_add_right,
    Complex.add_re, Complex.sub_re, h1, h2, div_eq_inv_mul]
  ring

/-- For self-adjoint contractions whose loss forms increase, the solutions of the step equations
converge in norm and the limit has loss forms bounded by the squared norm of the data. -/
theorem exists_tendsto_step_solution [CompleteSpace H] (T : ℕ → H →L[ℂ] H) (s : ℕ → ℝ)
    (hs : ∀ j, 0 < s j) (hT : ∀ j, ‖T j‖ ≤ 1)
    (hsym : ∀ j x y, inner ℂ (T j x) y = inner ℂ x (T j y))
    (hmono : ∀ u, Monotone fun j => lossForm (T j) (s j) u) (f : H) :
    ∃ (u : ℕ → H) (w : H), (∀ j, u j + ((s j)⁻¹ : ℂ) • (u j - T j (u j)) = f) ∧
      Tendsto u atTop (𝓝 w) ∧ ∀ i, lossForm (T i) (s i) w ≤ ‖f‖ ^ 2 := by
  choose u hu using fun j => exists_step_solution (hT j) (hs j) f
  let m : ℕ → ℝ := fun j => -(inner ℂ f (u j)).re
  have key (j : ℕ) (x : H) : lossForm (T j) (s j) x + ‖x‖ ^ 2 - 2 * (inner ℂ f x).re =
      m j + lossForm (T j) (s j) (x - u j) + ‖x - u j‖ ^ 2 := by
    have h := lossForm_add_norm_sq (hsym j) (hu j) (x - u j)
    rwa [add_sub_cancel] at h
  have hself (j : ℕ) : lossForm (T j) (s j) (u j) + ‖u j‖ ^ 2 = (inner ℂ f (u j)).re := by
    have h := key j (u j)
    simp only [sub_self, lossForm, map_zero, inner_zero_left, Complex.zero_re, zero_div,
      norm_zero, m] at h ⊢
    linarith
  have hgap {i j : ℕ} (hij : i ≤ j) : ‖u j - u i‖ ^ 2 ≤ m j - m i := by
    have h1 := key i (u j)
    have h2 := lossForm_nonneg (hT i) (hs i) (u j - u i)
    have h3 := hmono (u j) hij
    have h4 := hself j
    simp only [m] at h1 h3 ⊢
    linarith
  have hre (j : ℕ) : (inner ℂ f (u j)).re ≤ ‖f‖ * ‖u j‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hbound (j : ℕ) : lossForm (T j) (s j) (u j) ≤ ‖f‖ ^ 2 := by
    have h1 := hself j
    have h2 := hre j
    nlinarith [sq_nonneg (‖f‖ - ‖u j‖), sq_nonneg (‖f‖), sq_nonneg (‖u j‖)]
  have hm_mono : Monotone m := fun i j hij => by
    have := hgap hij
    nlinarith [sq_nonneg ‖u j - u i‖]
  have hm_bdd : BddAbove (Set.range m) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j, rfl⟩
    have h1 := hself j
    have h2 := lossForm_nonneg (hT j) (hs j) (u j)
    simp only [m]
    nlinarith [sq_nonneg ‖u j‖]
  have hm_lim := tendsto_atTop_ciSup hm_mono hm_bdd
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hm_lim) (ε ^ 2) (by positivity)
    refine ⟨N, fun j hj => ?_⟩
    have h1 := hgap hj
    have h2 := hN N le_rfl
    have h3 := le_ciSup hm_bdd j
    rw [Real.dist_eq, abs_lt] at h2
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨u, w, hu, hw, fun i => ?_⟩
  refine le_of_tendsto (((continuous_lossForm (T i) (s i)).tendsto w).comp hw) ?_
  filter_upwards [eventually_ge_atTop i] with j hj
  exact (hmono (u j) hj).trans (hbound j)

/-- In the limit, a step equation tested against `p` moves the difference quotient onto `p`. -/
theorem inner_eq_of_tendsto_step_solution {T : ℕ → H →L[ℂ] H} {s : ℕ → ℝ}
    (hsym : ∀ j x y, inner ℂ (T j x) y = inner ℂ x (T j y)) {f w p q : H} {u : ℕ → H}
    (hu : ∀ j, u j + ((s j)⁻¹ : ℂ) • (u j - T j (u j)) = f) (hlim : Tendsto u atTop (𝓝 w))
    (hq : Tendsto (fun j => ((s j)⁻¹ : ℂ) • (T j p - p)) atTop (𝓝 q)) :
    inner ℂ p f = inner ℂ p w - inner ℂ q w := by
  have h1 := ((tendsto_const_nhds (x := p)).inner hlim (𝕜 := ℂ)).sub (hq.inner hlim (𝕜 := ℂ))
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun j => ?_) h1
  rw [← hu j, inner_add_right, inner_smul_right, inner_smul_left, inner_sub_left,
    inner_sub_right, hsym, ← Complex.ofReal_inv, Complex.conj_ofReal]
  ring

/-- Distance between the powers of a contraction at `e` and the powers of the scalar `1 - s μ`,
in terms of the error `z` of the step equation. -/
theorem norm_pow_sub_smul_le {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {s μ : ℝ} (hs : 0 ≤ s)
    (hμ : 0 ≤ μ) (hr : s * μ ≤ 1) {e z : H}
    (hz : T e - ((1 - s * μ : ℝ) : ℂ) • e = ((1 + μ : ℝ) : ℂ) • ((s : ℂ) • z + (z - T z)))
    (n : ℕ) : ‖(T ^ n) e - (((1 - s * μ) ^ n : ℝ) : ℂ) • e‖ ≤
      (1 + μ) * (n * s + 3) * ‖z‖ := by
  set r : ℝ := 1 - s * μ with hrdef
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r ≤ 1 := by nlinarith [mul_nonneg hs hμ]
  have hTn (x : H) : ‖T x‖ ≤ ‖x‖ := (T.le_of_opNorm_le hT x).trans_eq (one_mul _)
  let E : ℕ → H := fun n => (T ^ n) e - ((r ^ n : ℝ) : ℂ) • e -
    ((1 + μ : ℝ) : ℂ) • (((r ^ n : ℝ) : ℂ) • z - (T ^ n) z)
  have hstep (n : ℕ) : E (n + 1) = T (E n) +
      (((1 + μ) * (r ^ n * s + (r ^ n - r ^ (n + 1))) : ℝ) : ℂ) • z := by
    have hTe : T e = (r : ℂ) • e + ((1 + μ : ℝ) : ℂ) • ((s : ℂ) • z + (z - T z)) := by
      rw [← hz]; abel
    simp only [E, map_sub, map_smul, pow_succ', mul_apply_eq_comp, hTe]
    push_cast
    module
  have hE (n : ℕ) : ‖E n‖ ≤ (1 + μ) * (n * s + (1 - r ^ n)) * ‖z‖ := by
    induction n with
    | zero => simp [E]
    | succ n ih =>
      have hp : r ^ (n + 1) ≤ r ^ n := pow_le_pow_of_le_one hr0 hr1 (Nat.le_succ n)
      have hp1 : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1
      have hp0 : 0 ≤ r ^ n := pow_nonneg hr0 n
      rw [hstep]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by linarith) (add_nonneg (mul_nonneg hp0 hs) (by linarith)))]
      calc _ ≤ (1 + μ) * (n * s + (1 - r ^ n)) * ‖z‖ +
            (1 + μ) * (r ^ n * s + (r ^ n - r ^ (n + 1))) * ‖z‖ := by
              gcongr
              exact (hTn _).trans ih
        _ ≤ (1 + μ) * (n * s + (1 - r ^ n)) * ‖z‖ +
            (1 + μ) * (1 * s + (r ^ n - r ^ (n + 1))) * ‖z‖ := by gcongr
        _ = _ := by push_cast; ring
  have hTpow (x : H) : ‖(T ^ n) x‖ ≤ ‖x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (hTn _).trans ih
  have hp1 : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1
  have hp0 : 0 ≤ r ^ n := pow_nonneg hr0 n
  have hsplit : (T ^ n) e - ((r ^ n : ℝ) : ℂ) • e =
      E n + ((1 + μ : ℝ) : ℂ) • (((r ^ n : ℝ) : ℂ) • z - (T ^ n) z) := by
    simp only [E]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h2 : ‖((1 + μ : ℝ) : ℂ) • (((r ^ n : ℝ) : ℂ) • z - (T ^ n) z)‖ ≤
      (1 + μ) * ((r ^ n + 1) * ‖z‖) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp0]
    linarith [hTpow z]
  have h3 := hE n
  have h4 : 0 ≤ (1 + μ) * ‖z‖ := mul_nonneg (by linarith) (norm_nonneg _)
  nlinarith

/-- Chernoff limit at an eigenvector: if the step solutions with data `e` converge to
`(1 + μ)⁻¹ • e`, the powers `T j ^ (2 ^ j)` at step `τ / 2 ^ j` send `e` to `exp (-τ μ) • e` in
the limit. -/
theorem tendsto_pow_of_tendsto_step_solution (T : ℕ → H →L[ℂ] H) {τ μ : ℝ} (hτ : 0 < τ)
    (hμ : 0 ≤ μ) (hT : ∀ j, ‖T j‖ ≤ 1) {e : H} {u : ℕ → H}
    (hu : ∀ j, u j + (((τ / 2 ^ j : ℝ))⁻¹ : ℂ) • (u j - T j (u j)) = e)
    (hlim : Tendsto u atTop (𝓝 (((1 + μ : ℝ) : ℂ)⁻¹ • e))) :
    Tendsto (fun j => (T j ^ (2 ^ j)) e) atTop (𝓝 ((Real.exp (-τ * μ) : ℂ) • e)) := by
  have hpow : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hstep : Tendsto (fun j : ℕ => τ / 2 ^ j) atTop (𝓝 0) := hpow.const_div_atTop τ
  have hz : Tendsto (fun j => ‖u j - ((1 + μ : ℝ) : ℂ)⁻¹ • e‖) atTop (𝓝 0) := by
    simpa using (hlim.sub_const (((1 + μ : ℝ) : ℂ)⁻¹ • e)).norm
  have hμ1 : ((1 + μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hdiff : Tendsto (fun j => (T j ^ (2 ^ j)) e -
      (((1 - τ / 2 ^ j * μ) ^ (2 ^ j) : ℝ) : ℂ) • e) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun j => (1 + μ) * (τ + 3) * ‖u j - ((1 + μ : ℝ) : ℂ)⁻¹ • e‖)
    · have hsmall : ∀ᶠ j : ℕ in atTop, τ / 2 ^ j * μ < 1 := by
        have h := hstep.mul_const μ
        rw [zero_mul] at h
        exact h.eventually_lt_const one_pos
      filter_upwards [hsmall] with j hj
      have hs : 0 < τ / 2 ^ j := by positivity
      have hsc : ((τ / 2 ^ j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
      have h := norm_pow_sub_smul_le (hT j) hs.le hμ hj.le (e := e)
        (z := u j - ((1 + μ : ℝ) : ℂ)⁻¹ • e) ?_ (2 ^ j)
      · have hn : ((2 ^ j : ℕ) : ℝ) * (τ / 2 ^ j) = τ := by
          push_cast
          field_simp
        rwa [hn] at h
      · have h1 := congrArg (fun x => ((τ / 2 ^ j : ℝ) : ℂ) • x) (hu j)
        simp only [smul_add, smul_smul, mul_inv_cancel₀ hsc, one_smul] at h1
        have h2 : ((τ / 2 ^ j : ℝ) : ℂ) • (u j - ((1 + μ : ℝ) : ℂ)⁻¹ • e) +
            (u j - ((1 + μ : ℝ) : ℂ)⁻¹ • e - T j (u j - ((1 + μ : ℝ) : ℂ)⁻¹ • e)) =
            ((τ / 2 ^ j : ℝ) : ℂ) • e - ((1 + μ : ℝ) : ℂ)⁻¹ •
              (((τ / 2 ^ j : ℝ) : ℂ) • e + (e - T j e)) := by
          rw [← sub_eq_zero] at h1 ⊢
          rw [map_sub, map_smul, ← h1]
          module
        rw [h2, smul_sub, smul_inv_smul₀ hμ1]
        push_cast
        module
    · simpa using hz.const_mul ((1 + μ) * (τ + 3))
  have hscalar : Tendsto (fun j : ℕ => (1 - τ / 2 ^ j * μ) ^ (2 ^ j)) atTop
      (𝓝 (Real.exp (-τ * μ))) := by
    have h := (Real.tendsto_one_add_div_pow_exp (-τ * μ)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))
    refine h.congr fun j => ?_
    simp only [Function.comp_apply]
    push_cast
    congr 1
    ring
  have hsum := hdiff.add (((Complex.continuous_ofReal.tendsto _).comp hscalar).smul_const e)
  rw [zero_add] at hsum
  refine hsum.congr fun j => ?_
  simp only [Function.comp_apply, sub_add_cancel]

end HearingTetrahedra.HeatTrace
