import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Reading the nearest wall from the coefficients

With two contacts the coefficients of the germ are, up to one positive factor,
the Taylor coefficients of an even circle mean `M`. This mean is analytic
inside the first wall distance `d` and has there the form
`h (w² - d²) / √(d² - w²) + A w`. The coefficients determine `d`, and they
determine the value of `M` at the origin and the germ of `h` up to one
common positive factor.
-/

noncomputable section

namespace HearingTetrahedra.LowContactGerm

open Filter Set
open scoped Topology Nat

/-- The Gaussian mean of `|z| ^ (2 k)` in the transverse plane, at imaginary arguments and in
units of the diameter `2 R`. -/
def momentFactor (R : ℝ) (k : ℕ) : ℝ :=
  (-1) ^ k * (4 ^ k * k ! : ℝ) / ((2 * k)! * (2 * R) ^ (2 * k))

/-- The coefficients with even index at least two are the Taylor coefficients of the circle
mean `M`, up to one positive factor. -/
def MeanGerm (R : ℝ) (c : ℕ → ℝ) (M : ℝ → ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ k : ℕ, c (2 * k + 2) = κ * (momentFactor R k * iteratedDeriv (2 * k) M 0)

/-- The circle mean determined by the coefficients has its first wall at the distance `d`, with
numerator `E` along the wall. Its value at the origin is `m`. -/
def HasWallGerm (R : ℝ) (c : ℕ → ℝ) (d m : ℝ) (E : ℝ → ℝ) : Prop :=
  0 < d ∧ ∃ M h A : ℝ → ℝ, M 0 = m ∧ MeanGerm R c M ∧ (∀ w, M (-w) = M w) ∧
    AnalyticOnNhd ℝ M (Ioo (-d) d) ∧ AnalyticAt ℝ h 0 ∧ h 0 ≠ 0 ∧
    (∀ᶠ t in 𝓝 0, h (t ^ 2) = E t) ∧ AnalyticAt ℝ A d ∧
    ∀ᶠ w in 𝓝[<] d, M w = h (w ^ 2 - d ^ 2) / √(d ^ 2 - w ^ 2) + A w

theorem momentFactor_ne_zero {R : ℝ} (hR : 0 < R) (k : ℕ) : momentFactor R k ≠ 0 := by
  unfold momentFactor
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)) (by positivity)

/-- An even function has vanishing odd derivatives at zero. -/
private theorem odd_deriv {M : ℝ → ℝ} (hM : ∀ w, M (-w) = M w) (k : ℕ) :
    iteratedDeriv (2 * k + 1) M 0 = 0 := by
  have h := iteratedDeriv_comp_neg (2 * k + 1) M 0
  rw [funext hM, neg_zero, (odd_two_mul_add_one k).neg_one_pow, neg_smul, one_smul] at h
  linarith

/-- An analytic function with vanishing derivatives at a point vanishes near it. -/
private theorem eventually_zero {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (h : ∀ n, iteratedDeriv n g 0 = 0) : ∀ᶠ w in 𝓝 0, g w = 0 := by
  have hser := hg.hasFPowerSeriesAt
  have hz : (FormalMultilinearSeries.ofScalars ℝ (fun n => iteratedDeriv n g 0 / n.factorial)) =
      (0 : FormalMultilinearSeries ℝ ℝ ℝ) := by
    have e : (fun n : ℕ => iteratedDeriv n g 0 / n.factorial) = 0 := by
      funext n
      rw [h, zero_div, Pi.zero_apply]
    rw [e]
    exact FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero ℝ ℝ
  rw [hz] at hser
  exact hser.eventually_eq_zero

/-- Two circle means with the same coefficients are proportional near the origin. -/
private theorem means_proportional {R : ℝ} (hR : 0 < R) {c : ℕ → ℝ} {M N : ℝ → ℝ}
    (hM : MeanGerm R c M) (hN : MeanGerm R c N) (eM : ∀ w, M (-w) = M w)
    (eN : ∀ w, N (-w) = N w) (aM : AnalyticAt ℝ M 0) (aN : AnalyticAt ℝ N 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ w in 𝓝 0, M w = μ * N w := by
  obtain ⟨κ, hκ, h1⟩ := hM
  obtain ⟨κ', hκ', h2⟩ := hN
  refine ⟨κ' / κ, div_pos hκ' hκ, ?_⟩
  have hder (n : ℕ) : iteratedDeriv n (fun w => M w - κ' / κ * N w) 0 = 0 := by
    have e1 : iteratedDeriv n (fun w => M w - κ' / κ * N w) 0 =
        iteratedDeriv n M 0 - κ' / κ * iteratedDeriv n N 0 := by
      rw [← iteratedDeriv_const_mul_field]
      exact iteratedDeriv_fun_sub aM.contDiffAt (analyticAt_const.mul aN).contDiffAt
    rw [e1]
    obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
    · have h := (h1 k).symm.trans (h2 k)
      have hf := momentFactor_ne_zero hR k
      have h' : κ * iteratedDeriv (2 * k) M 0 = κ' * iteratedDeriv (2 * k) N 0 := by
        apply mul_left_cancel₀ hf
        linarith
      field_simp
      linarith
    · rw [odd_deriv eM, odd_deriv eN]
      ring
  filter_upwards [eventually_zero (aM.sub (analyticAt_const.mul aN)) hder] with w hw
  exact sub_eq_zero.mp hw

private theorem sqrt_tendsto (d : ℝ) :
    Tendsto (fun w : ℝ => √(d ^ 2 - w ^ 2)) (𝓝[<] d) (𝓝 0) := by
  have h : Continuous fun w : ℝ => √(d ^ 2 - w ^ 2) := by fun_prop
  simpa using (h.tendsto d).mono_left nhdsWithin_le_nhds

/-- A circle mean with a wall at `d` is unbounded at `d`. -/
private theorem not_continuous {d : ℝ} (hd : 0 < d) {M h A : ℝ → ℝ} (ah : AnalyticAt ℝ h 0)
    (h0 : h 0 ≠ 0) (aA : AnalyticAt ℝ A d)
    (hM : ∀ᶠ w in 𝓝[<] d, M w = h (w ^ 2 - d ^ 2) / √(d ^ 2 - w ^ 2) + A w) :
    ¬ ContinuousAt M d := by
  intro hc
  apply h0
  have hs := sqrt_tendsto d
  have h1 : Tendsto (fun w => √(d ^ 2 - w ^ 2) * M w) (𝓝[<] d) (𝓝 (0 * M d)) :=
    hs.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have h2 : Tendsto (fun w => h (w ^ 2 - d ^ 2) + √(d ^ 2 - w ^ 2) * A w) (𝓝[<] d)
      (𝓝 (h 0 + 0 * A d)) := by
    refine Tendsto.add (ah.continuousAt.tendsto.comp ?_)
      (hs.mul (aA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    have h : Continuous fun w : ℝ => w ^ 2 - d ^ 2 := by fun_prop
    simpa using (h.tendsto d).mono_left nhdsWithin_le_nhds
  have h3 := h1.congr' (f₂ := fun w => h (w ^ 2 - d ^ 2) + √(d ^ 2 - w ^ 2) * A w) ?_
  · have := tendsto_nhds_unique h2 h3
    simpa using this
  · filter_upwards [hM, self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hd)] with w h4 h5 h6
    have h5' : w < d := h5
    have : 0 < √(d ^ 2 - w ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    rw [h4]
    field_simp

/-- The square root substitution `w = √(d² - q²)`. -/
private theorem substitution_analytic {d : ℝ} (hd : 0 < d) {A : ℝ → ℝ} (hA : AnalyticAt ℝ A d) :
    AnalyticAt ℝ (fun q => A √(d ^ 2 - q ^ 2)) 0 := by
  have h1 : AnalyticAt ℝ (fun q : ℝ => √(d ^ 2 - q ^ 2)) 0 := by
    have h2 : AnalyticAt ℝ (fun q : ℝ => d ^ 2 - q ^ 2) 0 := analyticAt_const.sub (analyticAt_id.pow 2)
    have h3 : (0 : ℝ) < d ^ 2 - 0 ^ 2 := by
      have := pow_pos hd 2
      linarith
    have h4 := (Real.contDiffAt_sqrt (n := ⊤) h3.ne').analyticAt
    exact AnalyticAt.comp (g := Real.sqrt) h4 h2
  exact AnalyticAt.comp (g := A) (by
    have : √(d ^ 2 - 0 ^ 2) = d := by rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hd.le]
    rwa [this]) h1

/-- **The coefficients determine the wall distance and the numerator up to a factor.** -/
theorem wallGerm_unique {R : ℝ} (hR : 0 < R) {c : ℕ → ℝ} {d d' m m' : ℝ}
    {E E' : ℝ → ℝ} (H : HasWallGerm R c d m E) (H' : HasWallGerm R c d' m' E') :
    d = d' ∧ ∃ μ : ℝ, 0 < μ ∧ m = μ * m' ∧ ∀ᶠ t in 𝓝 0, E t = μ * E' t := by
  -- A common wall distance follows because one mean is unbounded where the other is analytic.
  have key {d d' m m' : ℝ} {E E' : ℝ → ℝ} (H : HasWallGerm R c d m E)
      (H' : HasWallGerm R c d' m' E') :
      ¬ d < d' := by
    intro hlt
    obtain ⟨hd, M, h, A, -, m1, m2, m3, m4, m5, -, m7, m8⟩ := H
    obtain ⟨hd', N, -, -, -, n1, n2, n3, -⟩ := H'
    have n3' : AnalyticOnNhd ℝ N (Ioo (-d) d) := fun x hx =>
      n3 x ⟨by linarith [hx.1], hx.2.trans hlt⟩
    have z : (0 : ℝ) ∈ Ioo (-d) d := ⟨by linarith, hd⟩
    obtain ⟨μ, -, e⟩ := means_proportional hR m1 n1 m2 n2 (m3 0 z) (n3' 0 z)
    have heq := m3.eqOn_of_preconnected_of_eventuallyEq
      (fun x hx => analyticAt_const.mul (n3' x hx)) isPreconnected_Ioo z e
    have hc : ContinuousAt (fun w => μ * N w) d :=
      continuousAt_const.mul (n3 d ⟨by linarith, hlt⟩).continuousAt
    refine not_continuous hd (M := fun w => μ * N w) m4 m5 m7 ?_ hc
    filter_upwards [m8, self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hd)] with w h1 h2 h3
    rw [← h1]
    exact (heq ⟨by linarith, h2⟩).symm
  have hdd : d = d' := le_antisymm (not_lt.mp (key H' H)) (not_lt.mp (key H H'))
  subst hdd
  refine ⟨rfl, ?_⟩
  obtain ⟨hd, M, h, A, hm, m1, m2, m3, m4, -, m6, m7, m8⟩ := H
  obtain ⟨-, N, k, B, hn, n1, n2, n3, n4, -, n6, n7, n8⟩ := H'
  have z : (0 : ℝ) ∈ Ioo (-d) d := ⟨by linarith, hd⟩
  obtain ⟨μ, hμ, e⟩ := means_proportional hR m1 n1 m2 n2 (m3 0 z) (n3 0 z)
  have heq := m3.eqOn_of_preconnected_of_eventuallyEq
    (fun x hx => analyticAt_const.mul (n3 x hx)) isPreconnected_Ioo z e
  refine ⟨μ, hμ, by rw [← hm, ← hn]; exact heq z, ?_⟩
  let P := fun q : ℝ => h (-q ^ 2) - μ * k (-q ^ 2)
  let Q := fun q : ℝ => A √(d ^ 2 - q ^ 2) - μ * B √(d ^ 2 - q ^ 2)
  have aneg : AnalyticAt ℝ (fun q : ℝ => -q ^ 2) 0 := (analyticAt_id.pow 2).neg
  have aP : AnalyticAt ℝ P 0 :=
    (AnalyticAt.comp (g := h) (by simpa using m4) aneg).sub
      (analyticAt_const.mul (AnalyticAt.comp (g := k) (by simpa using n4) aneg))
  have aQ : AnalyticAt ℝ Q 0 :=
    (substitution_analytic hd m7).sub (analyticAt_const.mul (substitution_analytic hd n7))
  have hline : Tendsto (fun q : ℝ => √(d ^ 2 - q ^ 2)) (𝓝[>] 0) (𝓝[<] d) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun q : ℝ => √(d ^ 2 - q ^ 2) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hd.le] at this
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have hq' : 0 < q := hq
      rw [mem_Iio, Real.sqrt_lt' hd]
      nlinarith
  have hPQ : ∀ᶠ q in 𝓝[>] (0 : ℝ), P q + q * Q q = 0 := by
    filter_upwards [hline.eventually m8, hline.eventually n8, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds hd)] with q h1 h2 h3 h4
    have h3' : 0 < q := h3
    have hpos : 0 < d ^ 2 - q ^ 2 := by nlinarith
    have hsq := Real.sq_sqrt hpos.le
    have hw : √(d ^ 2 - q ^ 2) ∈ Ioo (-d) d := by
      constructor
      · linarith [Real.sqrt_nonneg (d ^ 2 - q ^ 2)]
      · rw [Real.sqrt_lt' hd]
        nlinarith
    have h5 : M √(d ^ 2 - q ^ 2) = μ * N √(d ^ 2 - q ^ 2) := heq hw
    rw [h1, h2, hsq, show d ^ 2 - (d ^ 2 - q ^ 2) = q ^ 2 by ring, Real.sqrt_sq h3'.le,
      show d ^ 2 - q ^ 2 - d ^ 2 = -q ^ 2 by ring] at h5
    simp only [P, Q]
    field_simp at h5
    linarith
  have hall : ∀ᶠ q in 𝓝 (0 : ℝ), P q + q * Q q = 0 := by
    have aPQ : AnalyticAt ℝ (fun q => P q + q * Q q) 0 := aP.add (analyticAt_id.mul aQ)
    refine aPQ.frequently_zero_iff_eventually_zero.mp ?_
    exact hPQ.frequently.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  have hneg : Tendsto (fun q : ℝ => -q) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  have hP : ∀ᶠ q in 𝓝 (0 : ℝ), P q = 0 := by
    filter_upwards [hall, hneg.eventually hall] with q h1 h2
    have e1 : P (-q) = P q := by simp only [P, neg_sq]
    have e2 : Q (-q) = Q q := by simp only [Q, neg_sq]
    rw [e1, e2] at h2
    linarith
  have hx : ∀ᶠ x in 𝓝[<] (0 : ℝ), h x = μ * k x := by
    have hroot : Tendsto (fun x : ℝ => √(-x)) (𝓝[<] 0) (𝓝 0) := by
      have hc : Continuous fun x : ℝ => √(-x) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
    filter_upwards [hroot.eventually hP, self_mem_nhdsWithin] with x h1 h2
    have h2' : x < 0 := h2
    simp only [P] at h1
    rw [Real.sq_sqrt (by linarith), neg_neg] at h1
    linarith
  have hx' : ∀ᶠ x in 𝓝 (0 : ℝ), h x = μ * k x := by
    refine (m4.frequently_eq_iff_eventually_eq (analyticAt_const.mul n4)).mp ?_
    exact hx.frequently.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
  have hsq : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  filter_upwards [m6, n6, hsq.eventually hx'] with t h1 h2 h3
  rw [← h1, ← h2, h3]

end HearingTetrahedra.LowContactGerm
