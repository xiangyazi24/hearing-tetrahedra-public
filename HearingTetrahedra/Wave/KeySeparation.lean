import HearingTetrahedra.Wave.HalfSeries
import HearingTetrahedra.Wave.KeySeparationIndependence
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Independent reads of the universal wedge kernels

The universal wedge germs of distinct physical keys are linearly independent together with the
constant germ. A coordinate functional of this independent family, extended to all germs, is
the read required by `HasRead`.
-/

noncomputable section

open Filter Topology
open HearingTetrahedra.ActiveRow GermReading

namespace HearingTetrahedra.Wave.KeySeparation

/-- Linear independence of the germs of every finite support together with the constant gives
the reads. -/
theorem hasRead_of_relations {K E : Type*} [AddCommGroup E] [Module ℝ E] (G : K → E) (oneG : E)
    (h : ∀ (s : Finset K) (a : K → ℝ) (d : ℝ), (∑ j ∈ s, a j • G j) + d • oneG = 0 →
      (∀ j ∈ s, a j = 0) ∧ d = 0) : HasRead G oneG := by
  classical
  intro s hs
  obtain ⟨k, hk⟩ := hs
  let v : Option s → E := fun o => o.elim oneG fun j => G j
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_option] at hg
    let a : K → ℝ := fun j => if hj : j ∈ s then g (some ⟨j, hj⟩) else 0
    have hsum : ∑ j ∈ s, a j • G j = ∑ j : s, g (some j) • v (some j) := by
      rw [← Finset.sum_coe_sort s]
      apply Finset.sum_congr rfl
      intro j _
      simp [a, v]
    obtain ⟨h1, h2⟩ := h s a (g none) (by rw [hsum, add_comm]; exact hg)
    rintro (_ | ⟨j, hj⟩)
    · exact h2
    · simpa [a, hj] using h1 j hj
  let coord : Option s → ℝ := fun o => if o = some ⟨k, hk⟩ then 1 else 0
  obtain ⟨R, hR⟩ := LinearMap.exists_extend ((Module.Basis.span hv).constr ℝ coord)
  have hval : ∀ o, R (v o) = coord o := by
    intro o
    have h1 := LinearMap.congr_fun hR (Module.Basis.span hv o)
    rw [Module.Basis.constr_basis] at h1
    simpa using h1
  refine ⟨k, hk, R, ?_, ?_, ?_⟩
  · simpa [v, coord] using hval none
  · simpa [v, coord] using hval (some ⟨k, hk⟩)
  · intro j hj hne
    simpa [v, coord, hne] using hval (some ⟨j, hj⟩)

/-- The squared resultant and squared skew are determined by the squared offset and squared
slope. -/
theorem resultant_sq_unique {q₁ q₂ t₁ t₂ : ℝ} (h₁ : 0 < q₁) (h₂ : 0 < q₂) (hq₁ : q₁ ≤ 1)
    (hq₂ : q₂ ≤ 1) (ht₁ : t₁ ≤ 1) (ht₂ : t₂ ≤ 1)
    (hslope : t₁ * q₂ = t₂ * q₁)
    (hoffset : (1 - q₁) * (1 - t₁) * q₂ = (1 - q₂) * (1 - t₂) * q₁) : q₁ = q₂ := by
  have h3 : (q₂ - q₁) * (1 - t₂ * q₁) = 0 := by
    linear_combination hoffset + (1 - q₁) * hslope
  rcases mul_eq_zero.mp h3 with h | h
  · linarith
  · have hq1 : q₁ = 1 := by nlinarith
    have hq2 : q₂ = 1 := by nlinarith
    rw [hq1, hq2]

/-- The offset of a physical key is nonnegative. -/
theorem offset_nonneg (k : Key) : 0 ≤ k.c₀ := div_nonneg (Real.sqrt_nonneg _) k.Qpos.le

/-- The slope of a physical key is positive. -/
theorem slope_pos (k : Key) : 0 < k.c₁ := div_pos k.skewPos k.Qpos

/-- The reciprocal opening parameter is positive. -/
theorem nu_pos (k : Key) : 0 < k.nu := div_pos Real.pi_pos k.anglePos

/-- The wedge numerator is nonzero because the opening parameter is not an integer. -/
theorem numerator_ne_zero (k : Key) : k.e ≠ 0 := by
  have hsin : Real.sin (Real.pi * k.nu) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
    apply k.active n
    apply mul_left_cancel₀ Real.pi_ne_zero
    rw [mul_comm Real.pi (n : ℝ), hn]
    rfl
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (nu_pos k).ne') hsin)
    (mul_ne_zero two_ne_zero Real.pi_ne_zero)

/-- A physical key is determined by its offset, slope and opening parameter. -/
theorem key_unique {j k : Key} (h₀ : j.c₀ = k.c₀) (h₁ : j.c₁ = k.c₁) (hν : j.nu = k.nu) :
    j = k := by
  have hjQ := j.Qpos
  have hkQ := k.Qpos
  have hjs := j.skewPos
  have hks := k.skewPos
  have hslope : j.skew * k.Q = k.skew * j.Q := (div_eq_div_iff hjQ.ne' hkQ.ne').mp h₁
  have hsq : ∀ i : Key, 0 ≤ (1 - i.Q ^ 2) * (1 - i.skew ^ 2) := fun i =>
    mul_nonneg (by nlinarith [i.Qpos, i.Qle]) (by nlinarith [i.skewPos, i.skewLe])
  have hoff : (1 - j.Q ^ 2) * (1 - j.skew ^ 2) * k.Q ^ 2 =
      (1 - k.Q ^ 2) * (1 - k.skew ^ 2) * j.Q ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) ((div_eq_div_iff hjQ.ne' hkQ.ne').mp h₀)
    simpa only [mul_pow, Real.sq_sqrt (hsq _)] using h
  have hQ2 : j.Q ^ 2 = k.Q ^ 2 :=
    resultant_sq_unique (pow_pos hjQ 2) (pow_pos hkQ 2) (pow_le_one₀ hjQ.le j.Qle)
      (pow_le_one₀ hkQ.le k.Qle)
      (pow_le_one₀ hjs.le j.skewLe) (pow_le_one₀ hks.le k.skewLe)
      (by rw [← mul_pow, ← mul_pow, hslope]) hoff
  have hQ : j.Q = k.Q := (pow_left_inj₀ hjQ.le hkQ.le two_ne_zero).mp hQ2
  have hs : j.skew = k.skew := by
    rw [hQ] at hslope
    exact mul_right_cancel₀ hkQ.ne' hslope
  have hangle : j.angle = k.angle := by
    have h := (div_eq_div_iff j.anglePos.ne' k.anglePos.ne').mp hν
    exact (mul_left_cancel₀ Real.pi_ne_zero h).symm
  cases j
  cases k
  simp only at hQ hs hangle
  subst hQ hs hangle
  rfl

/-- The wedge kernel is the numerator times the reciprocal denominator. -/
theorem wedge_eq (k : Key) (t : ℝ) : k.wedge t = k.e * reciprocalDen k.nu t := rfl

/-- A finite combination of function germs is the germ of the combination. -/
theorem germ_combination {ι : Type*} {l : Filter ℝ} (s : Finset ι) (a : ι → ℝ) (f : ι → ℝ → ℝ) :
    ∑ k ∈ s, a k • (Filter.Germ.ofFun (l := l) (f k) : Filter.Germ l ℝ) =
      Filter.Germ.ofFun (l := l) fun x => ∑ k ∈ s, a k * f k x := by
  have h := map_sum (Filter.Germ.coeRingHom (R := ℝ) l) (fun k => a k • f k) s
  have hf : (fun x => ∑ k ∈ s, a k * f k x) = ∑ k ∈ s, a k • f k := by
    funext x
    simp [Finset.sum_apply]
  rw [hf]
  exact h.symm

/-- The wedge germs of distinct physical keys satisfy no relation with the constant germ. -/
theorem wave_relation_trivial (s : Finset Key) (a : Key → ℝ) (d : ℝ)
    (h : (∑ k ∈ s, a k • Comparison.vary Rigidity.waveVarying k) + d • Rigidity.waveOne = 0) :
    (∀ k ∈ s, a k = 0) ∧ d = 0 := by
  have hzero : ∀ k ∈ s, a k = 0 := by
    have hgerm : ∀ᶠ z in 𝓝[>] (0 : ℝ),
        (∑ k ∈ s, (a k * (k.Q * k.skew)⁻¹) * Rigidity.waveVaryingFn k z) + d = 0 := by
      have h1 : (∑ k ∈ s, a k • Comparison.vary Rigidity.waveVarying k) =
          ∑ k ∈ s, (a k * (k.Q * k.skew)⁻¹) • Rigidity.waveVarying k :=
        Finset.sum_congr rfl fun k _ => smul_smul _ _ _
      rw [h1] at h
      have h2 := germ_combination (l := 𝓝[>] (0 : ℝ)) s (fun k => a k * (k.Q * k.skew)⁻¹)
        Rigidity.waveVaryingFn
      have h3 := (congrArg (· + d • Rigidity.waveOne) h2).symm.trans h
      have h4 : (fun z => (∑ k ∈ s, (a k * (k.Q * k.skew)⁻¹) * Rigidity.waveVaryingFn k z) +
          d • Rigidity.waveOneFn z) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := Filter.Germ.coe_eq.mp h3
      filter_upwards [h4] with z hz
      simpa [Rigidity.waveOneFn] using hz
    have hsq : Tendsto (fun x : ℝ => x ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous fun x : ℝ => x ^ 2 := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact pow_pos (Set.mem_Ioi.mp hx) 2
    have hcoef := coefficients_eq_zero s Key.c₀ Key.c₁ Key.nu
      (fun k => a k * (k.Q * k.skew)⁻¹ * (k.e / 2)) d (fun k _ => offset_nonneg k)
      (fun k _ => slope_pos k) (fun k _ => nu_pos k) (fun k _ => k.active)
      (fun j _ k _ => key_unique) (by
        filter_upwards [hsq.eventually hgerm, self_mem_nhdsWithin] with x hx hx0
        rw [← hx]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [Rigidity.waveVaryingFn, Real.sqrt_sq (Set.mem_Ioi.mp hx0).le, wedge_eq, wedge_eq]
        ring)
    intro k hk
    have hc := hcoef k hk
    have he : k.e / 2 ≠ 0 := div_ne_zero (numerator_ne_zero k) two_ne_zero
    have hden : (k.Q * k.skew)⁻¹ ≠ 0 := inv_ne_zero k.denominator_pos.ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right he)).resolve_right hden
  refine ⟨hzero, ?_⟩
  rw [Finset.sum_eq_zero fun k hk => by rw [hzero k hk, zero_smul], zero_add] at h
  exact (smul_eq_zero.mp h).resolve_right Rigidity.waveOne_ne

/-- For every nonempty finite set of keys there are a key in the set and a linear functional on
germs at zero that is one on the normalized wedge germ of this key and zero on constants and on the
germs of the other keys. Hence a finite combination of the wedge germs determines its coefficients.
-/
theorem waveKernelSeparation : Rigidity.WaveKernelSeparation :=
  hasRead_of_relations _ _ wave_relation_trivial

end HearingTetrahedra.Wave.KeySeparation
