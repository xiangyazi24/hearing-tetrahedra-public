import HearingTetrahedra.Wave.KeySeparationStrip

/-!
# Independence of even wedge functions with real parameters

The even functions `s ↦ K_ν (a + m s) + K_ν (a - m s)` for distinct triples `(a, m, ν)` with
`a ≥ 0`, `m > 0` and `ν > 0` nonintegral, together with the constant function, satisfy no
nontrivial linear relation at small positive real `s`. Among the terms of a relation, one with
the largest slope `m`, and then the least `ν` at the same offset and slope, has a branch point
of nonintegral exponent `ν` which no other term can compensate.
-/

noncomputable section

open Filter Topology

namespace HearingTetrahedra.Wave.KeySeparation

/-- Weight of the half with argument `a + m s`; at offset zero the two halves coincide and are
counted here. -/
def plusWeight (a : ℝ) : ℝ := if a = 0 then 2 else 1

/-- Weight of the half with argument `a - m s`. -/
def minusWeight (a : ℝ) : ℝ := if a = 0 then 0 else 1

/-- The weighted halves add up to the even sum. -/
theorem weighted_halves (ν a m s : ℝ) :
    plusWeight a * reciprocalDen ν (a + m * s) + minusWeight a * reciprocalDen ν (a + -m * s) =
      reciprocalDen ν (a + m * s) + reciprocalDen ν (a - m * s) := by
  by_cases h : a = 0
  · subst h
    have he := reciprocalDen_neg ν (m * s)
    simp only [plusWeight, minusWeight, if_true, zero_add, zero_sub, he]
    ring
  · simp only [plusWeight, minusWeight, if_neg h, one_mul, neg_mul, sub_eq_add_neg]

/-- The weight of the retained half never vanishes. -/
theorem plusWeight_ne_zero (a : ℝ) : plusWeight a ≠ 0 := by
  unfold plusWeight
  split_ifs <;> norm_num

variable {ι : Type*}

/-- A nonempty relation with only nonzero coefficients is impossible. -/
theorem relation_absurd (T : Finset ι) (hT : T.Nonempty) (a m ν b : ι → ℝ) (d : ℝ)
    (ha : ∀ k ∈ T, 0 ≤ a k) (hm : ∀ k ∈ T, 0 < m k) (hν : ∀ k ∈ T, 0 < ν k)
    (hint : ∀ k ∈ T, ∀ n : ℤ, ν k ≠ n)
    (hinj : ∀ j ∈ T, ∀ k ∈ T, a j = a k → m j = m k → ν j = ν k → j = k)
    (hb : ∀ k ∈ T, b k ≠ 0)
    (hrel : ∀ᶠ s : ℝ in 𝓝[>] 0, (∑ k ∈ T, b k *
      (reciprocalDen (ν k) (a k + m k * s) + reciprocalDen (ν k) (a k - m k * s))) + d = 0) :
    False := by
  classical
  obtain ⟨k₁, hk₁, hmax⟩ := T.exists_max_image m hT
  obtain ⟨k₀, hk₀', hmin⟩ := (T.filter fun k => a k = a k₁ ∧ m k = m k₁).exists_min_image ν
    ⟨k₁, Finset.mem_filter.mpr ⟨hk₁, rfl, rfl⟩⟩
  obtain ⟨hk₀, ha₀, hm₀⟩ := Finset.mem_filter.mp hk₀'
  rw [← ha₀, ← hm₀] at hmin
  rw [← hm₀] at hmax
  clear hk₀' ha₀ hm₀ hk₁
  have hM : 0 < m k₀ := hm k₀ hk₀
  have hMC : (m k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  let plus : ι → ℂ → ℂ := fun k s => reciprocalDenC (ν k) (a k + m k * s)
  let minus : ι → ℂ → ℂ := fun k s => reciprocalDenC (ν k) (a k + (-m k : ℝ) * s)
  let top := T.filter fun k => a k = a k₀ ∧ m k = m k₀
  let rest := T.filter fun k => ¬ (a k = a k₀ ∧ m k = m k₀)
  let R : ℂ → ℂ := fun s => (∑ k ∈ rest, ((b k * plusWeight (a k) : ℝ) : ℂ) * plus k s) +
    (∑ k ∈ T, ((b k * minusWeight (a k) : ℝ) : ℂ) * minus k s) + d
  let S : ℂ → ℂ := fun s => ∑ k ∈ top, ((b k * plusWeight (a k) : ℝ) : ℂ) * plus k s
  let F : ℂ → ℂ := fun s => S s + R s
  let z₀ : ℂ := (Complex.I - a k₀) / m k₀
  let c : ℂ := -Complex.I / m k₀
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hMC
  have hz₀re : z₀.re = -a k₀ / m k₀ := by simp [z₀, Complex.div_ofReal_re]
  have hz₀im : z₀.im = 1 / m k₀ := by simp [z₀, Complex.div_ofReal_im]
  -- the relation at real arguments
  have hF0 : ∀ᶠ s : ℝ in 𝓝[>] 0, F s = 0 := by
    filter_upwards [hrel] with s hs
    have hsplit : F s = (((∑ k ∈ T, b k * (reciprocalDen (ν k) (a k + m k * s) +
        reciprocalDen (ν k) (a k - m k * s))) + d : ℝ) : ℂ) := by
      have hp : ∀ k, plus k s = (reciprocalDen (ν k) (a k + m k * s) : ℝ) := by
        intro k
        rw [← reciprocalDenC_ofReal]
        simp [plus]
      have hq : ∀ k, minus k s = (reciprocalDen (ν k) (a k + -m k * s) : ℝ) := by
        intro k
        rw [← reciprocalDenC_ofReal]
        simp [minus]
      have hsum : S s + (∑ k ∈ rest, ((b k * plusWeight (a k) : ℝ) : ℂ) * plus k s) =
          ∑ k ∈ T, ((b k * plusWeight (a k) : ℝ) : ℂ) * plus k s :=
        Finset.sum_filter_add_sum_filter_not T _ _
      have hF : F s = (∑ k ∈ T, ((b k * plusWeight (a k) : ℝ) : ℂ) * plus k s) +
          (∑ k ∈ T, ((b k * minusWeight (a k) : ℝ) : ℂ) * minus k s) + d := by
        rw [← hsum]
        simp only [F, R]
        ring
      rw [hF, ← Finset.sum_add_distrib, Complex.ofReal_add, Complex.ofReal_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [hp, hq, ← weighted_halves]
      push_cast
      ring
    rw [hsplit, hs, Complex.ofReal_zero]
  -- meromorphy on the strip
  have hratio : ∀ k ∈ T, ∀ s : ℂ, |s.im| < 1 / m k₀ → |m k * s.im| < 1 := by
    intro k hk s hs
    rw [abs_mul, abs_of_pos (hm k hk)]
    calc
      m k * |s.im| ≤ m k₀ * |s.im| := mul_le_mul_of_nonneg_right (hmax k hk) (abs_nonneg _)
      _ < m k₀ * (1 / m k₀) := mul_lt_mul_of_pos_left hs hM
      _ = 1 := mul_one_div_cancel hM.ne'
  have hstrip : ∀ s : ℂ, |s.im| < 1 / m k₀ → MeromorphicAt F s := by
    intro s hs
    have hp : ∀ k ∈ T, MeromorphicAt (plus k) s := fun k hk =>
      meromorphicAt_reciprocalDenC _ _ _ (Or.inr (hratio k hk s hs))
    have hq : ∀ k ∈ T, MeromorphicAt (minus k) s := fun k hk =>
      meromorphicAt_reciprocalDenC _ _ _ (Or.inr (by
        rw [neg_mul, abs_neg]
        exact hratio k hk s hs))
    refine MeromorphicAt.fun_add (MeromorphicAt.fun_sum fun k hk => ?_)
      (MeromorphicAt.fun_add (MeromorphicAt.fun_add (MeromorphicAt.fun_sum fun k hk => ?_)
        (MeromorphicAt.fun_sum fun k hk => ?_)) (MeromorphicAt.const _ _))
    · exact (MeromorphicAt.const _ _).fun_mul (hp k (Finset.mem_filter.mp hk).1)
    · exact (MeromorphicAt.const _ _).fun_mul (hp k (Finset.mem_filter.mp hk).1)
    · exact (MeromorphicAt.const _ _).fun_mul (hq k hk)
  -- the remaining terms are meromorphic at the branch point
  have hRz : MeromorphicAt R z₀ := by
    refine MeromorphicAt.fun_add (MeromorphicAt.fun_add (MeromorphicAt.fun_sum fun k hk => ?_)
        (MeromorphicAt.fun_sum fun k hk => ?_)) (MeromorphicAt.const _ _)
    · obtain ⟨hkT, hk'⟩ := Finset.mem_filter.mp hk
      refine (MeromorphicAt.const _ _).fun_mul (meromorphicAt_reciprocalDenC _ _ _ ?_)
      rw [hz₀re, hz₀im]
      rcases (hmax k hkT).lt_or_eq with hlt | heq
      · right
        rw [mul_one_div, abs_of_pos (div_pos (hm k hkT) hM)]
        exact (div_lt_one hM).mpr hlt
      · left
        rw [heq, mul_div_cancel₀ _ hM.ne']
        intro h0
        exact hk' ⟨by linarith, heq⟩
    · by_cases h0 : a k = 0
      · have hzero : (fun s => ((b k * minusWeight (a k) : ℝ) : ℂ) * minus k s) = fun _ => 0 := by
          funext s
          simp [minusWeight, h0]
        rw [hzero]
        exact MeromorphicAt.const _ _
      refine (MeromorphicAt.const _ _).fun_mul (meromorphicAt_reciprocalDenC _ _ _ ?_)
      rw [hz₀re, hz₀im]
      rcases (hmax k hk).lt_or_eq with hlt | heq
      · right
        rw [neg_mul, abs_neg, mul_one_div, abs_of_pos (div_pos (hm k hk) hM)]
        exact (div_lt_one hM).mpr hlt
      · left
        rw [heq, neg_mul, mul_div_cancel₀ _ hM.ne']
        have h1 := lt_of_le_of_ne (ha k hk) (Ne.symm h0)
        have h2 := ha k₀ hk₀
        intro h3
        linarith
  -- zeros of the relation on the segment ending at the branch point
  have hzeros : ∃ᶠ ε : ℝ in 𝓝[>] 0, F (z₀ + c * ε) = 0 := by
    apply frequently_zero_on_segment hc
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    apply eventually_zero_on_strip (one_div_pos.mpr hM) hstrip hF0
    have him : (z₀ + c * ε).im = (1 - ε) * (1 / m k₀) := by
      rw [Complex.add_im, hz₀im]
      simp [c, Complex.div_ofReal_im, Complex.div_ofReal_re]
      ring
    rw [him, abs_of_pos (mul_pos (by linarith [hε.2]) (one_div_pos.mpr hM))]
    exact mul_lt_of_lt_one_left (one_div_pos.mpr hM) (by linarith [hε.1])
  -- the singular group on the segment
  let φ : ℝ → ℝ := fun ε => ∑ k ∈ top, b k * plusWeight (a k) *
    branchProfile (ν k) (Real.cos (Real.pi * ν k)) ε
  have hS : ∀ ε : ℝ, 0 < ε → ε < 2 → S (z₀ + c * ε) = φ ε := by
    intro ε h0 h2
    simp only [S, φ, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨-, hka, hkm⟩ := Finset.mem_filter.mp hk
    have harg : (a k : ℂ) + m k * (z₀ + c * ε) = Complex.I * (1 - ε) := by
      rw [hka, hkm]
      simp only [z₀, c]
      field_simp
      ring
    simp only [plus]
    rw [harg, reciprocalDenC_branch _ h0 h2, ← Complex.ofReal_mul]
  have hφ : Tendsto (fun ε : ℝ => φ ε * ε ^ (-ν k₀)) (𝓝[>] 0)
      (𝓝 (b k₀ * plusWeight (a k₀) * (2 * 2 ^ (-ν k₀)))) := by
    have hterm := tendsto_finsetSum top fun k hk =>
      (tendsto_branchProfile (Real.cos (Real.pi * ν k)) (hν k (Finset.mem_filter.mp hk).1)
        (hmin k hk)).const_mul (b k * plusWeight (a k))
    have hval : ∑ k ∈ top, b k * plusWeight (a k) *
        (2 * (0 : ℝ) ^ (ν k - ν k₀) * 2 ^ (-ν k₀)) =
        b k₀ * plusWeight (a k₀) * (2 * 2 ^ (-ν k₀)) := by
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k hk hne
        obtain ⟨hkT, hka, hkm⟩ := Finset.mem_filter.mp hk
        have hd : ν k - ν k₀ ≠ 0 := fun h0 =>
          hne (hinj k hkT k₀ hk₀ hka hkm (sub_eq_zero.mp h0))
        simp [Real.zero_rpow hd]
      · intro h
        exact absurd (Finset.mem_filter.mpr ⟨hk₀, rfl, rfl⟩) h
    rw [hval] at hterm
    refine hterm.congr fun ε => ?_
    simp only [φ, Finset.sum_mul, mul_assoc]
  have hC : b k₀ * plusWeight (a k₀) * (2 * (2 : ℝ) ^ (-ν k₀)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hb k₀ hk₀) (plusWeight_ne_zero _))
      (mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos two_pos _).ne')
  refine not_frequently_eq_of_nonintegral hRz.fun_neg hc (hint k₀ hk₀) hC hφ ?_
  refine (hzeros.and_eventually
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num))).mono ?_
  rintro ε ⟨h1, h2⟩
  rw [← hS ε h2.1 h2.2]
  exact (eq_neg_of_add_eq_zero_left h1).symm

/-- Every coefficient of a relation between distinct even wedge functions and the constant
vanishes. -/
theorem coefficients_eq_zero (T : Finset ι) (a m ν b : ι → ℝ) (d : ℝ)
    (ha : ∀ k ∈ T, 0 ≤ a k) (hm : ∀ k ∈ T, 0 < m k) (hν : ∀ k ∈ T, 0 < ν k)
    (hint : ∀ k ∈ T, ∀ n : ℤ, ν k ≠ n)
    (hinj : ∀ j ∈ T, ∀ k ∈ T, a j = a k → m j = m k → ν j = ν k → j = k)
    (hrel : ∀ᶠ s : ℝ in 𝓝[>] 0, (∑ k ∈ T, b k *
      (reciprocalDen (ν k) (a k + m k * s) + reciprocalDen (ν k) (a k - m k * s))) + d = 0) :
    ∀ k ∈ T, b k = 0 := by
  classical
  intro k hk
  by_contra hbk
  have hsub : ∀ j ∈ T.filter (fun j => b j ≠ 0), j ∈ T := fun j hj => (Finset.mem_filter.mp hj).1
  refine relation_absurd (T.filter fun j => b j ≠ 0) ⟨k, Finset.mem_filter.mpr ⟨hk, hbk⟩⟩
    a m ν b d (fun j hj => ha j (hsub j hj)) (fun j hj => hm j (hsub j hj))
    (fun j hj => hν j (hsub j hj)) (fun j hj => hint j (hsub j hj))
    (fun i hi j hj => hinj i (hsub i hi) j (hsub j hj))
    (fun j hj => (Finset.mem_filter.mp hj).2) ?_
  filter_upwards [hrel] with s hs
  rw [Finset.sum_filter_of_ne]
  · exact hs
  · intro j _ hne h0
    exact hne (by rw [h0, zero_mul])

end HearingTetrahedra.Wave.KeySeparation
