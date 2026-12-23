import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Marks
import HearingTetrahedra.Wave.ForbiddenTrace.CutBox.Reduction

/-! # Derivative bounds for the buffers with a Fourier factor

The factors of a Fourier mode are localized functions whose derivative constants grow
polynomially in the mode. -/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped Topology InnerProductSpace ComplexConjugate ContDiff Nat
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open PeriodicTrace LocalModel CutBox
open ForbiddenArc

namespace RegOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹]
  {S : Set E} {ε A : ℝ} {p : ℕ} {f : E → 𝔸}

/-- Composition with a contraction on the right. -/
theorem comp_right (hε : 0 < ε) (h : RegOn S ε p A f) {L : E' →L[ℝ] E} (hL : ‖L‖ ≤ 1)
    {S' : Set E'} (hS : ∀ x ∈ S', L x ∈ S) : RegOn S' ε p A (fun x => f (L x)) := by
  obtain ⟨a, h0, h1, h2⟩ := h.bound
  refine ⟨h.smooth.comp L.contDiff, a, h0, fun j hj x hx => ?_, h2⟩
  have e := L.iteratedFDeriv_comp_right h.smooth x (i := j) (mod_cast le_top)
  change ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ _
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_mul (h1 j hj _ (hS x hx))
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hL)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_).trans (mul_one _).le
  exact mul_nonneg (h0 j) (by positivity)

/-- Composition with a contraction on the left. -/
theorem comp_left (h : RegOn S ε p A f) {L : 𝔸 →L[ℝ] 𝔹} (hL : ‖L‖ ≤ 1) :
    RegOn S ε p A (fun x => L (f x)) := by
  obtain ⟨a, h0, h1, h2⟩ := h.bound
  refine ⟨L.contDiff.comp h.smooth, a, h0, fun j hj x hx => ?_, h2⟩
  have e := L.norm_iteratedFDeriv_comp_left (f := f) (x := x) h.smooth.contDiffAt
    (n := j) (mod_cast le_top)
  exact (e.trans (mul_le_of_le_one_left (norm_nonneg _) hL)).trans (h1 j hj x hx)

/-- Smooth functions have finite constants on compact sets. -/
theorem exists_of_isCompact (hε : 0 < ε) (hS : IsCompact S) (hf : ContDiff ℝ ∞ f) (p : ℕ) :
    ∃ A : ℝ, RegOn S ε p A f := by
  have h1 (j : ℕ) : ∃ C : ℝ, ∀ x ∈ S, ‖iteratedFDeriv ℝ j f x‖ ≤ C :=
    hS.exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (m := j) (mod_cast le_top)).continuousOn
  choose C hC using h1
  refine ⟨_, hf, fun j => max (C j) 0 * (ε ^ j / j !), fun j => by positivity,
    fun j _ x hx => ?_, le_rfl⟩
  have h2 : max (C j) 0 * (ε ^ j / j !) * (j ! / ε ^ j) = max (C j) 0 := by
    have : (j ! : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    field_simp
  rw [h2]
  exact (hC j x hx).trans (le_max_left _ _)

end RegOn

/-- The oscillating factor of a Fourier mode. -/
def character (l : ℝ) (t : ℝ) : ℂ := Complex.exp (Complex.I * ((l * t : ℝ) : ℂ))

theorem iteratedDeriv_character (l : ℝ) (j : ℕ) :
    iteratedDeriv j (character l) = fun t => (Complex.I * l) ^ j * character l t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((l * t : ℝ) : ℂ)) (Complex.I * l) t := by
      have h2 := ((hasDerivAt_id' t).const_mul l).ofReal_comp.const_mul Complex.I
      simpa using h2
    have h3 : HasDerivAt (character l) (character l t * (Complex.I * l)) t := h1.cexp
    rw [(h3.const_mul _).deriv, pow_succ]
    ring

theorem contDiff_character (l : ℝ) : ContDiff ℝ ∞ (character l) := by
  unfold character
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_id))).cexp

theorem norm_character (l t : ℝ) : ‖character l t‖ = 1 := by
  unfold character
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The constant of the oscillating factor. -/
theorem reg_character {S : Set ℝ} {s : ℝ} (hs : 0 < s) (p : ℕ) (l : ℝ) :
    RegOn S s p ((p + 1) * ((1 + s) * (1 + |l|)) ^ p) (character l) := by
  have hb : 1 ≤ (1 + s) * (1 + |l|) := by
    have h1 := abs_nonneg l
    nlinarith [mul_nonneg hs.le h1]
  refine ⟨contDiff_character l, fun j => (|l| * s) ^ j / j !, fun j => by positivity,
    fun j _ x _ => ?_, ?_⟩
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_character, norm_mul,
      norm_character, mul_one, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have : (j ! : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    refine le_of_eq ?_
    dsimp only
    rw [mul_pow]
    field_simp
  · have h1 : ∀ j ∈ Finset.range (p + 1), (|l| * s) ^ j / j ! ≤ ((1 + s) * (1 + |l|)) ^ p := by
      intro j hj
      have h2 : (1 : ℝ) ≤ j ! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr j.factorial_ne_zero
      refine (div_le_self (by positivity) h2).trans ?_
      refine (pow_le_pow_left₀ (by positivity) ?_ j).trans
        (pow_le_pow_right₀ hb (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      have h3 := abs_nonneg l
      nlinarith
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

variable {m : ℕ} {o : BoxCoord m → ℝ}

/-- A coordinate of the frequency is bounded by its norm. -/
theorem abs_le_norm_integerFrequency (n : BoxCoord m → ℤ) (q : BoxCoord m) :
    |(n q : ℝ)| ≤ ‖integerFrequency n‖ := by
  have h := PiLp.norm_apply_le (integerFrequency n) q
  exact h

/-- The factors of all Fourier modes, with one constant and one power. -/
theorem exists_factor_reg (β : Buffers o) (z : MarkedPoint m) {s : ℝ} (hs : 0 < s) (p : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : BoxCoord m → ℤ) (q : BoxCoord m),
      RegOn (closedBall (coord z q) s) s p (A * (1 + ‖integerFrequency n‖) ^ p)
        (factor 0 jointTest_zero o β n q) := by
  classical
  have h1 (q : BoxCoord m) : ∃ A : ℝ, RegOn (closedBall (coord z q) s) s p A
      (fun t => (β.val q t : ℂ)) :=
    RegOn.exists_of_isCompact hs (isCompact_closedBall _ _)
      (Complex.ofRealCLM.contDiff.comp (β.smooth q)) p
  choose A hA using h1
  have hA0 (q) : 0 ≤ A q := (hA q).nonneg
  have hπ : 0 < 2 * Real.pi := by positivity
  let D : ℝ := (p + 1) * ((1 + s) * (1 + 2 * Real.pi)) ^ p
  have hD : 0 ≤ D := by positivity
  refine ⟨(∑ q, A q) * D, mul_nonneg (Finset.sum_nonneg fun q _ => hA0 q) hD, fun n q => ?_⟩
  have h2 := (hA q).mul hs (reg_character (S := closedBall (coord z q) s) hs p
    (2 * Real.pi * n q))
  refine RegOn.mono h2 ?_
  have h3 : A q ≤ ∑ q, A q := Finset.single_le_sum (fun q _ => hA0 q) (Finset.mem_univ q)
  set X := ‖integerFrequency n‖ with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  have h4 : (1 + s) * (1 + |2 * Real.pi * n q|) ≤ (1 + s) * (1 + 2 * Real.pi) * (1 + X) := by
    rw [mul_assoc (1 + s)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [abs_mul, abs_of_pos hπ]
    have h5 := mul_le_mul_of_nonneg_left (abs_le_norm_integerFrequency n q) hπ.le
    nlinarith
  have h5 : ((p : ℝ) + 1) * ((1 + s) * (1 + |2 * Real.pi * n q|)) ^ p ≤ D * (1 + X) ^ p := by
    have h6 := pow_le_pow_left₀ (by positivity) h4 p
    rw [mul_pow _ (1 + X)] at h6
    calc _ ≤ ((p : ℝ) + 1) * (((1 + s) * (1 + 2 * Real.pi)) ^ p * (1 + X) ^ p) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by simp only [D]; ring
  calc _ ≤ (∑ q, A q) * (D * (1 + X) ^ p) :=
        mul_le_mul h3 h5 (by positivity) ((hA0 q).trans h3)
    _ = _ := by ring

/-- The delay factor of a Fourier mode as a time function. -/
def delayTest (β : Buffers o) (n : BoxCoord m → ℤ) (j : Fin (m + 1)) : TimeTest :=
  ⟨factor 0 jointTest_zero o β n (Sum.inr j), contDiff_factor 0 jointTest_zero o β n _,
    ((β.compact (Sum.inr j)).comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right⟩

theorem tsupport_factor (β : Buffers o) (n : BoxCoord m → ℤ) (q : BoxCoord m) :
    tsupport (factor 0 jointTest_zero o β n q) ⊆ tsupport (β.val q) := by
  refine closure_mono fun t ht h0 => ht ?_
  change (β.val q t : ℂ) * _ = 0
  rw [h0, Complex.ofReal_zero, zero_mul]

variable {β : Buffers o} {z : MarkedPoint m} {δ s : ℝ}

theorem tsupport_factor_subset (hβ : SmallBuffers β z δ) (hδ : δ ≤ s) (n : BoxCoord m → ℤ)
    (q : BoxCoord m) : tsupport (factor 0 jointTest_zero o β n q) ⊆ closedBall (coord z q) s := by
  intro t ht
  have h1 := hβ q (tsupport_factor β n q ht)
  rw [mem_closedBall, Real.dist_eq, abs_le]
  constructor <;> linarith [h1.1, h1.2]

/-- The delay factors are localized. -/
theorem delayTest_class (hβ : SmallBuffers β z δ) (hδ : δ ≤ s) {p : ℕ} {A : ℝ}
    {n : BoxCoord m → ℤ} (j : Fin (m + 1))
    (h : RegOn (closedBall (coord z (Sum.inr j)) s) s p A
      (factor 0 jointTest_zero o β n (Sum.inr j))) :
    TimeClass (z.2 j) s p A (delayTest β n j) :=
  ⟨h, tsupport_factor_subset hβ hδ n (Sum.inr j)⟩

theorem tsupport_site_subset (hβ : SmallBuffers β z δ) (hδ0 : 0 < δ) (hδ : 2 * δ ≤ s)
    (n : BoxCoord m → ℤ) (i : Fin (m + 1)) :
    tsupport (site 0 jointTest_zero o β n i) ⊆ closedBall (z.1 i) s := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  have h1 (d : Fin 3) : (x d - z.1 i d) ^ 2 ≤ δ ^ 2 := by
    have h2 : factor 0 jointTest_zero o β n (Sum.inl (i, d)) (x d) ≠ 0 := fun h0 =>
      hx (Finset.prod_eq_zero (Finset.mem_univ d) h0)
    have h3 := tsupport_factor_subset hβ le_rfl n _ (subset_tsupport _ h2)
    rw [mem_closedBall, Real.dist_eq] at h3
    exact sq_le_sq' (abs_le.mp h3).1 (abs_le.mp h3).2
  rw [mem_closedBall, dist_eq_norm]
  refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  nlinarith [h1 0, h1 1, h1 2]

theorem hasCompactSupport_site (hβ : SmallBuffers β z δ) (hδ0 : 0 < δ) (n : BoxCoord m → ℤ)
    (i : Fin (m + 1)) : HasCompactSupport (site 0 jointTest_zero o β n i) :=
  (isCompact_closedBall (z.1 i) (2 * δ)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_site_subset hβ hδ0 le_rfl n i)

/-- The derivative constant of a position factor. -/
theorem reg_site (hs : 0 < s) {p : ℕ} {A : ℝ} {n : BoxCoord m → ℤ}
    (h : ∀ q, RegOn (closedBall (coord z q) s) s p A (factor 0 jointTest_zero o β n q))
    (i : Fin (m + 1)) :
    RegOn (closedBall (z.1 i) s) s p (A ^ 3) (site 0 jointTest_zero o β n i) := by
  have h1 (d : Fin 3) : RegOn (closedBall (z.1 i) s) s p A
      (fun x : Point => factor 0 jointTest_zero o β n (Sum.inl (i, d)) (x d)) := by
    refine (h (Sum.inl (i, d))).comp_right hs (L := EuclideanSpace.proj (𝕜 := ℝ) d) ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_mul]
      exact PiLp.norm_apply_le x d
    · intro x hx
      rw [mem_closedBall, dist_eq_norm] at hx ⊢
      exact (PiLp.norm_apply_le (x - z.1 i) d).trans hx
  have h2 := ((h1 0).mul hs (h1 1)).mul hs (h1 2)
  have h3 : (fun x : Point => factor 0 jointTest_zero o β n (Sum.inl (i, 0)) (x 0) *
      factor 0 jointTest_zero o β n (Sum.inl (i, 1)) (x 1) *
      factor 0 jointTest_zero o β n (Sum.inl (i, 2)) (x 2)) =
      site 0 jointTest_zero o β n i := by
    funext x
    rw [site, Fin.prod_univ_three]
  rw [h3] at h2
  exact h2.mono (le_of_eq (by ring))

/-- The real and imaginary parts of a position factor are localized marks. -/
theorem site_class (hs : 0 < s) (hβ : SmallBuffers β z δ) (hδ0 : 0 < δ) (hδ : 2 * δ ≤ s)
    {p : ℕ} {A : ℝ} {n : BoxCoord m → ℤ}
    (h : ∀ q, RegOn (closedBall (coord z q) s) s p A (factor 0 jointTest_zero o β n q))
    (i : Fin (m + 1)) (c : SpaceTest)
    (hc : c = rePart _ (contDiff_site 0 jointTest_zero o β n i)
        (hasCompactSupport_site hβ hδ0 n i) ∨
      c = imPart _ (contDiff_site 0 jointTest_zero o β n i)
        (hasCompactSupport_site hβ hδ0 n i)) :
    MarkClass (z.1 i) s p (A ^ 3) c := by
  have h1 := reg_site hs h i
  have h2 := tsupport_site_subset hβ hδ0 hδ n i
  rcases hc with rfl | rfl
  · exact ⟨h1.comp_left (L := Complex.reCLM) Complex.reCLM_norm.le,
      (tsupport_rePart _ _).trans h2⟩
  · exact ⟨h1.comp_left (L := Complex.imCLM) Complex.imCLM_norm.le,
      (tsupport_imPart _ _).trans h2⟩

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
