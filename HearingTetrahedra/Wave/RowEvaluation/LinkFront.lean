import HearingTetrahedra.Wave.RowEvaluation.ChainFront
import HearingTetrahedra.Wave.RowEvaluation.LinkIncrease

/-!
# The front of an arbitrary first gap along the chain

The kernel of the first gap is sent to the base point by the gaps between. If the wave that
arrives there is known up to rapid decay, it can be put into the integral over the two marks at
the base point.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

namespace LinkData

variable {r : ℕ} {D : LinkData r}

/-- Away from the last gap the function of the frequency does not depend on the dual
frequency. -/
theorem test_of_ne (D : LinkData r) {j : Fin (r + 3)} (hj : j ≠ Fin.last (r + 2)) (τ l : ℝ) :
    D.test τ l j = timeTest (D.lw j) l := by
  have h1 : splitLaw D.jt D.lw (Fin.last (r + 2)) τ j = D.lw j := by
    funext s
    rw [splitLaw, if_neg hj, mul_one]
  rw [test, h1]

/-- The front of the first gap gives the kernel of the first gap. -/
theorem Admissible.firstGap (h : D.Admissible) {K : ℝ → Point × Point → ℂ} {y₀ z₀ : Point}
    {δ : ℝ} (hfront : HasFront (D.modes 0) (D.lw 0) K y₀ z₀ δ)
    (h1 : tsupport (D.aperture (0 : Fin (r + 2)).succ) ⊆ Metric.ball y₀ δ)
    (h0 : tsupport (D.aperture 0) ⊆ Metric.ball z₀ δ) (Z : Point → ℂ)
    (hZ : Z = D.ap 0 ∨ Z = fun y => D.ap 0 y * D.height y) (N : ℕ) :
    ∃ C l₀ : ℝ, 0 ≤ C ∧ ∀ τ l : ℝ, l₀ ≤ l → FirstGap (D.modes 0)
      (D.modes (0 : Fin (r + 2)).succ) (D.modes (Fin.last (r + 2))) (D.test τ l 0) (K l)
        (C / l ^ N) (D.ap (0 : Fin (r + 2)).succ) Z := by
  obtain ⟨ha, _, _, _, hh⟩ := h.complex
  obtain ⟨C, l₀, hC, hb⟩ := hfront N
  refine ⟨C, l₀, hC, fun τ l hl a b => ?_⟩
  have hap (j) : tsupport (D.ap j) ⊆ tsupport (D.aperture j) :=
    closure_mono fun x hx => mem_support.mpr fun h' => hx (by simp [ap, h'])
  have hZ' : ContDiff ℝ ∞ Z ∧ tsupport Z ⊆ tsupport (D.aperture 0) := by
    rcases hZ with rfl | rfl
    · exact ⟨(ha 0).1, hap 0⟩
    · exact ⟨(ha 0).1.mul hh, tsupport_mul_subset_left.trans (hap 0)⟩
  have h2 := endAmplitude_facts (M := D.model 0) (M' := .free) (h.images 0) trivial (D.place 0)
    D.lastPlace (ha (0 : Fin (r + 2)).succ).1 hZ'.1 (fun y hy => h.chamber y fun h' => hy (by
      rw [ap, h', Complex.ofReal_zero])) (fun y _ => mem_univ y) a b
  rw [← D.modes_mid 0, ← D.modes_last] at h2
  rw [D.test_of_ne (Fin.last_pos (n := r + 1)).ne]
  exact hb l hl _ h2.1 (h2.2.trans (prod_mono ((hap _).trans h1) (hZ'.2.trans h0)))

/-- The integral at the base point with a wave times a constant. -/
theorem increase_mul_const (D : LinkData r) (τ l : ℝ) (V : Point × Point → ℂ) (b : ℂ) :
    D.increase τ l (fun x => V x * b) = b * baseIntegral D.lastPlace (D.aperture 0)
      (D.ap (Fin.last (r + 2))) D.step D.base D.dir
        (splitLaw D.jt D.lw (Fin.last (r + 2)) τ (Fin.last (r + 2))) l V := by
  rw [increase, baseIntegral, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  have h1 : (fun y => D.ap (Fin.last (r + 2)) y *
      ((D.height z - D.height y) * (V (z, y) * b))) = fun y => D.ap (Fin.last (r + 2)) y *
        (((D.step ⟪z - D.base, D.dir⟫ - D.step ⟪y - D.base, D.dir⟫ : ℝ) : ℂ) * V (z, y)) * b := by
    funext y
    simp only [height, Complex.ofReal_sub]
    ring
  rw [h1, gapOp_mul_const, D.modes_last, ap, test]
  ring

/-- The gaps between send the kernels `K l` to the waves `V l` at the base point, up to rapid
decay on the apertures of the first and of the last mark. The first variable of `V l` is the
position of the first mark. -/
def Sends (D : LinkData r) (K V : ℝ → Point × Point → ℂ) : Prop :=
  ∀ N : ℕ, ∃ C l₀ : ℝ, 0 ≤ C ∧ ∀ τ l : ℝ, l₀ ≤ l → ∀ z y : Point, D.aperture 0 z ≠ 0 →
    D.aperture (Fin.last (r + 2)) y ≠ 0 →
      ‖sentWave D.modes (D.test τ l) D.ap (K l) z y - V l (z, y)‖ ≤ C / l ^ N

/-- The wave at the base point can be replaced by a wave that agrees with it up to rapid decay. -/
theorem Admissible.exists_transport (h : D.Admissible) {K V : ℝ → Point × Point → ℂ}
    (hK : ∀ l, Measurable (K l)) (hKb : ∀ l, ∃ c, ∀ z, ‖K l z‖ ≤ c) (hV : ∀ l, Measurable (V l))
    (hVb : ∀ l, ∃ c, ∀ z, ‖V l z‖ ≤ c) (hsend : D.Sends K V) (N : ℕ) :
    ∃ C l₀ : ℝ, 0 ≤ C ∧ 1 ≤ l₀ ∧ ∀ τ l : ℝ, l₀ ≤ l → ‖D.increase τ l
      (fun x => sentWave D.modes (D.test τ l) D.ap (K l) x.1 x.2) -
        baseIntegral D.lastPlace (D.aperture 0) (D.ap (Fin.last (r + 2))) D.step D.base D.dir
          (splitLaw D.jt D.lw (Fin.last (r + 2)) τ (Fin.last (r + 2))) l (V l)‖ ≤
            C * (1 + τ ^ 2)⁻¹ / l ^ N := by
  obtain ⟨ha, hl, _, _, hh⟩ := h.complex
  obtain ⟨C', l₀, hC', hs⟩ := hsend (N + 6)
  obtain ⟨A, hA, ht⟩ := h.exists_test_bound
  obtain ⟨H, hH0, hH⟩ := h.height_bounded
  obtain ⟨B, hB0, hB⟩ := exists_mode_bound (h.byImages (Fin.last (r + 1)))
    (D.laterPlace (Fin.last (r + 1)))
  have hi (j) : Integrable (D.ap j) := (ha j).1.continuous.integrable_of_hasCompactSupport (ha j).2
  let X₀ := ∫ x, ‖D.ap 0 x‖
  let X₁ := ∫ x, ‖D.ap (Fin.last (r + 2)) x‖
  have hX₀ : 0 ≤ X₀ := integral_nonneg fun x => norm_nonneg _
  have hX₁ : 0 ≤ X₁ := integral_nonneg fun x => norm_nonneg _
  refine ⟨X₀ * (A * (B * B * X₁) * (2 * H * C')), max l₀ 1, by positivity, le_max_right _ _,
    fun τ l hl' => ?_⟩
  have hl1 : 1 ≤ l := (le_max_right _ _).trans hl'
  have hl0 : 0 < l := one_pos.trans_le hl1
  obtain ⟨c, hc⟩ := hKb l
  obtain ⟨c', hc'⟩ := hVb l
  obtain ⟨hVm, v, hv⟩ := h.sentWave_facts (hK l) hc τ hl1
  obtain ⟨t1, t2, t3⟩ := ht τ l hl1 (Fin.last (r + 1))
  rw [if_pos rfl] at t3
  have hne (j) {y : Point} (hy : D.ap j y ≠ 0) : D.aperture j y ≠ 0 := fun h' =>
    hy (by simp [ap, h'])
  have h4 := norm_increase_sub_le (F := D.modes (Fin.last (r + 1)).succ) hB0 hB t1 t2
    (ha (Fin.last (r + 2))).1.continuous.measurable (hi _) (hi 0) hh.continuous.measurable hH
    (v := max v c') hVm (hV l) (fun x => (hv x).trans (le_max_left _ _))
    (fun x => (hc' x).trans (le_max_right _ _)) (η := C' / l ^ (N + 6)) (by positivity)
    fun z y hz hy => hs τ l ((le_max_left _ _).trans hl') z y (hne _ hz) (hne _ hy)
  have h5 := D.increase_mul_const τ l (V l) 1
  simp only [mul_one, one_mul] at h5
  rw [← h5]
  refine h4.trans ?_
  have h6 : (∫ x, ‖D.ap 0 x‖) * ((∫ a, ‖D.test τ l (Fin.last (r + 1)).succ
      ((D.modes (Fin.last (r + 1)).succ).frequency a)‖ ∂(D.modes (Fin.last (r + 1)).succ).measure) *
        (B * B * ∫ x, ‖D.ap (Fin.last (r + 2)) x‖) * (2 * H * (C' / l ^ (N + 6)))) ≤
      X₀ * ((A * l ^ 6 * (1 + τ ^ 2)⁻¹) * (B * B * X₁) * (2 * H * (C' / l ^ (N + 6)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right t3 (by positivity)) (by positivity)) hX₀
  refine h6.trans_eq ?_
  rw [pow_add]
  field_simp

end LinkData

end HearingTetrahedra.Wave.RowEvaluation
