import HearingTetrahedra.Wave.RowEvaluation.BaseFlux
import HearingTetrahedra.Wave.RowEvaluation.ChainIncrease
import HearingTetrahedra.Wave.RowEvaluation.PathInduction

/-!
# The front of the edge along the chain

The half-wave across the active edge is a superposition of plane waves. The gaps between send it
to the base point, up to rapid decay and with a sign.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The constant of the front kernel. -/
def frontConst (l : ℝ) : ℂ := ((l ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ)

/-- The constant of the front kernel grows like the square of the frequency. -/
theorem norm_frontConst_le (l : ℝ) : ‖frontConst l‖ ≤ l ^ 2 := by
  have h1 : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [frontConst, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact div_le_self (sq_nonneg l) h1

/-- The constant of the front kernel cancels the constant of the transverse integral. -/
theorem frontConst_mul (l : ℝ) (hl : l ≠ 0) :
    frontConst l * ((2 * Real.pi / l : ℝ) : ℂ) ^ 2 = 1 := by
  rw [frontConst, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  have h1 : l ^ 2 / (4 * Real.pi ^ 2) * (2 * Real.pi / l) ^ 2 = 1 := by
    field_simp
    norm_num
  rw [h1, Complex.ofReal_one]

/-- The front kernel as a superposition of plane waves. The first position is the later one. -/
def edgeKernel (ν : Dir → Point) (M : Point × Dir → ℝ) (q : Dir → ℂ) (l : ℝ)
    (z : Point × Point) : ℂ := frontConst l * dirWave ν M q l z.2 z.1

namespace ChainData

variable {r : ℕ} {D : ChainData r} {ν : Dir → Point} {M : Point × Dir → ℝ} {q : Dir → ℂ}

/-- Away from the last gap the function of the frequency does not depend on the dual
frequency. -/
theorem test_of_ne (D : ChainData r) {j : Fin (r + 3)} (hj : j ≠ Fin.last (r + 2)) (τ l : ℝ) :
    D.test τ l j = timeTest (D.lw j) l := by
  have h1 : splitLaw D.jt D.lw (Fin.last (r + 2)) τ j = D.lw j := by
    funext s
    rw [splitLaw, if_neg hj, mul_one]
  rw [test, h1]

/-- The front of the wedge gives the kernel of the first gap. -/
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

/-- The gaps between send the front to the base point. -/
theorem sentWave_edge (D : ChainData r) (τ l : ℝ) (z y : Point) :
    sentWave D.modes (D.test τ l) D.ap (edgeKernel ν M q l) z y =
      pathOp (r + 1) (fun j => (D.model j).modes (D.place j))
        (fun j => timeTest (D.lw j.castSucc.succ) l)
          (fun j y => (D.aperture j.castSucc.succ y : ℂ)) (dirWave ν M q l z) y *
            frontConst l := by
  have h1 : (fun j : Fin (r + 1) => D.modes j.castSucc.succ) =
      fun j => (D.model j).modes (D.place j) := funext D.modes_mid
  have h2 : (fun j : Fin (r + 1) => D.test τ l j.castSucc.succ) =
      fun j => timeTest (D.lw j.castSucc.succ) l := by
    funext j
    refine D.test_of_ne ?_ τ l
    rw [← Fin.succ_last]
    exact fun h => (Fin.castSucc_lt_last j).ne (Fin.succ_inj.mp h)
  rw [sentWave, h1, h2, ← pathOp_mul_const]
  congr 1
  funext y
  rw [edgeKernel, mul_comm]

/-- The integral at the base point with a wave times a constant. -/
theorem increase_mul_const (D : ChainData r) (τ l : ℝ) (V : Point × Point → ℂ) (b : ℂ) :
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

/-- The wave at the base point is the superposition of the plane waves after the motions of the
chosen images. -/
theorem Admissible.exists_transport (h : D.Admissible) (hν : ContDiff ℝ ∞ ν)
    (hM : ContDiff ℝ ∞ M) (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) {K : Set Dir}
    (hqK : tsupport q ⊆ K) {g : (j : Fin (r + 1)) → (D.model j).images.Element}
    {a : Fin (r + 1) → ℝ} {δ : ℝ} (hpath : PassesPath D.model D.place g a D.base D.base ν M K
      (fun j => D.aperture j.castSucc.succ) δ) {G : Point ≃ᵃⁱ[ℝ] Point}
    (hG : ∀ y, pathMotion (r + 1) D.model D.place g y = G y)
    (h0 : ∀ y, D.aperture 0 y ≠ 0 → ‖y - D.base‖ ≤ δ)
    (h1 : ∀ y, D.aperture (Fin.last (r + 2)) y ≠ 0 → ‖y - D.base‖ ≤ δ)
    (hlaw : ∀ j : Fin (r + 1), tsupport (D.lw j.castSucc.succ) ⊆ Metric.closedBall (a j) δ)
    (hone : ∀ j : Fin (r + 1), ∫ s, D.lw j.castSucc.succ s = 1) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ l : ℝ, 1 ≤ l → ‖D.increase τ l
      (fun x => sentWave D.modes (D.test τ l) D.ap (edgeKernel ν M q l) x.1 x.2) -
        (pathSign D.model g * frontConst l) * baseIntegral D.lastPlace (D.aperture 0)
          (D.ap (Fin.last (r + 2))) D.step D.base D.dir
            (splitLaw D.jt D.lw (Fin.last (r + 2)) τ (Fin.last (r + 2))) l
              (fun x => dirWave (pullDir G ν) (pullShift G ν M) q l x.1 x.2)‖ ≤
                C * (1 + τ ^ 2)⁻¹ / l ^ N := by
  obtain ⟨ha, hl, _, _, hh⟩ := h.complex
  obtain ⟨C', hC', hp⟩ := hpath q hq hqc hqK (fun j => D.lw j.castSucc.succ) (fun j => (hl _).1)
    hlaw hone (N + 8)
  obtain ⟨A, hA, ht⟩ := h.exists_test_bound
  obtain ⟨H, hH0, hH⟩ := h.height_bounded
  obtain ⟨B, hB0, hB⟩ := exists_mode_bound (h.byImages (Fin.last (r + 1)))
    (D.fullPlace (Fin.last (r + 1)).succ)
  have hi (j) : Integrable (D.ap j) := (ha j).1.continuous.integrable_of_hasCompactSupport (ha j).2
  let X₀ := ∫ x, ‖D.ap 0 x‖
  let X₁ := ∫ x, ‖D.ap (Fin.last (r + 2)) x‖
  have hX₀ : 0 ≤ X₀ := integral_nonneg fun x => norm_nonneg _
  have hX₁ : 0 ≤ X₁ := integral_nonneg fun x => norm_nonneg _
  refine ⟨X₀ * (A * (B * B * X₁) * (2 * H * C')), by positivity, fun τ l hl1 => ?_⟩
  have hl0 : 0 < l := one_pos.trans_le hl1
  let b : ℂ := pathSign D.model g * frontConst l
  let V' : Point × Point → ℂ :=
    fun x => dirWave (pullDir G ν) (pullShift G ν M) q l x.1 x.2 * b
  have hcont := continuous_dirWave_pair (contDiff_pullDir G hν) (contDiff_pullShift G hν hM)
    hq.continuous hqc l
  have hV'm : Measurable V' := (hcont.mul continuous_const).measurable
  have hV'b (x) : ‖V' x‖ ≤ (∫ d, ‖q d‖) * ‖b‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_dirWave_le _ _ _ _ _ _) (norm_nonneg _)
  have hKm : Measurable (edgeKernel ν M q l) :=
    ((continuous_dirWave hν hM hq.continuous hqc l).const_mul _).measurable
  have hKb (z) : ‖edgeKernel ν M q l z‖ ≤ ‖frontConst l‖ * ∫ d, ‖q d‖ := by
    rw [edgeKernel, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_dirWave_le _ _ _ _ _ _) (norm_nonneg _)
  obtain ⟨hVm, v, hv⟩ := h.sentWave_facts hKm hKb τ hl1
  obtain ⟨t1, t2, t3⟩ := ht τ l hl1 (Fin.last (r + 1))
  rw [if_pos rfl] at t3
  have hne (j) {y : Point} (hy : D.ap j y ≠ 0) : D.aperture j y ≠ 0 := fun h' =>
    hy (by simp [ap, h'])
  have hclose (z y : Point) (hz : D.ap 0 z ≠ 0) (hy : D.ap (Fin.last (r + 2)) y ≠ 0) :
      ‖sentWave D.modes (D.test τ l) D.ap (edgeKernel ν M q l) z y - V' (z, y)‖ ≤
        l ^ 2 * (C' / l ^ (N + 8)) := by
    have h2 := hp y z (h1 y (hne _ hy)) (h0 z (hne _ hz)) l hl1
    have h3 : V' (z, y) = pathSign D.model g *
        dirWave ν M q l z (pathMotion (r + 1) D.model D.place g y) * frontConst l := by
      rw [hG, dirWave_pull]
      simp only [V', b]
      ring
    rw [sentWave_edge, h3, ← sub_mul, norm_mul, mul_comm]
    exact mul_le_mul (norm_frontConst_le l) h2 (norm_nonneg _) (sq_nonneg l)
  have h4 := norm_increase_sub_le (F := D.modes (Fin.last (r + 1)).succ) hB0 hB t1 t2
    (ha (Fin.last (r + 2))).1.continuous.measurable (hi _) (hi 0) hh.continuous.measurable hH
    (v := max v ((∫ d, ‖q d‖) * ‖b‖)) hVm hV'm (fun x => (hv x).trans (le_max_left _ _))
    (fun x => (hV'b x).trans (le_max_right _ _)) (η := l ^ 2 * (C' / l ^ (N + 8)))
    (by positivity) hclose
  have h5 := D.increase_mul_const τ l
    (fun x => dirWave (pullDir G ν) (pullShift G ν M) q l x.1 x.2) b
  rw [← h5]
  refine h4.trans ?_
  have h6 : (∫ x, ‖D.ap 0 x‖) * ((∫ a, ‖D.test τ l (Fin.last (r + 1)).succ
      ((D.modes (Fin.last (r + 1)).succ).frequency a)‖ ∂(D.modes (Fin.last (r + 1)).succ).measure) *
        (B * B * ∫ x, ‖D.ap (Fin.last (r + 2)) x‖) * (2 * H * (l ^ 2 * (C' / l ^ (N + 8))))) ≤
      X₀ * ((A * l ^ 6 * (1 + τ ^ 2)⁻¹) * (B * B * X₁) *
        (2 * H * (l ^ 2 * (C' / l ^ (N + 8))))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right t3 (by positivity)) (by positivity)) hX₀
  refine h6.trans_eq ?_
  rw [pow_add]
  field_simp

end ChainData

end HearingTetrahedra.Wave.RowEvaluation
