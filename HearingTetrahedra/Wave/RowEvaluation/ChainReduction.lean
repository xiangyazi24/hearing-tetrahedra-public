import HearingTetrahedra.Wave.RowEvaluation.ChainIsolation
import HearingTetrahedra.Wave.RowEvaluation.PathSnoc

/-!
# Reduction of a chain to the integral at the base point

The weight of a chain is the increase of a function between the last and the first mark, times a
product of apertures. If the first gap is given by a kernel, the chain is an integral over the
first mark. The last gap acts on the wave that the kernel sends through the gaps between.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {r : ℕ} {B M : ℝ}

/-- The first gap is given by the kernel `K` with relative error `ε` for the amplitudes with
apertures `X` and `X'` and the modes of the neighbouring gaps. -/
def FirstGap (F G G' : GapModes) (t : ℝ → ℂ) (K : Point × Point → ℂ) (ε : ℝ)
    (X X' : Point → ℂ) : Prop :=
  ∀ a b : ModeIndex, ‖(∫ d, t (F.frequency d) * (∫ z : Point × Point,
    F.mode d z.1 * conj (F.mode d z.2) * endAmplitude G G' X X' a b z) ∂F.measure) -
      ∫ z, K z * endAmplitude G G' X X' a b z‖ ≤ ε * ∫ z, ‖endAmplitude G G' X X' a b z‖

/-- The wave that the kernel sends from the first mark `z` to the last mark. -/
def sentWave (F : Fin (r + 3) → GapModes) (t : Fin (r + 3) → ℝ → ℂ)
    (X : Fin (r + 3) → Point → ℂ) (K : Point × Point → ℂ) (z y : Point) : ℂ :=
  pathOp (r + 1) (fun j => F j.castSucc.succ) (fun j => t j.castSucc.succ)
    (fun j => X j.castSucc.succ) (fun y => K (y, z)) y

/-- Isolation of the first and of the last gap for a product of apertures. -/
theorem norm_chain_product_le {F : Fin (r + 3) → GapModes} {t : Fin (r + 3) → ℝ → ℂ}
    {X : Fin (r + 3) → Point → ℂ}
    (hP : PathBound (fun j => F j.succ) (fun j => t j.succ) (fun j => X j.succ) B M)
    (hXm : Measurable (X 0)) (hX : Integrable (X 0)) (hM : ∫ x, ‖X 0 x‖ ≤ M)
    (hint : Integrable (fun n => (∏ j, t j ((F j).frequency (n j))) *
      chainCoef F (fun x => ∏ i, X i (x i)) n) (chainMeasure F))
    {K : Point × Point → ℂ} (hK : Measurable K) {c : ℝ} (hc : ∀ z, ‖K z‖ ≤ c) {ε : ℝ}
    (hε : 0 ≤ ε) (hgap : FirstGap (F 0) (F (0 : Fin (r + 2)).succ) (F (Fin.last (r + 2))) (t 0) K ε
      (X (0 : Fin (r + 2)).succ) (X 0)) :
    ‖chainForm F t (fun x => ∏ i, X i (x i)) - ∫ z, X 0 z * gapOp (F (Fin.last (r + 2)))
      (t (Fin.last (r + 2))) (fun y => X (Fin.last (r + 2)) y * sentWave F t X K z y) z‖ ≤
        ε * (M * ∏ j : Fin (r + 2), ((∫ a, ‖t j.succ ((F j.succ).frequency a)‖
          ∂(F j.succ).measure) * (B * B * M))) := by
  have h := norm_chainForm_sub_le hP hXm hX hM hint hK hc hε hgap
  simp only [pathOp_last (r + 1), Fin.succ_last] at h
  exact h

/-- The operator of a gap on a difference. -/
theorem gapOp_sub {F : GapModes} (hB0 : 0 ≤ B) (hB : ∀ a x, ‖F.mode a x‖ ≤ B) {t : ℝ → ℂ}
    (htm : Measurable t) (ht : Integrable (fun a => t (F.frequency a)) F.measure)
    {f g : Point → ℂ} (hfm : Measurable f) (hf : Integrable f) (hgm : Measurable g)
    (hg : Integrable g) (z : Point) :
    gapOp F t (fun y => f y - g y) z = gapOp F t f z - gapOp F t g z := by
  have h1 := gapOp_add hB0 hB htm ht hfm hf (g := fun y => g y * (-1)) (hgm.mul_const _)
    (hg.mul_const _) z
  rw [gapOp_mul_const, mul_neg_one, ← sub_eq_add_neg] at h1
  rw [← h1]
  congr 1
  funext y
  ring

/-- The two parts of the weight at the first mark combine to the increase of `h`. -/
theorem integral_increase {F : GapModes} (hB0 : 0 ≤ B) (hB : ∀ a x, ‖F.mode a x‖ ≤ B)
    {t : ℝ → ℂ} (htm : Measurable t) (ht : Integrable (fun a => t (F.frequency a)) F.measure)
    {X Z h : Point → ℂ} (hXm : Measurable X) (hX : Integrable X)
    (hZ : Integrable Z) (hhm : Measurable h) {H : ℝ} (hh : ∀ y, ‖h y‖ ≤ H)
    {V : Point × Point → ℂ} (hV : Measurable V) {v : ℝ} (hv : ∀ z, ‖V z‖ ≤ v) :
    (∫ z, Z z * h z * gapOp F t (fun y => X y * V (z, y)) z) -
      ∫ z, Z z * gapOp F t (fun y => X y * h y * V (z, y)) z =
        ∫ z, Z z * gapOp F t (fun y => X y * ((h z - h y) * V (z, y))) z := by
  have hv0 : 0 ≤ v := (norm_nonneg _).trans (hv 0)
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hh 0)
  have hVz (z : Point) : Measurable fun y => V (z, y) := hV.comp measurable_prodMk_left
  have hXh : Integrable fun y => X y * h y :=
    hX.mul_bdd (c := H) hhm.aestronglyMeasurable (ae_of_all _ hh)
  have hm1 : Measurable fun z => gapOp F t (fun y => X y * V (z, y)) z :=
    (measurable_gapOp_param F htm hXm (P := Point) hV).comp (measurable_id.prodMk measurable_id)
  have hm2 : Measurable fun z => gapOp F t (fun y => X y * h y * V (z, y)) z :=
    (measurable_gapOp_param F htm (hXm.mul hhm) (P := Point) hV).comp
      (measurable_id.prodMk measurable_id)
  have hi1 : Integrable fun z => Z z * h z * gapOp F t (fun y => X y * V (z, y)) z :=
    (hZ.mul_bdd (c := H) hhm.aestronglyMeasurable (ae_of_all _ hh)).mul_bdd
      hm1.aestronglyMeasurable (ae_of_all _ fun z =>
        norm_gapOp_le hB0 hB ht hX le_rfl hv0 (fun y => hv (z, y)) z)
  have hi2 : Integrable fun z => Z z * gapOp F t (fun y => X y * h y * V (z, y)) z :=
    hZ.mul_bdd hm2.aestronglyMeasurable (ae_of_all _ fun z =>
      norm_gapOp_le hB0 hB ht hXh le_rfl hv0 (fun y => hv (z, y)) z)
  rw [← integral_sub hi1 hi2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  have h1 : (fun y => X y * ((h z - h y) * V (z, y))) =
      fun y => X y * V (z, y) * h z - X y * h y * V (z, y) := by
    funext y
    ring
  have h2 : Integrable fun y => X y * V (z, y) :=
    hX.mul_bdd (hVz z).aestronglyMeasurable (ae_of_all _ fun y => hv (z, y))
  have h3 : Integrable fun y => X y * h y * V (z, y) :=
    hXh.mul_bdd (hVz z).aestronglyMeasurable (ae_of_all _ fun y => hv (z, y))
  have h4 := gapOp_sub (f := fun y => X y * V (z, y) * h z) (g := fun y => X y * h y * V (z, y))
    hB0 hB htm ht ((hXm.mul (hVz z)).mul_const _) (h2.mul_const _)
      ((hXm.mul hhm).mul (hVz z)) h3 z
  rw [h1, h4, gapOp_mul_const]
  ring

/-- The increase integral depends only on the wave near the two marks. -/
theorem norm_increase_sub_le {F : GapModes} (hB0 : 0 ≤ B) (hB : ∀ a x, ‖F.mode a x‖ ≤ B)
    {t : ℝ → ℂ} (htm : Measurable t) (ht : Integrable (fun a => t (F.frequency a)) F.measure)
    {X Z h : Point → ℂ} (hXm : Measurable X) (hX : Integrable X)
    (hZ : Integrable Z) (hhm : Measurable h) {H : ℝ} (hh : ∀ y, ‖h y‖ ≤ H)
    {V V' : Point × Point → ℂ} (hV : Measurable V) (hV' : Measurable V') {v η : ℝ}
    (hv : ∀ z, ‖V z‖ ≤ v) (hv' : ∀ z, ‖V' z‖ ≤ v) (hη : 0 ≤ η)
    (hd : ∀ z y, Z z ≠ 0 → X y ≠ 0 → ‖V (z, y) - V' (z, y)‖ ≤ η) :
    ‖(∫ z, Z z * gapOp F t (fun y => X y * ((h z - h y) * V (z, y))) z) -
      ∫ z, Z z * gapOp F t (fun y => X y * ((h z - h y) * V' (z, y))) z‖ ≤
        (∫ z, ‖Z z‖) * ((∫ a, ‖t (F.frequency a)‖ ∂F.measure) * (B * B * ∫ x, ‖X x‖) *
          (2 * H * η)) := by
  have hv0 : 0 ≤ v := (norm_nonneg _).trans (hv 0)
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hh 0)
  let P : Fin 1 → GapModes := fun _ => F
  have hPB : PathBound P (fun _ => t) (fun _ => X) B (∫ x, ‖X x‖) :=
    ⟨hB0, integral_nonneg fun x => norm_nonneg _, fun _ => hB, fun _ => hXm, fun _ => hX,
      fun _ => le_rfl, fun _ => htm, fun _ => ht⟩
  have hhh (z y : Point) : ‖h z - h y‖ ≤ 2 * H := by
    linarith [norm_sub_le (h z) (h y), hh z, hh y]
  have hfull {U : Point × Point → ℂ} (hU : Measurable U) (hUb : ∀ z, ‖U z‖ ≤ v) :
      Measurable (fun z : Point × Point => (h z.1 - h z.2) * U z) ∧
        ∀ z y, ‖(h z - h y) * U (z, y)‖ ≤ 2 * H * v := by
    refine ⟨((hhm.comp measurable_fst).sub (hhm.comp measurable_snd)).mul hU, fun z y => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hhh z y) (hUb _) (norm_nonneg _) (by positivity)
  have hi {U : Point × Point → ℂ} (hU : Measurable U) (hUb : ∀ z, ‖U z‖ ≤ v) :
      Integrable fun z => Z z * gapOp F t (fun y => X y * ((h z - h y) * U (z, y))) z := by
    obtain ⟨h1, h2⟩ := hfull hU hUb
    exact hZ.mul_bdd ((measurable_gapOp_param F htm hXm (P := Point) h1).comp
      (measurable_id.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ fun z =>
        norm_gapOp_le hB0 hB ht hX le_rfl (by positivity) (h2 z) z)
  rw [← integral_sub (hi hV hv) (hi hV' hv')]
  refine (norm_integral_le_of_norm_le (hZ.norm.mul_const ((∫ a, ‖t (F.frequency a)‖ ∂F.measure) *
    (B * B * ∫ x, ‖X x‖) * (2 * H * η))) (ae_of_all _ fun z => ?_)).trans_eq
      (integral_mul_const _ _)
  rw [← mul_sub, norm_mul]
  by_cases hz : Z z = 0
  · simp [hz]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h3 := norm_pathOp_sub_le hPB (h := fun y => (h z - h y) * V (z, y))
    (h' := fun y => (h z - h y) * V' (z, y)) ((hfull hV hv).1.comp measurable_prodMk_left)
    ((hfull hV' hv').1.comp measurable_prodMk_left) ((hfull hV' hv').2 z)
    (η := 2 * H * η) (by positivity) (fun y hy => by
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (hhh z y) (hd z y hz hy) (norm_nonneg _) (by positivity)) z
  simpa [pathOp, P] using h3

end HearingTetrahedra.Wave.RowEvaluation
