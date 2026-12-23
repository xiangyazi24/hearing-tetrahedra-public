import HearingTetrahedra.Wave.RowEvaluation.ChainReduction
import HearingTetrahedra.Wave.RowEvaluation.PlacedFront
import HearingTetrahedra.Wave.RowEvaluation.PathTransport
import HearingTetrahedra.Wave.RowEvaluation.LawMoment
import HearingTetrahedra.Wave.RowEvaluation.ChainPairing

/-!
# The chain of a carrier that meets one active edge

The first gap crosses the active edge and is modelled by a wedge. The last gap is short and
free, and its two marks lie at the base point. The gaps between are treated by images. The
weight is the increase of a step function between the last and the first mark, times a product
of apertures and laws of the delays.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The data of a chain with a wedge gap, `r + 1` gaps treated by images and a short free gap. -/
structure ChainData (r : ℕ) where
  /-- The opening of the wedge. -/
  opening : ℝ
  /-- The placement of the wedge. -/
  wedgePlace : Point ≃ᵃⁱ[ℝ] Point
  /-- The models of the gaps between. -/
  model : Fin (r + 1) → WaveModel
  /-- The placements of the gaps between. -/
  place : Fin (r + 1) → Point ≃ᵃⁱ[ℝ] Point
  /-- The placement of the last gap. -/
  lastPlace : Point ≃ᵃⁱ[ℝ] Point
  /-- The apertures of the marks. -/
  aperture : Fin (r + 3) → Point → ℝ
  /-- The laws of the delays. The law of the last delay is only a cutoff. -/
  law : Fin (r + 3) → ℝ → ℝ
  /-- The joint law of the last delay and the total delay. -/
  joint : ℝ × ℝ → ℝ
  /-- The step function. -/
  step : ℝ → ℝ
  /-- The base point. -/
  base : Point
  /-- The direction of the ray at the base point. -/
  dir : Point

namespace ChainData

variable {r : ℕ} (D : ChainData r)

/-- The model of every gap. -/
def fullModel : Fin (r + 3) → WaveModel :=
  Fin.cons (.wedge D.opening) (Fin.snoc (α := fun _ => WaveModel) D.model .free)

/-- The placement of every gap. -/
def fullPlace : Fin (r + 3) → Point ≃ᵃⁱ[ℝ] Point :=
  Fin.cons D.wedgePlace (Fin.snoc (α := fun _ => Point ≃ᵃⁱ[ℝ] Point) D.place D.lastPlace)

/-- The modes of every gap. -/
def modes (j : Fin (r + 3)) : GapModes := (D.fullModel j).modes (D.fullPlace j)

/-- The gaps between. -/
theorem modes_mid (j : Fin (r + 1)) :
    D.modes j.castSucc.succ = (D.model j).modes (D.place j) := by
  simp only [modes, fullModel, fullPlace, Fin.cons_succ, Fin.snoc_castSucc]

/-- The last gap is free. -/
theorem modes_last : D.modes (Fin.last (r + 2)) = WaveModel.free.modes D.lastPlace := by
  rw [← Fin.succ_last]
  simp only [modes, fullModel, fullPlace, Fin.cons_succ, Fin.snoc_last]

/-- The aperture with complex values. -/
def ap (j : Fin (r + 3)) (y : Point) : ℂ := (D.aperture j y : ℂ)

/-- The law with complex values. -/
def lw (j : Fin (r + 3)) (s : ℝ) : ℂ := (D.law j s : ℂ)

/-- The joint law with complex values. -/
def jt (z : ℝ × ℝ) : ℂ := (D.joint z : ℂ)

/-- The step function along the ray at the base point. -/
def height (y : Point) : ℂ := (D.step ⟪y - D.base, D.dir⟫ : ℂ)

/-- The weight of the positions. -/
def weight (x : Fin (r + 3) → Point) : ℂ :=
  (D.height (x 0) - D.height (x (Fin.last (r + 2)))) * ∏ j, D.ap j (x j)

/-- The functions of the frequency at the dual frequency `τ`. -/
def test (τ l : ℝ) (j : Fin (r + 3)) : ℝ → ℂ :=
  timeTest (splitLaw D.jt D.lw (Fin.last (r + 2)) τ j) l

/-- Smoothness and compact supports of the data. -/
structure Admissible : Prop where
  /-- The gaps between are treated by images. -/
  images : ∀ j, (D.model j).ByImages
  /-- The apertures are smooth. -/
  aperture_smooth : ∀ j, ContDiff ℝ ∞ (D.aperture j)
  /-- The apertures have compact support. -/
  aperture_compact : ∀ j, HasCompactSupport (D.aperture j)
  /-- The laws are smooth. -/
  law_smooth : ∀ j, ContDiff ℝ ∞ (D.law j)
  /-- The laws have compact support. -/
  law_compact : ∀ j, HasCompactSupport (D.law j)
  /-- The joint law is smooth. -/
  joint_smooth : ContDiff ℝ ∞ D.joint
  /-- The joint law has compact support. -/
  joint_compact : HasCompactSupport D.joint
  /-- The step function is smooth. -/
  step_smooth : ContDiff ℝ ∞ D.step
  /-- The step function is bounded. -/
  step_bounded : ∃ H, ∀ t, |D.step t| ≤ H
  /-- The aperture of the second mark lies in the chamber of the second gap. -/
  chamber : ∀ y, D.aperture (0 : Fin (r + 2)).succ y ≠ 0 →
    D.place 0 y ∈ (D.model 0).images.chamber

variable {D}

/-- All gaps after the first are treated by images. -/
theorem Admissible.byImages (h : D.Admissible) (j : Fin (r + 2)) :
    (D.fullModel j.succ).ByImages := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [fullModel, Fin.cons_succ, Fin.snoc_last]
    trivial
  · simp only [fullModel, Fin.cons_succ, Fin.snoc_castSucc]
    exact h.images j

/-- The complex data are smooth with compact support. -/
theorem Admissible.complex (h : D.Admissible) :
    (∀ j, ContDiff ℝ ∞ (D.ap j) ∧ HasCompactSupport (D.ap j)) ∧
      (∀ j, ContDiff ℝ ∞ (D.lw j) ∧ HasCompactSupport (D.lw j)) ∧
        ContDiff ℝ ∞ D.jt ∧ HasCompactSupport D.jt ∧ ContDiff ℝ ∞ D.height := by
  have hc := Complex.ofRealCLM.contDiff (n := ∞)
  refine ⟨fun j => ⟨hc.comp (h.aperture_smooth j), (h.aperture_compact j).comp_left
    (g := Complex.ofReal) rfl⟩, fun j => ⟨hc.comp (h.law_smooth j), (h.law_compact j).comp_left
      (g := Complex.ofReal) rfl⟩, hc.comp h.joint_smooth, h.joint_compact.comp_left
        (g := Complex.ofReal) rfl, hc.comp (h.step_smooth.comp ?_)⟩
  exact (contDiff_id.sub contDiff_const).inner ℝ contDiff_const

/-- The height is bounded. -/
theorem Admissible.height_bounded (h : D.Admissible) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ y, ‖D.height y‖ ≤ H := by
  obtain ⟨H, hH⟩ := h.step_bounded
  refine ⟨H, (abs_nonneg _).trans (hH 0), fun y => ?_⟩
  rw [height, Complex.norm_real]
  exact hH _

/-- The factor of the superposition is continuous with compact support. -/
theorem Admissible.splitLaw_facts (h : D.Admissible) (τ : ℝ) (j : Fin (r + 3)) :
    Continuous (splitLaw D.jt D.lw (Fin.last (r + 2)) τ j) ∧
      HasCompactSupport (splitLaw D.jt D.lw (Fin.last (r + 2)) τ j) := by
  obtain ⟨_, hl, hg, hgc, _⟩ := h.complex
  refine ⟨(hl j).1.continuous.mul ?_, (hl j).2.mul_right⟩
  split_ifs
  · exact (continuous_lawTransform hg.continuous hgc).comp
      (continuous_id.prodMk continuous_const)
  · exact continuous_const

/-- The functions of the frequency are integrable, with decay in the dual frequency and
polynomial growth in the frequency. -/
theorem Admissible.exists_test_bound (h : D.Admissible) : ∃ A : ℝ, 0 ≤ A ∧ ∀ τ l : ℝ, 1 ≤ l →
    ∀ j : Fin (r + 2), Measurable (D.test τ l j.succ) ∧
      Integrable (fun a => D.test τ l j.succ ((D.modes j.succ).frequency a))
        (D.modes j.succ).measure ∧
          ∫ a, ‖D.test τ l j.succ ((D.modes j.succ).frequency a)‖ ∂(D.modes j.succ).measure ≤
            A * l ^ 6 * if j = Fin.last (r + 1) then (1 + τ ^ 2)⁻¹ else 1 := by
  obtain ⟨_, hl, hg, hgc, _⟩ := h.complex
  obtain ⟨A, hA, hb⟩ := exists_splitLaw_bound hg hgc (fun j => (hl j).1) (fun j => (hl j).2)
    (Fin.last (r + 2)) 0
  obtain ⟨C, hC, hT⟩ := exists_test_constant
  refine ⟨A * C, mul_nonneg hA hC, fun τ l hl1 j => ?_⟩
  obtain ⟨h1, h2⟩ := h.splitLaw_facts τ j.succ
  have hj : (j.succ = Fin.last (r + 2)) ↔ j = Fin.last (r + 1) := by
    rw [← Fin.succ_last, Fin.succ_inj]
  have ht : 0 < 1 + τ ^ 2 := by positivity
  have h3 : TestBound (splitLaw D.jt D.lw (Fin.last (r + 2)) τ j.succ)
      (A * if j = Fin.last (r + 1) then (1 + τ ^ 2)⁻¹ else 1) := by
    intro k q
    refine (hb τ k q j.succ).trans ?_
    simp only [hj]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA) (by positivity)
    split_ifs
    · exact inv_anti₀ ht (le_self_pow₀ (by nlinarith [sq_nonneg τ]) (by norm_num))
    · exact le_rfl
  obtain ⟨h4, h5⟩ := hT (h.byImages j) (D.fullPlace j.succ) h1 h2
    (mul_nonneg hA (by split_ifs <;> positivity)) h3 l hl1
  exact ⟨measurable_timeTest h1 h2 l, h4, h5.trans_eq (by ring)⟩

end ChainData

end HearingTetrahedra.Wave.RowEvaluation
