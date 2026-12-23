import HearingTetrahedra.Wave.RowEvaluation.RetracedDensity
import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements

/-!
# The signed matched section of a planar row

The angular integral here is the output of transverse matching of the one
active wedge on the twice-reflected planar chain. The two reflected signs
and the half normal weight are kept in the directed section definition;
reversal gives a second directed section.
-/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff Topology
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The section after transverse frequency matching, with the section
Jacobian and the trace normalization outside the angular integral. The
spherical/flux contribution is represented by the positive axial parameter
`s`; `w` records physical image signs and orientation weights. -/
def matchedAngularSection (K : Key) (s slope H w L : ℝ)
    (χ : ℝ → ℝ) (k : ℝ) : ℂ :=
  Complex.I * L * w / (4 * Real.pi * s) *
    ∫ φ : ℝ, wave k (L * Real.cos φ) *
      ((Real.cos φ * χ φ * (K.wedge (slope * Real.tan φ) - H) : ℝ) : ℂ)

/-- With no transverse offset the two running summands coincide by evenness. -/
theorem term_sq_of_zero_offset {r : Row} (h₀ : r.key.c₀ = 0) (t : ℝ) :
    r.term waveVaryingFn waveOneFn (t ^ 2) =
      r.coeff * (r.key.wedge (r.key.c₁ * t) - r.fixed.value) := by
  have hV : waveVaryingFn r.key (t ^ 2) = r.key.wedge (r.key.c₁ * t) := by
    simp only [waveVaryingFn,h₀,Real.sqrt_sq_eq_abs,zero_add,zero_sub,wedge_neg]
    rcases abs_choice t with ht | ht
    · rw [ht]
      ring
    · rw [ht,mul_neg,wedge_neg]
      ring
  simp only [Row.term,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,waveOneFn,mul_one,hV]

/-- An exact circle read once the physical section term is identified.
This theorem does not identify a tested physical trace with its section. -/
theorem rowCircle_eq_matchedAngularSection {r : Row} {s slope H w : ℝ}
    (hterm : ∀ t : ℝ, r.term waveVaryingFn waveOneFn (t^2) =
      (w/s) * (r.key.wedge (slope*t) - H))
    (χ : ℝ → ℝ) (L k : ℝ) :
    rowCircle χ L r k = matchedAngularSection r.key s slope H w L χ k := by
  unfold rowCircle matchedAngularSection
  have he :
      (∫ φ : ℝ, Complex.exp
          (Complex.I * ((k*L*Real.cos φ : ℝ) : ℂ)) *
          ((Real.cos φ * χ φ * r.term waveVaryingFn waveOneFn (Real.tan φ^2) : ℝ) : ℂ)) =
        ((w/s : ℝ) : ℂ) * ∫ φ : ℝ, wave k (L * Real.cos φ) *
          ((Real.cos φ * χ φ * (r.key.wedge (slope * Real.tan φ)-H) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ (fun φ => ?_)
    dsimp only
    rw [hterm]
    unfold wave
    rw [show k*L*Real.cos φ = k*(L*Real.cos φ) by ring]
    push_cast
    ring
  rw [he]
  push_cast
  ring

/-- The planar classification yields unit skew and source weight one. The
two-mirror chain is a separate geometric input, not constructed from
this numerical classification. -/
theorem planar_section_key {r : Row} (hp : PlanarRow r) :
    r.key.skew = 1 ∧ r.owner.amplitude = 1 ∧ r.fixed.value = r.key.wedge 0 := by
  have hsk : r.key.skew = 1 := by
    have hh := r.shape
    cases ho : r.owner <;> simp only [ho] at hh
    · exact (hp.2.1 ho).elim
    · exact hh.2.1
    · exact (ne_of_lt hp.1 hh.1).elim
    · exact hh.2.1
    · exact hh.2.1
    · exact (ne_of_lt hp.1 hh.1).elim
    · exact (ne_of_lt hp.1 hh.1).elim
  have ha : r.owner.amplitude = 1 := by
    cases ho : r.owner
    case c3 => exact (hp.2.1 ho).elim
    all_goals norm_num [ho,Slot.amplitude]
  have hf : r.fixed.value = r.key.wedge 0 := by
    have hh := hp.2.2
    cases h : r.fixed with
    | regular φ hφ hden =>
      simp only [h,Frozen.isZeroAngle] at hh
      simp only [Frozen.value,hh,Real.tan_zero]
    | pole φ hφ hden => simp [h,Frozen.isZeroAngle] at hh
  exact ⟨hsk,ha,hf⟩

/-- One directed planar contribution: the two right bottom-face reflection
signs are negative, and the retained odd chain has half normal weight.
The parameter `χ` is the cutoff induced on the matched directions by
the aperture. -/
def planarDirectedSection (r : Row) (L : ℝ) (χ : ℝ → ℝ) (k : ℝ) : ℂ :=
  matchedAngularSection r.key r.key.Q (1/r.key.Q) (r.key.wedge 0)
    ((-1) * (-1) * (1/2)) L χ k

/-- Both orientations of the same planar hull, with identical central
cutoff. Each integral already includes both signs of the signed normal. -/
def planarSection (r : Row) (L : ℝ) (χ : ℝ → ℝ) (k : ℝ) : ℂ :=
  planarDirectedSection r L χ k + planarDirectedSection r L χ k

/-- Exact planar section read, including the half normal weight for each
direction. It is used for a planar chain that is reflected twice. -/
theorem planarSection_eq_rowCircle {r : Row} (hp : PlanarRow r)
    (L : ℝ) (χ : ℝ → ℝ) (k : ℝ) : planarSection r L χ k = rowCircle χ L r k := by
  obtain ⟨hsk,ha,hf⟩ := planar_section_key hp
  have h₀ : r.key.c₀ = 0 := by simp [Key.c₀,hsk]
  have h₁ : r.key.c₁ = 1 / r.key.Q := by simp [Key.c₁,hsk]
  have hc : r.coeff = 1 / r.key.Q := by simp [Row.coeff,ha,hsk]
  have hterm (t : ℝ) := term_sq_of_zero_offset h₀ t
  simp only [h₁,hf,hc] at hterm
  rw [rowCircle_eq_matchedAngularSection hterm]
  unfold planarSection planarDirectedSection matchedAngularSection
  push_cast
  ring

end HearingTetrahedra.Wave.RowEvaluation
