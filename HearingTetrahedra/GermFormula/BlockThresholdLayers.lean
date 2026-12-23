import HearingTetrahedra.GermFormula.BlockThresholdArea
import HearingTetrahedra.GermFormula.BlockLogTailLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-!
# Exponentially weighted threshold strips

Both the measure-zero endpoint qualification and the Jacobian are
pathwise. The two record heights need not be independent.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open MeasureTheory Filter Set Real
open scoped ENNReal InnerProductSpace

private theorem pexp_inj {x y : ℝ} (h : positiveExp x = positiveExp y) : x=y := by
  have hh := congrArg ENNReal.toReal h
  exact Real.exp_injective (by simpa [positiveExp,Real.exp_nonneg] using hh)

private theorem pexp_le {x y : ℝ} : positiveExp x ≤ positiveExp y ↔ x ≤ y := by
  unfold positiveExp
  rw [ENNReal.ofReal_le_ofReal_iff (exp_nonneg _),Real.exp_le_exp]

private theorem pexp_meas (lam : ℝ) : Measurable (fun z : ℝ => positiveExp (lam*z)) := by
  unfold positiveExp
  fun_prop

/-- A fixed extended exponential record cuts out a null boundary in
the scalar threshold line, including record values zero and infinity. -/
theorem scalar_level_null {lam : ℝ} (hl : 0 < lam) (m : ℝ≥0∞) :
    ∀ᵐ x : ℝ ∂volume, positiveExp (lam*x) ≠ m := by
  by_cases h : ∃ t : ℝ, positiveExp (lam*t)=m
  · obtain ⟨t,ht⟩ := h
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x≠t by
      rw [ae_iff]; simp] with x hx he
    exact hx (mul_left_cancel₀ hl.ne' (pexp_inj (he.trans ht.symm)))
  · exact ae_of_all _ fun x hx => h ⟨x,hx⟩

/-- For each fixed path its three projected record boundaries have zero
Lebesgue area. The same area estimate applies before averaging paths. -/
theorem planar_levels_null (D : PlanarBlock) (m u v : ℝ≥0∞) :
    ∀ᵐ z : BlockPlane ∂volume,
      positiveExp (D.lam*⟪D.a,z⟫_ℝ) ≠ m ∧ positiveExp (D.lam*⟪D.a,z⟫_ℝ) ≠ u ∧
      positiveExp (D.lam*⟪D.b,z⟫_ℝ) ≠ v := by
  let P := fun z : ℝ × ℝ => positiveExp (D.lam*z.1) ≠ m ∧
    positiveExp (D.lam*z.1) ≠ u ∧ positiveExp (D.lam*z.2) ≠ v
  have ha (a : ℝ≥0∞) : ∀ᵐ z : ℝ × ℝ ∂volume, positiveExp (D.lam*z.1) ≠ a :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume:Measure ℝ)) (ν:=volume)).ae
      (scalar_level_null D.lam_pos a)
  have hb : ∀ᵐ z : ℝ × ℝ ∂volume, positiveExp (D.lam*z.2) ≠ v :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume:Measure ℝ)) (ν:=volume)).ae
      (scalar_level_null D.lam_pos _)
  have hp : ∀ᵐ z : ℝ × ℝ ∂volume, P z := (ha m).and ((ha u).and hb)
  have hP : MeasurableSet {z | P z} := by
    have m1 : Measurable (fun z : ℝ × ℝ => positiveExp (D.lam*z.1)) :=
      (pexp_meas D.lam).comp measurable_fst
    have m2 : Measurable (fun z : ℝ × ℝ => positiveExp (D.lam*z.2)) :=
      (pexp_meas D.lam).comp measurable_snd
    exact (measurableSet_eq_fun m1 measurable_const).compl.inter
      ((measurableSet_eq_fun m1 measurable_const).compl.inter
      (measurableSet_eq_fun m2 measurable_const).compl)
  let T := fun z : BlockPlane => (⟪D.a,z⟫_ℝ,⟪D.b,z⟫_ℝ)
  have ht : Measurable T := by dsimp [T]; fun_prop
  have ht' : ∀ᵐ z ∂(volume.map T), P z := by
    rw [show volume.map T = _ from map_joint_thresholds D]
    rw [ae_iff] at hp ⊢
    simp [Measure.smul_apply,hp]
  exact (ae_map_iff ht.aemeasurable hP).mp ht'

def belowWeight (lam : ℝ) (u : ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  if positiveExp (lam*x) ≤ u then positiveExp (lam*x) else 0

def stripWeight (lam : ℝ) (m u : ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  if m < positiveExp (lam*x) ∧ positiveExp (lam*x) ≤ u then positiveExp (lam*x) else 0

theorem measurable_belowWeight (lam : ℝ) (a : ℝ≥0∞) : Measurable (belowWeight lam a) :=
  (pexp_meas lam).ite (measurableSet_le (pexp_meas lam) measurable_const) measurable_const

theorem measurable_stripWeight (lam : ℝ) (m a : ℝ≥0∞) : Measurable (stripWeight lam m a) :=
  (pexp_meas lam).ite ((measurableSet_lt measurable_const (pexp_meas lam)).inter
      (measurableSet_le (pexp_meas lam) measurable_const)) measurable_const

/-- Closed upper endpoint is allowed; an unattained supremum only
changes one scalar threshold of measure zero. -/
theorem lintegral_belowWeight {lam : ℝ} (hl : 0 < lam) {u : ℝ≥0∞} (hu : u ≠ ⊤) :
    (∫⁻ x : ℝ, belowWeight lam u x) = ENNReal.ofReal lam⁻¹ * u := by
  by_cases h0 : u=0
  · subst u
    simp [belowWeight,positiveExp,not_le.mpr (Real.exp_pos _)]
  have hpos := ENNReal.toReal_pos h0 hu
  let y := Real.log u.toReal / lam
  have heq : Real.exp (lam*y)=u.toReal := by
    rw [show lam*y=Real.log u.toReal by dsimp [y]; field_simp,Real.exp_log hpos]
  have hun : positiveExp (lam*y)=u := by rw [positiveExp,heq,ENNReal.ofReal_toReal hu]
  have hfun : belowWeight lam u = (Iic y).indicator (fun x => positiveExp (lam*x)) := by
    funext x
    have e : positiveExp (lam*x) ≤ u ↔ x ∈ Iic y := by
      rw [← hun,pexp_le,mul_le_mul_iff_right₀ hl]
      rfl
    simp only [belowWeight,indicator_apply,e]
  rw [hfun,lintegral_indicator measurableSet_Iic]
  unfold positiveExp
  rw [threshold_halfline hl,heq]
  rw [div_eq_mul_inv,ENNReal.ofReal_mul hpos.le,ENNReal.ofReal_toReal hu,mul_comm]

theorem lintegral_stripWeight {lam : ℝ} (hl : 0 < lam) (m : ℝ≥0∞)
    {u : ℝ≥0∞} (hu : u ≠ ⊤) :
    (∫⁻ x : ℝ, stripWeight lam m u x) = ENNReal.ofReal lam⁻¹ * (u-m) := by
  classical
  by_cases hmu : m ≤ u
  · have hm := ne_top_of_le_ne_top hu hmu
    have hle (x : ℝ) : belowWeight lam m x ≤ belowWeight lam u x := by
      unfold belowWeight
      split_ifs with h1 h2 h2
      exacts [le_rfl, absurd (h1.trans hmu) h2, bot_le, le_rfl]
    have hs (x : ℝ) : stripWeight lam m u x = belowWeight lam u x-belowWeight lam m x := by
      simp only [stripWeight,belowWeight]
      split_ifs <;> simp_all; order
    simp_rw [hs]
    rw [lintegral_sub (measurable_belowWeight _ _) (by
        rw [lintegral_belowWeight hl hm]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm)
        (ae_of_all _ hle),lintegral_belowWeight hl hu,lintegral_belowWeight hl hm,
        ENNReal.mul_sub (fun _ _ => ENNReal.ofReal_ne_top)]
  · have hu' := le_of_not_ge hmu
    have hz (x : ℝ) : stripWeight lam m u x = 0 := by
      unfold stripWeight
      rw [if_neg (fun h => (not_lt_of_ge (h.2.trans hu')) h.1)]
    simp [hz,tsub_eq_zero_of_le hu']

/-- An explicit record-gain rectangle in a fixed physical plane.
The Jacobian is reciprocal Gram area, and each coordinate contributes
exactly one factor lam inverse. -/
theorem planar_record_strip (D : PlanarBlock) (m : ℝ≥0∞) {u v : ℝ≥0∞}
    (hu : u ≠ ⊤) (hv : v ≠ ⊤) :
    (∫⁻ z : BlockPlane, stripWeight D.lam m u ⟪D.a,z⟫_ℝ *
        belowWeight D.lam v ⟪D.b,z⟫_ℝ) =
      ENNReal.ofReal D.area⁻¹ * (ENNReal.ofReal D.lam⁻¹ * (u-m) *
        (ENNReal.ofReal D.lam⁻¹*v)) := by
  rw [joint_threshold_integral D (measurable_stripWeight _ _ _) (measurable_belowWeight _ _),
    lintegral_stripWeight D.lam_pos _ hu,lintegral_belowWeight D.lam_pos hv]

end HearingTetrahedra.GermFormula.BlockAmplitude
