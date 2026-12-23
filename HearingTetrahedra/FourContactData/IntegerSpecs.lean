import HearingTetrahedra.FourContactData.InsertionCoefficient

/-!
# The first integer coefficient of each type

The dihedral and bisector angles of an insertion satisfy a strict inequality, and therefore the
first integer coefficient of the types `triangle false` and `single false` is positive. For the
other seven types it is zero, because the local cones are glued to full lines or full planes; this
is the statement `ZeroIntegerGermFormula`.
-/

noncomputable section

namespace HearingTetrahedra.FourContactData

open Filter HeatPairs Real Set TetraGram CumulativeOrders ContactTypes InnerProductGeometry
open scoped Topology

/-- The dihedral and bisector angles of an insertion satisfy the strict
optical inequality. -/
theorem insertionTerm_optical {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (h : InsertionGeometry v σ) (weight : ℝ) :
    let t := insertionTerm v weight σ
    let a := angle (steps v (σ 2)) (steps v (σ 2) + steps v (σ 3))
    cos (2 * t.opening * (π / 2 - a)) < cos (π * t.opening) := by
  let t := insertionTerm v weight σ
  let ν := t.opening
  let a := angle (steps v (σ 2)) (steps v (σ 2) + steps v (σ 3))
  have hνdef : ν = π / dihedral v (σ 2) (σ 3) := rfl
  have hθ := dihedral_mem_Ioo v hv (σ 2) (σ 3) (σ.injective.ne (by decide))
  have hν₁ : 1 < ν := by
    rw [hνdef, one_lt_div hθ.1]
    exact hθ.2
  have hν₂ : ν < 2 := by
    rw [hνdef, div_lt_iff₀ hθ.1]
    linarith [h.dihedral_gt hv]
  have hν₀ : 0 < ν := zero_lt_one.trans hν₁
  have hνθ : ν * dihedral v (σ 2) (σ 3) = π := by
    rw [hνdef]
    exact div_mul_cancel₀ _ hθ.1.ne'
  have ha := merged_inclinations hv σ
  have ha0 : 0 < a := ha.1
  have hb0 : 0 < angle (steps v (σ 3)) (steps v (σ 2) + steps v (σ 3)) := ha.2.1
  have hsum : a + angle (steps v (σ 3)) (steps v (σ 2) + steps v (σ 3)) =
      π - dihedral v (σ 2) (σ 3) := ha.2.2.1
  have haLt : a < π - dihedral v (σ 2) (σ 3) := by linarith
  apply optical_cosine_lt hν₂
  · have hlt := mul_lt_mul_of_pos_left haLt hν₀
    nlinarith
  · have hpos := mul_pos hν₀ ha0
    nlinarith

/-- The angular bracket of every physical insertion summand is strictly
positive. -/
theorem insertionTerm_bracket_pos {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (h : InsertionGeometry v σ) {weight : ℝ} (hw : 0 < weight) :
    let t := insertionTerm v weight σ
    0 < t.value - (t.opening * cot (π * (t.opening - 1)) + t.offset) / 2 := by
  let t := insertionTerm v weight σ
  let ν := t.opening
  let a := angle (steps v (σ 2)) (steps v (σ 2) + steps v (σ 3))
  let φ := π / 2 - a
  have hc := (h.values hv hw).centered
  have hν₀ : 0 < ν := by linarith [hc.opening_gt]
  have hopt : cos (2 * ν * φ) < cos (π * ν) := insertionTerm_optical hv h weight
  refine angular_bracket_pos hc.opening_gt hc.opening_lt rfl ?_ ?_ hopt
  · change t.offset = cot (π * (ν - 1) / ν)
    have he : π * (ν - 1) / ν = π - π / ν := by
      field_simp [hν₀.ne']
    rw [he]
    change -cot (dihedral v (σ 2) (σ 3)) = cot (π - π / ν)
    have hνdef : ν = π / dihedral v (σ 2) (σ 3) := rfl
    rw [hνdef, div_div_cancel₀ Real.pi_ne_zero]
    simp [cot_eq_cos_div_sin]
    ring
  · have hsin : sin (π * (ν - 1)) = -sin (π * ν) := by
      rw [show π * (ν - 1) = π * ν - π by ring, Real.sin_sub_pi]
    have hcos : cos (π * (ν - 1)) = -cos (π * ν) := by
      rw [show π * (ν - 1) = π * ν - π by ring, Real.cos_sub_pi]
    change t.value = ν * sin (π * (ν - 1)) /
      (-cos (π * (ν - 1)) - cos (2 * ν * φ))
    rw [hsin, hcos]
    simp only [neg_neg]
    change ν * sin (π * ν) / (cos (2 * ν * φ) - cos (π * ν)) = _
    rw [show cos (π * ν) - cos (2 * ν * φ) = -(cos (2 * ν * φ) - cos (π * ν)) by ring]
    simp only [mul_neg, neg_div, div_neg, neg_neg]

/-- The first integer coefficient of the type `triangle false` is positive. -/
theorem singleInsertion_integerCoefficientSpec {v : Face → Point} {c : ℕ → ℝ}
    (hv : AffineIndependent ℝ v) (h : SingleInsertionGerm v c) :
    Rigidity.IntegerCoefficientSpec (.triangle false) (c 1) := by
  obtain ⟨σ, hσ, hg⟩ := h
  have hgeom := insertionGeometry_of_singleInsertion hv hσ
  have hc := (hgeom.values hv (by norm_num : (0 : ℝ) < 1)).centered
  have hc1 := integerPowerGerm_coefficient_eq_of_tendsto hg (tendsto_insertionProfile hc)
  change 0 < c 1
  rw [hc1]
  exact mul_pos hc.scale_pos (insertionTerm_bracket_pos hv hgeom (by norm_num))

/-- The first integer coefficient of the type `single false` is positive. -/
theorem acuteSingleton_integerCoefficientSpec {v : Face → Point} {c : ℕ → ℝ}
    (hv : AffineIndependent ℝ v) (h : AcuteSingletonGerm v c) :
    Rigidity.IntegerCoefficientSpec (.single false) (c 1) := by
  obtain ⟨σ, hσ, hg⟩ := h
  obtain ⟨h0, h1⟩ := insertionGeometry_of_acuteSingleton hv hσ
  have hc0 := (h0.values hv (by norm_num : (0 : ℝ) < 1 / 2)).centered
  have hc1 := (h1.values hv (by norm_num : (0 : ℝ) < 1 / 2)).centered
  have hlim := (tendsto_insertionProfile hc0).add (tendsto_insertionProfile hc1)
  have hcoef := integerPowerGerm_coefficient_eq_of_tendsto hg hlim
  change 0 < c 1
  rw [hcoef]
  exact add_pos (mul_pos hc0.scale_pos (insertionTerm_bracket_pos hv h0 (by norm_num)))
    (mul_pos hc1.scale_pos (insertionTerm_bracket_pos hv h1 (by norm_num)))

/-- For the types `interior _`, `triangle true`, `pair _` and `single true` the first integer
coefficient after the leading one is zero. -/
def ZeroIntegerGermFormula : Prop :=
  ∀ (v : Face → Point) (l : SupportLabel) (c : ℕ → ℝ), Rigidity.ZeroIntegerType l →
    AffineIndependent ℝ v → l.Holds v → Rigidity.CompleteGermReading v c → c 1 = 0

/-- The two insertion formulas and the vanishing for the other seven types give the sign of the
first integer coefficient for every type. -/
theorem integerCoefficientSpec_of_formulas
    (hT : SingleInsertionGermFormula) (hC : AcuteSingletonGermFormula)
    (hZ : ZeroIntegerGermFormula) {v : Face → Point} {l : SupportLabel} {c : ℕ → ℝ}
    (hv : AffineIndependent ℝ v) (hl : l.Holds v) (hc : Rigidity.CompleteGermReading v c) :
    Rigidity.IntegerCoefficientSpec l (c 1) := by
  cases l with
  | interior k =>
      change c 1 = 0
      exact hZ v (.interior k) c trivial hv hl hc
  | triangle b =>
      cases b
      · exact singleInsertion_integerCoefficientSpec hv (hT v c hv hl hc)
      · change c 1 = 0
        exact hZ v (.triangle true) c trivial hv hl hc
  | pair b =>
      change c 1 = 0
      exact hZ v (.pair b) c trivial hv hl hc
  | single b =>
      cases b
      · exact acuteSingleton_integerCoefficientSpec hv (hC v c hv hl hc)
      · change c 1 = 0
        exact hZ v (.single true) c trivial hv hl hc

end HearingTetrahedra.FourContactData
