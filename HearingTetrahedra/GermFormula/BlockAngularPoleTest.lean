import HearingTetrahedra.GermFormula.BlockAngularGeometric
import HearingTetrahedra.GermFormula.BlockAngularPoleBound
import HearingTetrahedra.CrossMoment.OUProductBasis

/-! # The positive-hyperbolic-argument sine test

Integrate the convergent geometric series in the angular variable
first. This does not exchange the absolute values of infinitely
many pole summands with integration across hyperbolic argument zero.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real MeasureTheory Set
open CrossMoment.OUProductDensity
open CrossMoment.OUProductBasis

/-- The bracket of the two half-line Schläfli poles, before integration. -/
def angularPoleBracket (nu u v : ℝ) : ℝ :=
    sin (nu*(π+v))/(cosh (nu*u)-cos (nu*(π+v))) +
    sin (nu*(π-v))/(cosh (nu*u)-cos (nu*(π-v)))

/-- A single per-u mode test. This is an ordinary bounded angular
integration at u>0. -/
theorem angularPole_sine_test {th u : ℝ} (ht : 0<th) (hu : 0<u)
    (p : ℝ) (k : ℕ) :
    (∫ q, (angularPoleBracket (π/th) u (p-q) -
      angularPoleBracket (π/th) u (p+q)) * angularPart th k q ∂angle th) =
      4*th * exp (-(order th k)*u) * sin (π*order th k) *
        sin (order th k*p) := by
  let nu := π/th
  have hn : 0<nu := div_pos pi_pos ht
  let D := fun j : ℕ => (8:ℝ)*exp (-(order th j)*u)*
    sin (π*order th j)*sin (order th j*p)
  let f := fun j (q : ℝ) => D j * angularPart th j q * angularPart th k q
  have ord (j : ℕ) : order th j = ((j:ℝ)+1)*nu := by
    unfold order nu
    push_cast
    ring
  have hpart (j : ℕ) (q : ℝ) : angularPart th j q = sin (order th j*q) := by
    unfold angularPart order
    congr 1
    push_cast
    ring
  have pt (q : ℝ) : HasSum (fun j => f j q)
      ((angularPoleBracket nu u (p-q)-angularPoleBracket nu u (p+q))*
       angularPart th k q) := by
    have H := (((angularPolePairSeries hn hu (p-q)).sub
      (angularPolePairSeries hn hu (p+q))).mul_left (4:ℝ)).mul_right (angularPart th k q)
    have hv :
        4*(angularPoleBracket nu u (p-q)/4-angularPoleBracket nu u (p+q)/4) *
          angularPart th k q =
        (angularPoleBracket nu u (p-q)-angularPoleBracket nu u (p+q))*
          angularPart th k q := by ring
    change HasSum _ (4*(angularPoleBracket nu u (p-q)/4-
      angularPoleBracket nu u (p+q)/4)*angularPart th k q) at H
    rw [hv] at H
    apply H.congr_fun
    intro j
    dsimp only [f,D]
    rw [hpart j q,ord]
    rw [show ((j:ℝ)+1)*nu*(p-q)=((j:ℝ)+1)*nu*p-((j:ℝ)+1)*nu*q by ring,
        show ((j:ℝ)+1)*nu*(p+q)=((j:ℝ)+1)*nu*p+((j:ℝ)+1)*nu*q by ring,
        cos_sub,cos_add]
    ring_nf
  let : IsFiniteMeasure (angle th) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hbound (j : ℕ) (q : ℝ) : ‖f j q‖ ≤ 8*exp (-(order th j)*u) := by
    have h1 : ∀ x y : ℝ, |x|≤1 → |y|≤1 → |x*y|≤1 := fun x y hx hy => by
      rw [abs_mul]
      exact mul_le_one₀ hx (abs_nonneg _) hy
    dsimp [f,D,angularPart]
    rw [show ∀ E a b c d : ℝ, 8*E*a*b*c*d = (8*E)*(a*b*c*d) from fun _ _ _ _ _ => by ring,
      abs_mul,abs_of_pos (by positivity : 0 < 8*exp (-order th j * u))]
    exact mul_le_of_le_one_right (by positivity)
      (h1 _ _ (h1 _ _ (h1 _ _ (abs_sin_le_one _) (abs_sin_le_one _)) (abs_sin_le_one _))
        (abs_sin_le_one _))
  have hi (j : ℕ) : Integrable (f j) (angle th) :=
    (integrable_const (8*exp (-(order th j)*u))).mono'
      (by dsimp [f,D,angularPart]; fun_prop) (Filter.Eventually.of_forall (hbound j))
  have hex (j : ℕ) : exp (-(order th j)*u) = exp (-nu*u)*(exp (-nu*u))^j := by
    rw [ord,← exp_nat_mul,← exp_add]
    congr 1
    ring
  have hs : Summable (fun j : ℕ => ∫ q, ‖f j q‖ ∂angle th) := by
    have hq : exp (-nu*u)<1 := exp_lt_one_iff.mpr (by nlinarith)
    have H := (summable_geometric_of_lt_one (exp_pos (-nu*u)).le hq).mul_left
      (8*exp (-nu*u)*((angle th) univ).toReal)
    apply Summable.of_nonneg_of_le
      (fun j => integral_nonneg fun _ => norm_nonneg _) _ H
    intro j
    calc
      _ ≤ ∫ q, 8*exp (-(order th j)*u) ∂angle th :=
        integral_mono (hi j).norm (integrable_const _) (hbound j)
      _ = _ := by rw [integral_const,smul_eq_mul,hex,measureReal_def]; ring
  have H := hasSum_integral_of_summable_integral_norm (μ:=angle th) hi hs
  have hsum : HasSum (fun j => ∫ q, f j q ∂angle th)
      (∫ q, (angularPoleBracket nu u (p-q)-angularPoleBracket nu u (p+q))*
        angularPart th k q ∂angle th) := by
    have e : (∫ q, (angularPoleBracket nu u (p-q)-angularPoleBracket nu u (p+q))*
        angularPart th k q ∂angle th) = ∫ q, ∑' j, f j q ∂angle th :=
      integral_congr_ae (Filter.Eventually.of_forall fun q => (pt q).tsum_eq.symm)
    rw [e]
    exact H
  have each (j : ℕ) : (∫ q, f j q ∂angle th) =
      if j=k then D k*(th/2) else 0 := by
    dsimp only [f]
    simp_rw [mul_assoc]
    rw [integral_const_mul,angular_pair ht]
    by_cases hj : j=k <;> simp [hj]
  have hh : HasSum (fun j : ℕ => if j=k then D k*(th/2) else 0) (D k*(th/2)) :=
    hasSum_ite_eq _ _
  have he := (hsum.congr_fun (fun j => (each j).symm)).unique hh
  change _ = D k*(th/2) at he
  rw [he]
  unfold D
  ring

end HearingTetrahedra.GermFormula.BlockAmplitude
