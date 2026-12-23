import HearingTetrahedra.GermFormula.BlockAngularPoleTest
import HearingTetrahedra.GermFormula.BlockAngularEquation

/-! # Fubini for the Schläfli angular tests

The integrated signed-pole bound supplies absolute double
integrability directly. The per-u geometric sum is integrated in the
angle before u tends to zero.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real MeasureTheory Set
open CrossMoment.OUProductDensity

/-- Integrated half-line Schläfli bracket. -/
def angularSchlafliJ (nu z v : ℝ) : ℝ :=
  ∫ u in Ioi (0:ℝ), exp (-z*cosh u)*angularPoleBracket nu u v

private theorem pole_bracket_eq (nu z u v : ℝ) :
    exp (-z*cosh u)*angularPoleBracket nu u v =
      angularSignedPole nu z (nu*(π+v)) u +
      angularSignedPole nu z (nu*(π-v)) u := by
  unfold angularPoleBracket angularSignedPole
  ring

private theorem half_pole_bound {nu z : ℝ} (hn : 0<nu) (hz : 0≤z) (a : ℝ) :
    IntegrableOn (angularSignedPole nu z a) (Ioi (0:ℝ)) ∧
    (∫ u in Ioi (0:ℝ), ‖angularSignedPole nu z a u‖) ≤ 2*π*exp (-z)/nu := by
  obtain ⟨h,H⟩ := angularSignedPole_bound hn hz a
  exact ⟨h.integrableOn,
    (setIntegral_le_integral h.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans H⟩

/-- Absolute integrability on the angle/hyperbolic product, uniformly
as any of the four phases approaches an optical value. -/
theorem schlafli_sine_integrable {th z : ℝ} (ht : 0<th) (hz : 0≤z)
    (p : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ×ℝ => exp (-z*cosh x.2)*
      (angularPoleBracket (π/th) x.2 (p-x.1)-
       angularPoleBracket (π/th) x.2 (p+x.1))*angularPart th k x.1)
      ((angle th).prod ((volume : Measure ℝ).restrict (Ioi 0))) := by
  let nu := π/th
  let mu := (volume : Measure ℝ).restrict (Ioi 0)
  let M := 2*π*exp (-z)/nu
  have hn : 0<nu := div_pos pi_pos ht
  let P := fun a u => angularSignedPole nu z a u
  let a₁ := fun q : ℝ => nu*(π+(p-q))
  let a₂ := fun q : ℝ => nu*(π-(p-q))
  let a₃ := fun q : ℝ => nu*(π+(p+q))
  let a₄ := fun q : ℝ => nu*(π-(p+q))
  let F := fun x : ℝ×ℝ =>
    (P (a₁ x.1) x.2+P (a₂ x.1) x.2-(P (a₃ x.1) x.2+P (a₄ x.1) x.2))*
      angularPart th k x.1
  have hf : Measurable F := by
    dsimp [F,P,a₁,a₂,a₃,a₄,angularSignedPole,angularPart]
    fun_prop
  let : IsFiniteMeasure (angle th) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hsect (q : ℝ) : Integrable (fun u => F (q,u)) mu := by
    exact ((((half_pole_bound hn hz (a₁ q)).1.add
      (half_pole_bound hn hz (a₂ q)).1).sub
      ((half_pole_bound hn hz (a₃ q)).1.add
      (half_pole_bound hn hz (a₄ q)).1)).mul_const (angularPart th k q))
  have hB (q : ℝ) : (∫ u, ‖F (q,u)‖ ∂mu) ≤ 4*M := by
    let G := fun u => ‖P (a₁ q) u‖+‖P (a₂ q) u‖+
                          (‖P (a₃ q) u‖+‖P (a₄ q) u‖)
    have hG : Integrable G mu := (((half_pole_bound hn hz (a₁ q)).1.norm.add
      (half_pole_bound hn hz (a₂ q)).1.norm).add
      ((half_pole_bound hn hz (a₃ q)).1.norm.add
      (half_pole_bound hn hz (a₄ q)).1.norm))
    calc
      _ ≤ ∫ u, G u ∂mu := by
        apply integral_mono (hsect q).norm hG
        intro u
        dsimp only [F,G]
        rw [norm_mul]
        calc
          _ ≤ ‖P (a₁ q) u+P (a₂ q) u-(P (a₃ q) u+P (a₄ q) u)‖ :=
            mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)
          _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ _ := by
        have i1 : Integrable (fun u => ‖P (a₁ q) u‖) mu := (half_pole_bound hn hz (a₁ q)).1.norm
        have i2 : Integrable (fun u => ‖P (a₂ q) u‖) mu := (half_pole_bound hn hz (a₂ q)).1.norm
        have i3 : Integrable (fun u => ‖P (a₃ q) u‖) mu := (half_pole_bound hn hz (a₃ q)).1.norm
        have i4 : Integrable (fun u => ‖P (a₄ q) u‖) mu := (half_pole_bound hn hz (a₄ q)).1.norm
        have i12 : Integrable (fun u => ‖P (a₁ q) u‖+‖P (a₂ q) u‖) mu := i1.add i2
        have i34 : Integrable (fun u => ‖P (a₃ q) u‖+‖P (a₄ q) u‖) mu := i3.add i4
        change (∫ u, (‖P (a₁ q) u‖+‖P (a₂ q) u‖)+(‖P (a₃ q) u‖+‖P (a₄ q) u‖) ∂mu) ≤ 4*M
        rw [integral_add i12 i34,integral_add i1 i2,integral_add i3 i4]
        linarith [(half_pole_bound hn hz (a₁ q)).2,(half_pole_bound hn hz (a₂ q)).2,
          (half_pole_bound hn hz (a₃ q)).2,(half_pole_bound hn hz (a₄ q)).2]
  have H : Integrable F ((angle th).prod mu) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall hsect,?_⟩
    apply (integrable_const (4*M)).mono'
      (hf.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    filter_upwards with q
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hB q
  apply H.congr
  filter_upwards with x
  dsimp [F,P,a₁,a₂,a₃,a₄]
  rw [← pole_bracket_eq,← pole_bracket_eq]
  ring

/-- Exact integrated hyperbolic contribution to the sine-mode
test. The factor four is for half-line J and is not a further image
multiplicity. -/
theorem schlafliJ_sine_test {th z : ℝ} (ht : 0<th) (hz : 0≤z)
    (p : ℝ) (k : ℕ) :
    (∫ q, (angularSchlafliJ (π/th) z (p-q)-
       angularSchlafliJ (π/th) z (p+q))*angularPart th k q ∂angle th) =
      4*th*sin (π*order th k)*sin (order th k*p)*
      (∫ u in Ioi (0:ℝ), exp (-(z*cosh u+order th k*u))) := by
  let nu := π/th
  have hn : 0<nu := div_pos pi_pos ht
  let mu := (volume : Measure ℝ).restrict (Ioi 0)
  have hJ (v:ℝ) : IntegrableOn (fun u => exp (-z*cosh u)*angularPoleBracket nu u v)
      (Ioi (0:ℝ)) := by
    apply ((half_pole_bound hn hz (nu*(π+v))).1.add
      (half_pole_bound hn hz (nu*(π-v))).1).congr
    exact Filter.Eventually.of_forall fun u => (pole_bracket_eq nu z u v).symm
  let G := fun q u : ℝ => exp (-z*cosh u)*
    (angularPoleBracket nu u (p-q)-angularPoleBracket nu u (p+q))*angularPart th k q
  have hg : Integrable (Function.uncurry G) ((angle th).prod mu) :=
    schlafli_sine_integrable ht hz p k
  have he (q : ℝ) : (angularSchlafliJ nu z (p-q)-angularSchlafliJ nu z (p+q))*
      angularPart th k q = ∫ u, G q u ∂mu := by
    unfold angularSchlafliJ G mu
    rw [← integral_sub (hJ _) (hJ _),← integral_mul_const]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => by ring
  simp_rw [show π/th=nu from rfl,he]
  rw [integral_integral_swap hg]
  have ee : (∫ u, ∫ q, G q u ∂angle th ∂mu) =
      ∫ u, (4*th*sin (π*order th k)*sin (order th k*p))*
        exp (-(z*cosh u+order th k*u)) ∂mu := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioi (a:=0))] with u hu
    unfold G
    simp_rw [mul_assoc]
    rw [integral_const_mul,angularPole_sine_test ht hu p k,
      show -(z*cosh u+order th k*u) = -z*cosh u + -order th k*u by ring,exp_add]
    ring
  rw [ee,integral_const_mul]

end HearingTetrahedra.GermFormula.BlockAmplitude
