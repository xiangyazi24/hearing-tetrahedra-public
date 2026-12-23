import HearingTetrahedra.BridgeReading.CrossMoment
import HearingTetrahedra.CrossMoment.BridgeInnovations
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Tactic

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped NNReal RealInnerProductSpace Topology
namespace HearingTetrahedra.CrossMoment.BridgeReadingTransport
open BridgeLaw
abbrev E := HearingTetrahedra.BridgeLaw.Plane
abbrev Ω₀ := BridgeSpace E
abbrev P₀ := bridgeProb E

/-- Coordinate Brownian pre-motion on the very probability space that defines the reading. -/
def raw (a : E) (t : ℝ≥0) (ω : Ω₀) : ℝ := (Real.sqrt 2)⁻¹ * ⟪motion (t:ℝ) ω,a⟫
def key (a : E) (t : ℝ≥0) := (Real.sqrt 2)⁻¹ • increment (t:ℝ) 0 a

theorem raw_noise (a : E) (t : ℝ≥0) : raw a t =ᵐ[P₀] (noise (timeBasis E) (key a t)) := by
  unfold key
  rw [map_smul]
  filter_upwards [inner_motion_sub (t:ℝ) 0 a,Lp.coeFn_smul (Real.sqrt 2)⁻¹
    (noise (timeBasis E) (increment (t:ℝ) 0 a))] with ω h1 h2
  simpa only [raw,motion_zero,sub_zero,h2,Pi.smul_apply,smul_eq_mul] using
    congrArg (fun z : ℝ => (Real.sqrt 2)⁻¹*z) h1

theorem raw_gaussian (a : E) : IsGaussianProcess (raw a) P₀ :=
  ((isGaussianProcess_noise (timeBasis E)).comp_right (key a)).congr (fun t => (raw_noise a t).symm)

theorem key_inner (a b : E) (s t : ℝ≥0) : ⟪key a s,key b t⟫ = min (s:ℝ) t * ⟪a,b⟫ := by
  simp only [key,real_inner_smul_left,real_inner_smul_right,
    inner_increment s.coe_nonneg le_rfl t.coe_nonneg le_rfl,min_eq_right s.coe_nonneg,
    min_eq_left t.coe_nonneg,min_self,sub_zero]
  have h : Real.sqrt 2 * Real.sqrt 2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  calc
    _ = ((Real.sqrt 2 * Real.sqrt 2)⁻¹ * 2) * (min (s:ℝ) t * ⟪a,b⟫) := by rw [mul_inv_rev]; ring
    _ = _ := by rw [h]; ring

theorem raw_mean (a : E) (t : ℝ≥0) : (∫ ω, raw a t ω ∂P₀) = 0 := by
  rw [integral_congr_ae (raw_noise a t)]
  have h : HasLaw (fun ω : Ω₀ => noise (timeBasis E) (key a t) ω)
      (gaussianReal 0 (‖key a t‖₊^2)) P₀ :=
    ⟨(Lp.aestronglyMeasurable _).aemeasurable,map_noise _ _⟩
  rw [h.integral_eq,integral_id_gaussianReal]

theorem raw_cov (a b : E) (s t : ℝ≥0) : cov[raw a s,raw b t;P₀] = min (s:ℝ) t * ⟪a,b⟫ := by
  rw [covariance_eq_sub ((raw_gaussian a).hasGaussianLaw_eval s).memLp_two
    ((raw_gaussian b).hasGaussianLaw_eval t).memLp_two,raw_mean,raw_mean,zero_mul,sub_zero]
  calc
    _ = ∫ ω, noise (timeBasis E) (key a s) ω * noise (timeBasis E) (key b t) ω ∂P₀ := by
      apply integral_congr_ae
      filter_upwards [raw_noise a s,raw_noise b t] with ω h k
      exact congrArg₂ (·*·) h k
    _ = _ := (integral_noise_mul _ _ _).trans (key_inner a b s t)

theorem raw_pre {a : E} (ha : ‖a‖=1) : IsPreBrownianReal (raw a) P₀ := by
  apply (raw_gaussian a).isPreBrownianReal_of_covariance (raw_mean a)
  intro s t hst
  have h : (s:ℝ) ≤ t := by exact_mod_cast hst
  rw [raw_cov,min_eq_left h,real_inner_self_eq_norm_sq,ha,one_pow,mul_one]

/-- Ordinary Cartesian unit vector, distinguished from the physical wedge normals. -/
def axis (i : Fin 2) : E := if i=0 then direction 0 else direction (Real.pi/2)

theorem axis_unit (i : Fin 2) : ‖axis i‖=1 := by unfold axis; split <;> apply norm_direction

theorem inner_axis (x : E) (i : Fin 2) : ⟪x,axis i⟫ = x i := by
  fin_cases i <;> simp [axis,direction,PiLp.inner_apply,Fin.sum_univ_two]

/-- Orthogonal channels are independent as processes, not only at a single sample. -/
theorem raw_indep (a b : E) (hab : ⟪a,b⟫=0) :
    IndepFun (fun ω t => raw a t ω) (fun ω t => raw b t ω) P₀ := by
  have hg : IsGaussianProcess (Sum.elim (raw a) (raw b)) P₀ := by
    apply ((isGaussianProcess_noise (timeBasis E)).comp_right (Sum.elim (key a) (key b))).congr
    rintro (s|t)
    · exact (raw_noise a s).symm
    · exact (raw_noise b t).symm
  exact hg.indepFun_of_covariance_eq_zero
    (fun s => (raw_gaussian a).aemeasurable s) (fun t => (raw_gaussian b).aemeasurable t)
    (fun s t => by rw [raw_cov,hab,mul_zero])

/-- Arbitrary countable deterministic panels have the same law for any two
pre-Brownian motions, even on different probability spaces. -/
theorem panel_ident {Ω Ω' J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable J]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω → ℝ} {C : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B P)
    (hC : IsPreBrownianReal C P') (q : J → ℝ≥0) :
    IdentDistrib (fun ω j => B (q j) ω) (fun ω j => C (q j) ω) P P' := by
  classical
  let X := fun ω j => B (q j) ω
  let Y := fun ω j => C (q j) ω
  have hX : AEMeasurable X P := aemeasurable_pi_lambda _ fun j => hB.aemeasurable _
  have hY : AEMeasurable Y P' := aemeasurable_pi_lambda _ fun j => hC.aemeasurable _
  have hf (I : Finset J) : P.map (fun ω => I.restrict (X ω)) =
      P'.map (fun ω => I.restrict (Y ω)) := by
    let K := I.image q
    let p : (K → ℝ) → I → ℝ := fun u j => u ⟨q j,Finset.mem_image_of_mem q j.2⟩
    have hp : Measurable p := measurable_pi_iff.mpr (fun j => measurable_pi_apply _)
    have h := congrArg (Measure.map p) ((hB.hasLaw K).map_eq.trans (hC.hasLaw K).map_eq.symm)
    rw [AEMeasurable.map_map_of_aemeasurable hp.aemeasurable (hB.hasLaw K).aemeasurable,
      AEMeasurable.map_map_of_aemeasurable hp.aemeasurable (hC.hasLaw K).aemeasurable] at h
    exact h
  refine ⟨hX,hY,?_⟩
  have hx := isProjectiveLimit_map hX
  have hy := isProjectiveLimit_map hY
  let (I : Finset J) : IsFiniteMeasure (P'.map (fun ω => I.restrict (Y ω))) := inferInstance
  apply IsProjectiveLimit.unique (P := fun I : Finset J => P'.map (fun ω => I.restrict (Y ω))) _ hy
  intro I
  exact (hx I).trans (hf I)

abbrev J := ℕ × ℕ
abbrev Tape := (J → ℝ) × (J → ℝ)
def stamp (j : J) : ℝ≥0 := (j.2 : ℝ≥0)/((2^j.1 : ℕ) : ℝ≥0)
@[simp] theorem stamp_end : stamp (0,1) = 1 := by norm_num [stamp]
theorem stamp_coe (k m : ℕ) : ((stamp (k,m) : ℝ≥0) : ℝ) = (m:ℝ)/((2^k:ℕ):ℝ) := by simp [stamp]

def tape {Ω : Type*} (B C : ℝ≥0 → Ω → ℝ) (ω : Ω) : Tape :=
  (fun j => B (stamp j) ω,fun j => C (stamp j) ω)

def pinAt (t : ℝ≥0) (x e : ℝ) := Real.sqrt 2*(x-(t:ℝ)*e)
def value (a : E) (r : Tape) (j : J) :=
  a 0 * pinAt (stamp j) (r.1 j) (r.1 (0,1)) + a 1 * pinAt (stamp j) (r.2 j) (r.2 (0,1))
def high (a : E) (r : Tape) : ℝ := ⨆ k : ℕ, ⨆ m : Fin (2^k), value a r (k,m.val)

theorem high_meas (a : E) : Measurable (high a) := by
  unfold high; apply Measurable.iSup; intro k; apply Measurable.iSup; intro m
  unfold value pinAt; fun_prop

theorem pinAt_raw (a : E) (t : ℝ≥0) (ω : Ω₀) :
    pinAt t (raw a t ω) (raw a 1 ω) = ⟪bridge (t:ℝ) ω,a⟫ := by
  unfold pinAt raw bridge
  rw [inner_sub_left,real_inner_smul_left]
  simp only [NNReal.coe_one]
  field_simp [show Real.sqrt 2 ≠ 0 by positivity]

theorem value_raw (a : E) (ω : Ω₀) (j : J) :
    value a (tape (raw (axis 0)) (raw (axis 1)) ω) j = ⟪a,bridge ((stamp j : ℝ≥0):ℝ) ω⟫ := by
  simp only [value,tape,stamp_end,pinAt_raw,inner_axis]
  simp only [PiLp.inner_apply,Fin.sum_univ_two,HearingTetrahedra.BridgeLaw.inner_real]

theorem high_raw (a : E) (ω : Ω₀) :
    high a (tape (raw (axis 0)) (raw (axis 1)) ω) = lineMax a ω := by
  simp only [high,lineMax,lineGridMax,value_raw,stamp_coe]

/-- This observable uses the variance-two pinned paths. -/
theorem value_pinned {Ω : Type*} (a : E) (B C : ℝ≥0 → Ω → ℝ) (ω : Ω) (j : J) :
    value a (tape B C ω) j =
      a 0*BridgeInnovations.pinned B 0 1 (stamp j) ω +
      a 1*BridgeInnovations.pinned C 0 1 (stamp j) ω := by simp [value,tape,stamp_end,pinAt,BridgeInnovations.pinned]

end HearingTetrahedra.CrossMoment.BridgeReadingTransport
