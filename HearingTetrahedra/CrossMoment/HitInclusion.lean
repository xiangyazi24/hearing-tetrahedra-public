import HearingTetrahedra.CrossMoment.BridgeCorner
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
open MeasureTheory Set
namespace HearingTetrahedra.CrossMoment.HitInclusion

private abbrev ray : Measure ℝ := volume.restrict (Ioi 0)
private abbrev quadrant : Measure (ℝ × ℝ) := ray.prod ray
private def quad (s c : ℝ) (p : ℝ × ℝ) : ℝ := p.1^2 + (s⁻¹*p.2 + c*p.1/s)^2
private def wt (s c l : ℝ) (p : ℝ × ℝ) := Real.exp (-l*quad s c p)
private def tail (u : ℝ) := Real.exp (-u^2)
private def mass (s : ℝ) (F : ℝ × ℝ → ℝ) := s⁻¹*(∫ p, F p ∂quadrant)/(4*Real.pi)

private lemma symm_quad {s c : ℝ} (hs : 0 < s) (hc : s^2+c^2=1) (p : ℝ × ℝ) :
    quad s c p.swap = quad s c p := by
  have H (v : ℝ × ℝ) : s^2*quad s c v = v.1^2+2*c*v.1*v.2+v.2^2 := by
    calc
      _ = (s^2+c^2)*v.1^2+2*c*v.1*v.2+v.2^2 := by
        unfold quad
        field_simp [hs.ne']; ring
      _ = _ := by rw [hc]; ring
  apply mul_left_cancel₀ (pow_ne_zero 2 hs.ne')
  rw [H,H]
  change p.2^2+2*c*p.2*p.1+p.1^2 = _
  ring

private lemma wt_int {s c l : ℝ} (hs : 0 < s) (hc : s^2+c^2=1) (hl : 0 < l) :
    Integrable (wt s c l) quadrant := by
  have hg : Integrable (fun x : ℝ ↦ Real.exp (-(l/2)*x^2)) ray :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < l/2)).integrableOn
  apply (hg.mul_prod hg).mono'
  · have h : Continuous (wt s c l) := by unfold wt quad; fun_prop
    exact h.aestronglyMeasurable
  · filter_upwards with p
    have h1 (z : ℝ × ℝ) : z.1^2 ≤ quad s c z := by unfold quad; exact le_add_of_nonneg_right (sq_nonneg _)
    have h2 := h1 p.swap
    rw [symm_quad hs hc p] at h2
    change p.2^2 ≤ quad s c p at h2
    have he : -l*quad s c p ≤ -(l/2)*p.1^2 + -(l/2)*p.2^2 := by
      nlinarith only [mul_nonneg hl.le (sub_nonneg.mpr (h1 p)),mul_nonneg hl.le (sub_nonneg.mpr h2)]
    change ‖Real.exp (-l*quad s c p)‖ ≤ Real.exp (-(l/2)*p.1^2) * Real.exp (-(l/2)*p.2^2)
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_add]
    exact Real.exp_le_exp.mpr he

private lemma shift (g : ℝ → ℝ) (d : ℝ) :
    (∫ z in Ioi (0:ℝ), g (z+d)) = ∫ y in Ioi d, g y := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) d).setIntegral_preimage_emb
    (MeasurableEquiv.addRight d).measurableEmbedding g (Ioi d)
  have e : (fun z : ℝ ↦ z+d) ⁻¹' Ioi d = Ioi 0 := by ext z; simp
  change (∫ z in (fun y : ℝ ↦ y+d) ⁻¹' Ioi d, g (z+d)) = _ at h
  rwa [e] at h

private lemma transport {s c : ℝ} (hs : 0 < s) (F : ℝ × ℝ → ℝ)
    (hF : Integrable F quadrant) :
    mass s F = (1/(4*Real.pi)) *
      ∫ x in Ioi (0:ℝ), ∫ y in Ioi (x*(c/s)), F (x,s*y-c*x) := by
  have hslice (x : ℝ) : (∫ y in Ioi (x*(c/s)), F (x,s*y-c*x)) =
      s⁻¹*(∫ z in Ioi (0:ℝ), F (x,z)) := by
    rw [← shift (fun y ↦ F (x,s*y-c*x)) (x*(c/s))]
    have e (z : ℝ) : s*(z+x*(c/s))-c*x=s*z := by
      field_simp [hs.ne']; ring
    simp_rw [e]
    simpa only [mul_zero,smul_eq_mul] using
      integral_comp_mul_left_Ioi (fun z : ℝ ↦ F (x,z)) 0 hs
  unfold mass
  rw [integral_prod F hF]
  simp_rw [hslice]
  rw [integral_const_mul]
  ring

private lemma pull (s c l : ℝ) (hs : 0 < s) (x y : ℝ) :
    wt s c l (x,s*y-c*x) = Real.exp (-l*(x^2+y^2)) := by
  unfold wt quad
  simp only
  rw [show s⁻¹*(s*y-c*x)+c*x/s=y by field_simp [hs.ne']; ring]

private lemma one_int {s c l : ℝ} (hg : Integrable (wt s c l) quadrant) :
    Integrable (fun p ↦ wt s c l p * tail p.1) quadrant := by
  apply hg.mono'
  · have h : Continuous (fun p : ℝ × ℝ ↦ wt s c l p * tail p.1) := by
      unfold wt quad tail; fun_prop
    exact h.aestronglyMeasurable
  · filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ wt s c l p * tail p.1 from mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

private lemma area_face {s c l : ℝ} (hs : 0 < s) (hg : Integrable (wt s c l) quadrant) :
    mass s (wt s c l) = BridgeCorner.cartesianArea (c/s) l ∧
    mass s (fun p ↦ wt s c l p * tail p.1) = FaceSubtraction.cartesianFace (c/s) l := by
  constructor
  · rw [transport (c := c) hs _ hg]
    unfold BridgeCorner.cartesianArea
    simp_rw [pull s c l hs]
  · rw [transport (c := c) hs _ (one_int hg)]
    simp_rw [pull s c l hs]
    unfold FaceSubtraction.cartesianFace
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    change (∫ y in Ioi (x*(c/s)), Real.exp (-l*(x^2+y^2))*Real.exp (-x^2)) =
      Real.exp (-(1+l)*x^2) * ∫ y in Ioi (x*(c/s)), Real.exp (-l*y^2)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [← Real.exp_add]
    congr 1
    ring

/-- Weighted Cartesian survival on one space, not the product of two marginals. -/
def survival {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A B : Ω → ℝ)
    (s c l : ℝ) := (1/(4*Real.pi)) *
  ∫ x in Ioi (0:ℝ), ∫ y in Ioi (x*(c/s)),
    Real.exp (-l*(x^2+y^2)) * μ.real {ω | A ω < x ∧ B ω < s*y-c*x}

private theorem hit_identity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Ω → ℝ} (hA : Measurable A) (hB : Measurable B)
    (p : ℝ × ℝ) :
    μ.real {ω | A ω < p.1 ∧ B ω < p.2} =
      1 - μ.real {ω | p.1 ≤ A ω} - μ.real {ω | p.2 ≤ B ω} +
        μ.real {ω | p.1 ≤ A ω ∧ p.2 ≤ B ω} := by
  let E : Set Ω := {ω | p.1 ≤ A ω}
  let F : Set Ω := {ω | p.2 ≤ B ω}
  have hm : MeasurableSet E := measurableSet_le measurable_const hA
  have hn : MeasurableSet F := measurableSet_le measurable_const hB
  have he : {ω | A ω < p.1 ∧ B ω < p.2} = (E ∪ F)ᶜ := by
    ext ω; simp [E,F]
  have hU : μ.real (univ : Set Ω) = 1 := by simp [measureReal_def]
  have h := measureReal_union_add_inter (μ := μ) (s := E) hn
  rw [he,measureReal_compl (hm.union hn),hU]
  change 1 - μ.real (E ∪ F) = 1 - μ.real E - μ.real F + μ.real (E ∩ F)
  linarith

private theorem joint_formula {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Ω → ℝ} (hA : Measurable A) (hB : Measurable B)
    {s c l : ℝ} (hg : Integrable (wt s c l) quadrant) :
    let J := fun p : ℝ × ℝ ↦ wt s c l p * μ.real {ω | p.1 ≤ A ω ∧ p.2 ≤ B ω}
    Integrable J quadrant ∧
      (∫ p, J p ∂quadrant) = ∫ ω, DoubleExit.rectMass s c l (A ω) (B ω) ∂μ := by
  classical
  let E : Set ((ℝ × ℝ) × Ω) := {z | z.1.1 ≤ A z.2 ∧ z.1.2 ≤ B z.2}
  let D := E.indicator (fun z : (ℝ × ℝ) × Ω ↦ wt s c l z.1)
  have hm : MeasurableSet E :=
    (measurableSet_le measurable_fst.fst (hA.comp measurable_snd)).inter
      (measurableSet_le measurable_fst.snd (hB.comp measurable_snd))
  have hd : Integrable D (quadrant.prod μ) := (hg.comp_fst μ).indicator hm
  have hx (p : ℝ × ℝ) : (∫ ω, D (p,ω) ∂μ) =
      wt s c l p * μ.real {ω | p.1 ≤ A ω ∧ p.2 ≤ B ω} := by
    let T : Set Ω := {ω | p.1 ≤ A ω ∧ p.2 ≤ B ω}
    have ht : MeasurableSet T := (measurableSet_le measurable_const hA).inter
      (measurableSet_le measurable_const hB)
    have e : (fun ω ↦ D (p,ω)) = T.indicator (fun _ ↦ wt s c l p) := by
      funext ω; by_cases H : p.1 ≤ A ω ∧ p.2 ≤ B ω <;> simp [D,E,T,H]
    rw [e,integral_indicator ht,setIntegral_const,smul_eq_mul,mul_comm]
  have hy (ω : Ω) : (∫ p, D (p,ω) ∂quadrant) =
      DoubleExit.rectMass s c l (A ω) (B ω) := by
    let T : Set (ℝ × ℝ) := {p | p.1 ≤ A ω ∧ p.2 ≤ B ω}
    have ht : MeasurableSet T := (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd measurable_const)
    have e : (fun p ↦ D (p,ω)) = T.indicator (wt s c l) := by
      funext p; by_cases H : p.1 ≤ A ω ∧ p.2 ≤ B ω <;> simp [D,E,T,H]
    have eb : ((Ioi (0:ℝ)) ×ˢ (Ioi (0:ℝ))) ∩ T = Ioc 0 (A ω) ×ˢ Ioc 0 (B ω) := by
      ext p
      change (0<p.1 ∧ 0<p.2) ∧ p.1≤A ω ∧ p.2≤B ω ↔
        (0<p.1 ∧ p.1≤A ω) ∧ 0<p.2 ∧ p.2≤B ω
      tauto
    rw [e]
    change (∫ p, T.indicator (wt s c l) p ∂((volume.restrict (Ioi (0:ℝ))).prod
      (volume.restrict (Ioi (0:ℝ))))) = _
    rw [Measure.prod_restrict,setIntegral_indicator ht,eb]
    rfl
  have hx' : (fun p ↦ ∫ ω, D (p,ω) ∂μ) =
      (fun p : ℝ × ℝ ↦ wt s c l p * μ.real {ω | p.1 ≤ A ω ∧ p.2 ≤ B ω}) := funext hx
  constructor
  · rw [← hx']
    exact hd.integral_prod_left
  · rw [← hx']
    calc
      _ = ∫ ω, (∫ p, D (p,ω) ∂quadrant) ∂μ :=
        integral_integral_swap (f := fun p ω ↦ D (p,ω)) hd
      _ = _ := by simp_rw [hy]

/-- Only the two one-dimensional tails are prescribed; the double exit
remains the joint law. No independence or spectral input. -/
theorem survival_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Ω → ℝ} (hA : Measurable A) (hB : Measurable B)
    (ha : ∀ᵐ ω ∂μ, 0 ≤ A ω) (hb : ∀ᵐ ω ∂μ, 0 ≤ B ω)
    (tA : ∀ u : ℝ, 0 < u → μ.real {ω | u ≤ A ω} = Real.exp (-u^2))
    (tB : ∀ u : ℝ, 0 < u → μ.real {ω | u ≤ B ω} = Real.exp (-u^2))
    {θ l : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (hl : 0 < l) :
    survival μ A B (Real.sin θ) (Real.cos θ) l =
      BridgeCorner.cartesianArea (Real.cos θ/Real.sin θ) l -
      2*FaceSubtraction.cartesianFace (Real.cos θ/Real.sin θ) l +
      (∫ ω, DoubleExit.physical (Real.sin θ) (Real.cos θ) l (A ω) (B ω) ∂μ)/(4*Real.pi) := by
  let s := Real.sin θ
  let c := Real.cos θ
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ hπ
  have hc : s^2+c^2=1 := Real.sin_sq_add_cos_sq θ
  let K := wt s c l
  let X := fun p : ℝ × ℝ ↦ K p * tail p.1
  let Y := fun p : ℝ × ℝ ↦ K p * tail p.2
  let J := fun p : ℝ × ℝ ↦ K p * μ.real {ω | p.1 ≤ A ω ∧ p.2 ≤ B ω}
  let U := fun p : ℝ × ℝ ↦ K p * μ.real {ω | A ω < p.1 ∧ B ω < p.2}
  have hk : Integrable K quadrant := wt_int hs hc hl
  have hx : Integrable X quadrant := one_int hk
  have sy (p : ℝ × ℝ) : X p.swap = Y p := by
    change Real.exp (-l*quad s c p.swap)*tail p.2 = _
    simp only [symm_quad hs hc,Y,K,wt]
  have hxy : (X ∘ Prod.swap) = Y := funext sy
  have hy : Integrable Y quadrant := hxy ▸ hx.swap
  have iy : (∫ p, Y p ∂quadrant) = ∫ p, X p ∂quadrant := by
    rw [← hxy]
    exact integral_prod_swap X
  have hj : Integrable J quadrant ∧
      (∫ p, J p ∂quadrant) = ∫ ω, DoubleExit.rectMass s c l (A ω) (B ω) ∂μ :=
    joint_formula hA hB hk
  have hmem : ∀ᵐ p ∂quadrant, p ∈ (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) := by
    change ∀ᵐ p ∂((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))), _
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have hu : U =ᵐ[quadrant] fun p ↦ K p-X p-Y p+J p := by
    filter_upwards [hmem] with p hp
    dsimp only [U,X,Y,J,tail]
    rw [hit_identity hA hB p,tA _ hp.1,tB _ hp.2]
    ring
  have hui : Integrable U quadrant := (((hk.sub hx).sub hy).add hj.1).congr hu.symm
  have hz : mass s U = mass s K-2*mass s X+mass s J := by
    unfold mass
    have i1 : Integrable (fun p => K p - X p) quadrant := hk.sub hx
    have i2 : Integrable (fun p => K p - X p - Y p) quadrant := i1.sub hy
    rw [integral_congr_ae hu,integral_add i2 hj.1,integral_sub i1 hy,integral_sub hk hx,iy]
    ring
  have hphysical : mass s U = survival μ A B s c l := by
    rw [transport (c := c) hs _ hui]
    unfold survival
    dsimp only [U,K]
    simp_rw [pull s c l hs]
  have af := area_face hs hk
  have twice : mass s J =
      (∫ ω, DoubleExit.physical s c l (A ω) (B ω) ∂μ)/(4*Real.pi) := by
    unfold mass
    rw [hj.2,← integral_const_mul]
    apply congrArg (fun y : ℝ ↦ y/(4*Real.pi))
    apply integral_congr_ae
    filter_upwards [ha,hb] with ω h₁ h₂
    exact (DoubleExit.physical_eq hs hl.le h₁ h₂).symm
  change survival μ A B s c l = _
  rw [← hphysical,hz,af.1,af.2,twice]

end HearingTetrahedra.CrossMoment.HitInclusion
