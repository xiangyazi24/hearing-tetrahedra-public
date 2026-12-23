import HearingTetrahedra.CrossMoment.OUMovingGuard
import HearingTetrahedra.CrossMoment.OUExitFubini

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
namespace HearingTetrahedra.CrossMoment.OUCanonicalPaths
open OUStopped OUModePath OUMovingGuard OUExitLimit

def pair (y : ℝ × ℝ) : Plane := ![y.1,y.2]

variable {Ω : Type*} [MeasurableSpace Ω] {mu : Measure Ω} [IsProbabilityMeasure mu]
variable {B : ℝ≥0 → Ω → ℝ}

abbrev product (mu : Measure Ω) : Measure (Fin 2 → Ω) := Measure.pi (fun _ : Fin 2 => mu)

/-- Pulling back one Brownian coordinate along the product projection does
not change any joint finite-dimensional law or the path continuity event. -/
theorem projected (hB : IsBrownianReal B mu) (i : Fin 2) :
    IsBrownianReal (fun t (w : Fin 2 → Ω) => B t (w i)) (product mu) where
  hasLaw I := (hB.hasLaw I).comp (measurePreserving_eval (fun _ : Fin 2 => mu) i).hasLaw
  cont := (measurePreserving_eval (fun _ : Fin 2 => mu) i).quasiMeasurePreserving.ae hB.cont

private theorem time_cont (T : ℝ) : Continuous (fun t : ℝ => OUSupMoment.ouTime (T*t)) := by
  unfold OUSupMoment.ouTime; fun_prop

theorem path_meas (hBm : ∀ s, Measurable (B s)) (x : Plane) (T t : ℝ) :
    Measurable (fun w => trajectory B x T w t) := by
  apply measurable_pi_lambda
  intro i
  unfold trajectory OUSupMoment.coord
  exact measurable_const.mul (measurable_const.add (measurable_const.mul
    ((hBm _).comp (measurable_pi_apply i))))

theorem cont_paths (hB : IsBrownianReal B mu) (x : Plane) (T : ℝ) :
    ∀ᵐ w ∂product mu, Continuous (trajectory B x T w) := by
  have h : ∀ᵐ w ∂product mu, ∀ i : Fin 2, Continuous (fun s => B s (w i)) :=
    ae_all_iff.mpr fun i => (projected hB i).cont
  filter_upwards [h] with w hw
  apply continuous_pi
  intro i
  unfold trajectory OUSupMoment.coord
  exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (-(T*t)))).mul
    (continuous_const.add (continuous_const.mul ((hw i).comp (time_cont T))))

theorem starting (hB : IsBrownianReal B mu) (x : Plane) (T : ℝ) :
    ∀ᵐ w ∂product mu, trajectory B x T w 0 = x := by
  have h : ∀ᵐ w ∂product mu, ∀ i : Fin 2, B 0 (w i)=0 :=
    ae_all_iff.mpr fun i => (projected hB i).eval_zero_ae_eq_zero
  filter_upwards [h] with w hw
  funext i; simp [trajectory,OUSupMoment.coord,OUSupMoment.ouTime,hw]

theorem radius_envelope (hB : IsBrownianReal B mu) (x : Plane) {T : ℝ} (hT : 0 ≤ T) (p : ℕ) :
    ∃ M : (Fin 2 → Ω) → ℝ, Integrable (fun w => (1+M w)^p) (product mu) ∧
      ∀ᵐ w ∂product mu, ∀ t ∈ Icc (0:ℝ) 1, ‖OUWedgeGenerator.coord (trajectory B x T w t)‖ ≤ M w := by
  obtain ⟨M,_,_,hi,H⟩ := OUSupMoment.ou_radius_envelope (projected hB 0) (projected hB 1) T (x 0) (x 1) p
  refine ⟨M,hi,?_⟩
  filter_upwards [H] with w hw
  intro t ht
  have hs : T*t ∈ Icc (0:ℝ) T := ⟨mul_nonneg hT ht.1,by simpa using mul_le_mul_of_nonneg_left ht.2 hT⟩
  have hb := (hw (T*t) hs).2
  simp only [Complex.norm_eq_sqrt_sq_add_sq,OUWedgeGenerator.coord_re,
    OUWedgeGenerator.coord_im,trajectory,add_comm]
  exact hb

/-- The harmless positive contraction is removed from the face grades before
applying the affine starting-point null-line argument. -/
theorem good_starts (hB : IsBrownianReal B mu) (hBm : ∀ s, Measurable (B s))
    {th : ℝ} (hth : 0<th) (hpi : th<Real.pi) (T : ℝ) :
    ∀ᵐ y : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), ∀ᵐ w ∂product mu,
      ∀ᶠ n : ℕ in atTop, allowed (OUKilledDyadic.wedge th) (trajectory B (pair y) T w) n ↔
        survives th (trajectory B (pair y) T w) := by
  classical
  let a : Fin 2 → ℝ := ![1,-Real.cos th]
  let b : Fin 2 → ℝ := ![0,Real.sin th]
  let z := fun (w : Fin 2 → Ω) (i : Fin 2) (t : ℝ) => Real.sqrt 2 * B (OUSupMoment.ouTime (T*t)) (w i)
  let W := fun w (i : Fin 2) t => a i*z w 0 t+b i*z w 1 t
  have hn (i : Fin 2) : a i ≠ 0 ∨ b i ≠ 0 := by
    fin_cases i
    · left; norm_num [a]
    · right; simpa [b] using (Real.sin_pos_of_pos_of_lt_pi hth hpi).ne'
  have hm (n : ℕ) (i : Fin 2) (j : ℕ) : Measurable (fun w => W w i (node n j)) := by
    have h (i : Fin 2) : Measurable (fun w => z w i (node n j)) := measurable_const.mul
      ((hBm _).comp (measurable_pi_apply i))
    exact (measurable_const.mul (h 0)).add (measurable_const.mul (h 1))
  have hc : ∀ᵐ w ∂product mu, ∀ i, ContinuousOn (W w i) (Icc 0 1) := by
    have hh := ae_all_iff.mpr (fun i : Fin 2 => (projected hB i).cont)
    filter_upwards [hh] with w hw
    intro i
    have h (i : Fin 2) : Continuous (z w i) := continuous_const.mul ((hw i).comp (time_cont T))
    exact ((continuous_const.mul (h 0)).add (continuous_const.mul (h 1))).continuousOn
  filter_upwards [almost_every_start_path (product mu) a b W hn hm hc] with y hy
  filter_upwards [hy] with w hw
  have gate (t : ℝ) : (∀ i, 0 < shifted a b W w y i t) ↔
      trajectory B (pair y) T w t ∈ OUKilledDyadic.wedge th := by
    let E := Real.exp (-(T*t))
    have he : 0<E := Real.exp_pos _
    have h0 : trajectory B (pair y) T w t 0 = E * shifted a b W w y 0 t := by
      simp [trajectory,pair,OUSupMoment.coord,E,shifted,a,b,W,z]
    have h1 : Real.sin th*trajectory B (pair y) T w t 1 - Real.cos th*trajectory B (pair y) T w t 0 =
        E * shifted a b W w y 1 t := by
      simp [trajectory,pair,OUSupMoment.coord,E,shifted,a,b,W,z]; ring
    change _ ↔ 0 < trajectory B (pair y) T w t 0 ∧
      0 < Real.sin th*trajectory B (pair y) T w t 1 - Real.cos th*trajectory B (pair y) T w t 0
    rw [h1,h0]; simp [mul_pos_iff_of_pos_left he,Fin.forall_fin_two]
  filter_upwards [hw] with n h
  have A : GridSurvives (shifted a b W w y) n ↔ allowed (OUKilledDyadic.wedge th) (trajectory B (pair y) T w) n :=
    ⟨fun u i hi => (gate _).mp (fun l => u l i hi),fun u l i hi => (gate _).mpr (u i hi) l⟩
  have C : Survives (shifted a b W w y) ↔ survives th (trajectory B (pair y) T w) :=
    ⟨fun u t ht => (gate _).mp (fun l => u l t ht),fun u l t ht => (gate _).mpr (u t ht) l⟩
  exact A.symm.trans (h.trans C)

end HearingTetrahedra.CrossMoment.OUCanonicalPaths
