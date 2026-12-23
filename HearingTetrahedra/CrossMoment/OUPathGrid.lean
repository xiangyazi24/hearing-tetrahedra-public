import HearingTetrahedra.CrossMoment.OUPathPayoff

/-! # Expected stopped payoffs on the physical Brownian time change

This identifies the Gaussian-tape expectation with the same stopped payoff
evaluated on the continuous Brownian realization. The starting position is
correct almost everywhere because Brownian motion starts at zero.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace HearingTetrahedra.CrossMoment.OUPathGrid
open OUStopped OUGridLaw OUPathPayoff OUPathCoupling

/-- The physical sampled path, on the product of two Brownian coordinates. -/
def path {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x : Plane) (h : ℝ)
    (ω : Fin 2 → Ω) (k : ℕ) : Plane :=
  fun r => OUSupMoment.coord B (x r) ((k:ℝ)*h) (ω r)

/-- Brownian times attached to consecutive physical OU mesh vertices. -/
def time (n : ℕ) (h : ℝ) (i : Fin (n+1)) : ℝ≥0 :=
  OUSupMoment.ouTime ((i.val:ℝ)*h)

theorem time_mono (n : ℕ) {h : ℝ} (hh : 0 < h) : StrictMono (time n h) := by
  intro i j hij
  apply time_strict
  · positivity
  · exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) hh

def record {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (h : ℝ) (n : ℕ) (ω : Fin 2 → Ω) : Tape n :=
  fun i r => OUNoiseLaw.innovation B (time n h) i (ω r)

/-- Every physical path edge has exactly the recorded tape jump. -/
theorem path_step {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x : Plane)
    {h : ℝ} (hh : 0 < h) (n : ℕ) (ω : Fin 2 → Ω) (i : Fin n) :
    path B x h ω (i.val+1) =
      jump h (path B x h ω i.val) (record B h n ω i) := by
  funext r
  have he := scalar_jump B (x r) (s:=(i.val:ℝ)*h) (h:=h) (by positivity) hh (ω r)
  have H : ((i.val+1:ℕ):ℝ)*h = (i.val:ℝ)*h+h := by push_cast; ring
  simpa only [path,jump,record,OUNoiseLaw.innovation,time,Fin.val_succ,
    Fin.val_castSucc,H] using he

/-- The direct stopped payoff uses the original probability space, not an
auxiliary random stopping time distribution. -/
theorem expectation_observed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    {D : Set Plane} (hD : MeasurableSet D) {h : ℝ} (hh : 0 < h)
    (w : ℝ) {f : Plane → ℝ} (hf : Test f) (n : ℕ) (x : Plane) :
    (∫ ω, observed D w f n (path B x h ω)
      ∂Measure.pi (fun _ : Fin 2 => μ)) = evolve D h w f n x := by
  let P : Measure (Fin 2 → Ω) := Measure.pi (fun _ : Fin 2 => μ)
  have hr : HasLaw (record B h n) (law n) P :=
    OUPlanarNoise.planar_record hB (time_mono n hh)
  have hmeas : Measurable (payoff D h w f n x) :=
    (payoff_meas hD h w hf.1 n).comp (measurable_const.prodMk measurable_id)
  have hzero : ∀ᵐ ω ∂P, ∀ r : Fin 2, B 0 (ω r)=0 := by
    apply ae_all_iff.mpr
    intro r
    exact (measurePreserving_eval (fun _ : Fin 2 => μ) r).quasiMeasurePreserving.ae
      hB.eval_zero_ae_eq_zero
  have hEq : (fun ω => observed D w f n (path B x h ω)) =ᵐ[P]
      (fun ω => payoff D h w f n x (record B h n ω)) := by
    filter_upwards [hzero] with ω hω
    have hx : path B x h ω 0 = x := by
      funext r
      simp [path,OUSupMoment.coord,OUSupMoment.ouTime,hω]
    have hp := payoff_eq_observed D h w f n (path B x h ω) (record B h n ω)
      (path_step B x hh n ω)
    rw [hx] at hp
    exact hp.symm
  calc
    _ = ∫ ω, payoff D h w f n x (record B h n ω) ∂P := integral_congr_ae hEq
    _ = ∫ q, payoff D h w f n x q ∂law n := hr.integral_comp hmeas.aestronglyMeasurable
    _ = _ := expectation hD h w hf n x

end HearingTetrahedra.CrossMoment.OUPathGrid
