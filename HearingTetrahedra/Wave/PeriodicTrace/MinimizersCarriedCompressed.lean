import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedPhase
import Mathlib.Algebra.Group.Ext

/-!
# Time translation of generalized broken bicharacteristics

Precomposing invariant tests with the time shift transports all three clauses of a compressed ray. Recentering
therefore preserves normalization and gives a normalized periodic ray for every time shift of
its spatial path.
-/
noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram HearingTetrahedra.FirstActive
open HearingTetrahedra.Rigidity
open HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.PeriodicTrace

open CompressedRays

/-- Pull an invariant smooth test back by a time translation. -/
def Test.timeShift {v : Tet} (F : Test v) (h : ℝ) : Test v where
  fn := fun a => F.fn (clockShift h a)
  smooth := by
    intro a ha hp
    exact (F.smooth (clockShift h a) ha hp).comp a (by unfold clockShift; fun_prop)
  invariant := by
    intro a b ha hb pa pb hs
    apply F.invariant (clockShift h a) (clockShift h b) ha hb pa pb
    exact ⟨hs.1,congrArg (fun t : ℝ => t+h) hs.2.1,hs.2.2.1,hs.2.2.2⟩

/-- The shifted test descends to the translated compressed point. -/
theorem Test.down_timeShift {v : Tet} (F : Test v) (h : ℝ) (p : Phase v) :
    (Test.timeShift F h).down p = F.down (D h p) := by
  induction p using Quotient.inductionOn with
  | _ z => rfl

/-- An affine time shift has derivative identity. -/
theorem hasFDerivAt_clockShift (h : ℝ) (a : Ambient) :
    HasFDerivAt (clockShift h) (ContinuousLinearMap.id ℝ Ambient) a := by
  unfold clockShift
  have h11 : HasFDerivAt (fun a : Ambient => a.1.1)
      ((ContinuousLinearMap.fst ℝ Point ℝ).comp
      (ContinuousLinearMap.fst ℝ (Point × ℝ) (Point × ℝ))) a :=
    hasFDerivAt_fst.comp a hasFDerivAt_fst
  have h12 : HasFDerivAt (fun a : Ambient => a.1.2 + h)
      ((ContinuousLinearMap.snd ℝ Point ℝ).comp
      (ContinuousLinearMap.fst ℝ (Point × ℝ) (Point × ℝ))) a :=
    (hasFDerivAt_snd.comp a hasFDerivAt_fst).add_const h
  have h2 : HasFDerivAt (fun a : Ambient => a.2)
      (ContinuousLinearMap.snd ℝ (Point × ℝ) (Point × ℝ)) a := hasFDerivAt_snd
  convert (h11.prodMk h12).prodMk h2 using 1 <;> ext <;> rfl

/-- The Hamilton derivative of a shifted test is the derivative at the
translated lift. -/
theorem fderiv_timeShift {v : Tet} (F : Test v) (h : ℝ) (a : Ambient)
    (ha : Inside v a.1.1) (hp : punctured a) :
    fderiv ℝ (Test.timeShift F h).fn a (CompressedRays.hp a) =
    fderiv ℝ F.fn (clockShift h a) (CompressedRays.hp a) := by
  have hc := fderiv_comp a
    ((F.smooth (clockShift h a) ha hp).differentiableAt (by simp))
    (hasFDerivAt_clockShift h a).differentiableAt
  change (fderiv ℝ (F.fn ∘ clockShift h) a) (CompressedRays.hp a) = _
  rw [hc,(hasFDerivAt_clockShift h a).fderiv]
  rfl

/-- A straight Hamilton orbit commutes with time translation. -/
theorem clockShift_straight (h : ℝ) (a : Ambient) (d : ℝ) :
    clockShift h (straight a d) = straight (clockShift h a) d := by
  rcases a with ⟨⟨x,t⟩,ξ,τ⟩
  unfold clockShift straight CompressedRays.hp
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · change t + d*(2*τ)+h = t+h+d*(2*τ)
      ring
  · rfl

/-- All three clauses of a compressed ray are preserved by time translation and the
corresponding translation of the Hamilton parameter. -/
theorem intervalBrokenRay_D_univ {v : Tet} (h k : ℝ) (γ : ℝ → Phase v)
    (hg : IntervalBrokenRay v univ γ) :
    IntervalBrokenRay v univ (fun s => D h (γ (s+k))) := by
  rcases hg with ⟨hconn,hcont,hderiv,hhyper,hglance⟩
  refine ⟨hconn,?_,?_,?_,?_⟩
  · exact (continuous_D h).comp_continuousOn
      (hcont.comp (continuousOn_id.add_const k) (fun _ _ => mem_univ _))
  · intro s hs hgz z hz F
    have hz' : shiftLift (-h) z ∈ fiber (γ (s+k)) := (fiber_D h).mp hz
    have hd := hderiv (s+k) hs ((glancing_D h _).mp hgz) (shiftLift (-h) z) hz'
      (Test.timeShift F h)
    have hp : HasDerivWithinAt (fun u : ℝ => u+k) 1 univ s :=
      (hasDerivWithinAt_id (x := s) (s := univ)).add_const k
    have hc := hd.comp s hp (fun _ _ => mem_univ _)
    have hz0 : clockShift h (shiftLift (-h) z).val = z.val := by
      change (shiftLift h (shiftLift (-h) z)).val = z.val
      rw [shiftLift_add,neg_add_cancel,shiftLift_zero]
    have hpun : punctured (shiftLift (-h) z).val := by
      intro he
      exact (shiftLift (-h) z).property.2.1 (congrArg Prod.snd he)
    rw [fderiv_timeShift F h _ (shiftLift (-h) z).property.1 hpun,hz0] at hc
    change HasDerivWithinAt (fun u => F.down (D h (γ (u+k))))
      (fderiv ℝ F.fn z (CompressedRays.hp (shiftLift (-h) z))) univ s
    simpa only [Function.comp_def,Test.down_timeShift,
      ContinuousLinearMap.comp_id,ContinuousLinearMap.id_apply,mul_one] using hc
  · intro s hs hh
    have he := hhyper (s+k) hs ((hyperbolic_D h _).mp hh)
    rw [nhdsWithin_univ] at he ⊢
    filter_upwards [(continuous_id.add_const k).continuousAt.tendsto.eventually he] with u hu
    rcases hu with heq | hu
    · change u+k = s+k at heq
      exact Or.inl (by linarith)
    · exact Or.inr (by simpa only [space_D,id_eq] using hu)
  · intro s hs hg hc z hz
    have hz' : shiftLift (-h) z ∈ fiber (γ (s+k)) := (fiber_D h).mp hz
    have hg' : Glancing (γ (s+k)) := (glancing_D h _).mp hg
    have hc' : (faces v (space (γ (s+k)))).card = 1 := by simpa only [space_D] using hc
    have he := hglance (s+k) hs hg' hc' (shiftLift (-h) z) hz'
    rw [nhdsWithin_univ] at he ⊢
    filter_upwards [(continuous_id.add_const k).continuousAt.tendsto.eventually he] with u hu
    obtain ⟨w,hw,hwp⟩ := hu
    refine ⟨shiftLift h w,?_,?_⟩
    · have hz0 : clockShift h (shiftLift (-h) z).val = z.val := by
        change (shiftLift h (shiftLift (-h) z)).val = z.val
        rw [shiftLift_add,neg_add_cancel,shiftLift_zero]
      change clockShift h w.val = straight z.val (u-s)
      rw [← hz0,← clockShift_straight]
      have he : u-s = u+k-(s+k) := by ring
      rw [he]
      exact congrArg (clockShift h) hw
    · change D h (piChar w) = D h (γ (u+k))
      exact congrArg (D h) hwp

/-- Recentering preserves normalization of a compressed physical ray. -/
theorem normalized_recenter {v : Tet} (c : ℝ) {Γ : ℝ → Phase v}
    (h : Normalized v Γ) : Normalized v (recenter c Γ) := by
  refine ⟨?_,?_⟩
  · intro u
    rw [recenter,time_D,(h.1 (u+c)).1,freq_D,(h.1 (u+c)).2]
    simp
  · have hg := intervalBrokenRay_D_univ (-c) (-c/2) (fun s => Γ (-2*s)) h.2
    convert hg using 1
    ext s
    simp only [recenter]
    congr 2
    ring

/-- Every time shift of a normalized periodic spatial path is again a
normalized periodic ray. -/
theorem periodicRay_shiftPath {v : Fin 4 → Point} {L : ℝ} {y : Path}
    (hy : PeriodicRay v L y) (c : ℝ) : PeriodicRay v L (shiftPath y c) := by
  obtain ⟨Γ,hn,hc,hs⟩ := hy
  refine ⟨recenter c Γ,normalized_recenter c hn,recenter_covariant hc c,?_⟩
  intro u
  change space (D (-c) (Γ (u+c))) = shiftPath y c u
  rw [space_D,hs (u+c)]
  rfl

end HearingTetrahedra.Wave.PeriodicTrace
