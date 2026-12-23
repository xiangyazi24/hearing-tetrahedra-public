import HearingTetrahedra.GermFormula.BlockProjectedLaw
import HearingTetrahedra.GermFormula.BlockDyadicCrossing
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Rational versus dyadic observation of a scalar motion

At a fixed rational time the approximating dyadic samples converge in
probability by the Hilbert isometry. A subsequence therefore converges
almost surely. The strict-threshold event lets us work separately at each
rational time, and countability then gives the whole window. No assertion
about path continuity of the chosen representatives is needed.
-/

noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real Set Filter MeasureTheory ProbabilityTheory BridgeLaw
open scoped ENNReal Topology InnerProductSpace

private theorem increment_dist {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (increment s 0 (1:ℝ)) (increment t 0 (1:ℝ)) = sqrt (2*|s-t|) := by
  have hg (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      ⟪increment u 0 (1:ℝ),increment v 0 (1:ℝ)⟫_ℝ = 2*(min u v) := by
    rw [inner_increment hu le_rfl hv le_rfl]
    simp [min_eq_right hu,min_eq_left hv]
  rw [dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity),← real_inner_self_eq_norm_sq,inner_sub_left,
    inner_sub_right,inner_sub_right,hg s s hs hs,hg s t hs ht,hg t s ht hs,hg t t ht ht]
  rcases le_total s t with h | h
  · rw [min_self,min_self,min_eq_left h,min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_self,min_self,min_eq_right h,min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Stochastic continuity of precisely the chosen motion representative,
proved by convergence in the Gaussian isometry, including at time zero. -/
theorem scalar_sampling_converges {r : ℝ} (hr : 0 ≤ r)
    (s : ℕ → ℝ) (hs : ∀ k, 0 ≤ s k) (h : Tendsto s atTop (𝓝 r)) :
    TendstoInMeasure (bridgeProb ℝ) (fun k => motion (V:=ℝ) (s k)) atTop (motion r) := by
  have hI : Tendsto (fun k => increment (s k) 0 (1:ℝ)) atTop (𝓝 (increment r 0 (1:ℝ))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    change Tendsto (fun k => dist (increment (s k) 0 (1:ℝ)) (increment r 0 (1:ℝ))) atTop (𝓝 0)
    simp_rw [fun k => increment_dist (hs k) hr]
    simpa [Function.comp_def] using (continuous_sqrt.tendsto _).comp
      (tendsto_const_nhds.mul (h.sub tendsto_const_nhds).abs :
        Tendsto (fun k => 2*|s k-r|) atTop (𝓝 (2*|r-r|)))
  have hLp := ((noise (timeBasis ℝ)).continuous.tendsto _).comp hI
  have hn := tendstoInMeasure_of_tendsto_Lp hLp
  have he (t : ℝ) : (fun ω => noise (timeBasis ℝ) (increment t 0 (1:ℝ)) ω) =ᵐ[bridgeProb ℝ]
      motion t := by
    filter_upwards [inner_motion_sub t 0 (1:ℝ)] with ω hω
    simpa only [motion_zero,sub_zero,HearingTetrahedra.BridgeLaw.inner_real,mul_one] using hω.symm
  exact hn.congr (fun k => he (s k)) (he r)

private theorem grid_approaches {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∃ j : (k : ℕ) → Fin (2^k),
      Tendsto (fun k => ((j k:ℝ)+1)/((2^k:ℕ):ℝ)) atTop (𝓝 r) := by
  have hlt (k : ℕ) : r*((2^k:ℕ):ℝ) < ((2^k:ℕ):ℝ) := by
    have hp : 0 < ((2^k:ℕ):ℝ) := by positivity
    simpa only [one_mul] using mul_lt_mul_of_pos_right hr1 hp
  let j (k : ℕ) : Fin (2^k) := ⟨⌊r*((2^k:ℕ):ℝ)⌋₊,(Nat.floor_lt (by positivity)).mpr (hlt k)⟩
  refine ⟨j,?_⟩
  have he : Tendsto (fun k : ℕ => 1/((2^k:ℕ):ℝ)) atTop (𝓝 0) := by
    simp only [Nat.cast_pow,Nat.cast_ofNat,one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun k : ℕ => r+1/((2^k:ℕ):ℝ)) atTop (𝓝 r) by
      simpa only [add_zero] using (tendsto_const_nhds.add he : Tendsto _ _ (𝓝 (r+0))))
  · intro k
    apply (le_div_iff₀ (by positivity)).mpr
    exact (Nat.lt_floor_add_one (r*((2^k:ℕ):ℝ))).le
  · intro k
    apply (div_le_iff₀ (by positivity)).mpr
    have hf := Nat.floor_le (show 0 ≤ r*((2^k:ℕ):ℝ) by positivity)
    dsimp only [j]
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    linarith

/-- Rational-window event, with both endpoints. -/
def rationalCross (u b : ℝ) : Set (BridgeSpace ℝ) :=
  {ω | ∃ r : ℚ, r ∈ Icc 0 1 ∧ b < sqrt u * motion (r:ℝ) ω - u*(r:ℝ)}

private theorem one_time (u b r : ℝ) (hr : r ∈ Icc 0 1) : ∀ᵐ ω ∂bridgeProb ℝ,
    b < sqrt u * motion r ω - u*r → ω ∈ ⋃ k : ℕ, crosses u b (2^k) := by
  rcases hr.2.eq_or_lt with h | h
  · subst r
    refine ae_of_all _ fun ω hw => mem_iUnion.mpr ⟨0,⟨(0:Fin (2^0)),?_⟩⟩
    simpa [sample] using hw
  · obtain ⟨j,hj⟩ := grid_approaches hr.1 h
    let t (k : ℕ) := ((j k:ℝ)+1)/((2^k:ℕ):ℝ)
    obtain ⟨ns,hns,hconv⟩ := (scalar_sampling_converges hr.1 t (fun k => by dsimp [t]; positivity)
      hj).exists_seq_tendsto_ae
    filter_upwards [hconv] with ω hw
    intro hb
    have hY : Tendsto (fun k => sqrt u*motion (t (ns k)) ω-u*t (ns k)) atTop
        (𝓝 (sqrt u*motion r ω-u*r)) :=
      (tendsto_const_nhds.mul hw).sub (tendsto_const_nhds.mul (hj.comp hns.tendsto_atTop))
    obtain ⟨k,hk⟩ := (hY.eventually (lt_mem_nhds hb)).exists
    exact mem_iUnion.mpr ⟨ns k,j (ns k),hk⟩

/-- Equality of the scalar rational and dyadic crossing events almost
surely, including threshold zero. This is not a pathwise assertion
about uncountably many times. -/
theorem rationalCross_eq (u b : ℝ) : rationalCross u b =ᵐ[bridgeProb ℝ]
    ⋃ k : ℕ, crosses u b (2^k) := by
  have hall : ∀ᵐ ω ∂bridgeProb ℝ, ∀ r : Set.Icc (0:ℚ) 1,
      b < sqrt u*motion (r.val:ℝ) ω-u*(r.val:ℝ) → ω ∈ ⋃ k : ℕ, crosses u b (2^k) := by
    apply ae_all_iff.mpr
    intro r
    have hr : (r.val:ℝ) ∈ Icc 0 1 := ⟨by exact_mod_cast r.prop.1,by exact_mod_cast r.prop.2⟩
    exact one_time u b (r.val:ℝ) hr
  filter_upwards [hall] with ω hw
  apply propext
  constructor
  · rintro ⟨r,hr,h⟩
    exact hw ⟨r,hr⟩ h
  · intro h
    obtain ⟨k,i,hi⟩ := mem_iUnion.mp h
    let r : ℚ := ((i.val:ℚ)+1)/(2^k:ℕ)
    have hr : r ∈ Icc 0 1 := by
      constructor
      · dsimp [r]; positivity
      · apply (div_le_iff₀ (by positivity)).mpr
        rw [one_mul]
        exact_mod_cast (show i.val+1 ≤ 2^k from i.isLt)
    refine ⟨r,hr,?_⟩
    simpa only [r,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,sample] using hi

end HearingTetrahedra.GermFormula.BlockAmplitude
