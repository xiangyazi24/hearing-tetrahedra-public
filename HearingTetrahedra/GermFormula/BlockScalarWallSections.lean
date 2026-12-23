import HearingTetrahedra.GermFormula.BlockWallEndpointTest
import HearingTetrahedra.GermFormula.BlockRationalGrid

/-! # Borel endpoint sections of rational-time scalar survival

A representative need not be continuous. Stochastic continuity gives a
subsequence at each rational time; the fixed-time Gaussian law removes
ties by a countable union. This does not discard a first hitting time.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Filter Set MeasureTheory ProbabilityTheory BridgeLaw
open scoped ENNReal Topology BigOperators

/-- A scalar endpoint at physical time T has the free heat law. -/
theorem scalar_endpoint_heatLaw {T : ℝ} (hT : 0<T) :
    (bridgeProb ℝ).map (motion T) = gaussMeasure ℝ T := by
  have := isProbabilityMeasure_gaussMeasure (V:=ℝ) hT
  have eqf : motion (V:=ℝ) T = (Function.eval (0:Fin 1)) ∘ elapsedIncrement T 1 := by
    funext w
    simp [elapsedIncrement,Function.eval,motion_zero]
  rw [eqf,← Measure.map_map (measurable_pi_apply _) (measurable_elapsedIncrement _ _),
    map_elapsedIncrement hT, (measurePreserving_eval (fun _ : Fin 1 => gaussMeasure ℝ T) 0).map_eq]

private theorem endpoint_ne_level {T : ℝ} (hT : 0<T) (b : ℝ) :
    ∀ᵐ w ∂bridgeProb ℝ, motion T w ≠ b := by
  have hl : (bridgeProb ℝ).map (motion T) {b} = 0 := by
    rw [scalar_endpoint_heatLaw hT]
    simp [gaussMeasure,withDensity_apply _ (measurableSet_singleton b)]
  rw [Measure.map_apply (measurable_motion _) (measurableSet_singleton _)] at hl
  have e : {w : BridgeSpace ℝ | ¬motion T w ≠ b} = motion T ⁻¹' {b} := by
    ext w
    simp
  rw [ae_iff,e]
  exact hl

private def sampleDate (N k : ℕ) (i : Fin (2^k)) : ℝ :=
  ((i:ℝ)+1)*((N:ℝ)/((2^k:ℕ):ℝ))

private def meshBelow (N k : ℕ) (b : ℝ) (w : BridgeSpace ℝ) : Prop :=
  ∀ i : Fin (2^k), motion (sampleDate N k i) w ≤ b

private theorem meshBelow_mono (N : ℕ) (b : ℝ) (w : BridgeSpace ℝ) :
    Antitone (fun k => {_z : Unit | meshBelow N k b w}) := by
  apply antitone_nat_of_succ_le
  intro k z hz i
  let j : Fin (2^(k+1)) := ⟨i.val*2+1,by have hi := i.isLt; rw [pow_succ]; omega⟩
  have he : sampleDate N (k+1) j=sampleDate N k i := by
    dsimp [sampleDate,j]
    rw [pow_succ]; push_cast; field_simp; ring
  simpa only [he] using hz j

private theorem normal_mesh_approaches {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∃ j : (k : ℕ) → Fin (2^k),
      Tendsto (fun k => ((j k:ℝ)+1)/((2^k:ℕ):ℝ)) atTop (𝓝 r) := by
  let j (k : ℕ) : Fin (2^k) := ⟨⌊r*((2^k:ℕ):ℝ)⌋₊,(Nat.floor_lt (by positivity)).mpr
    (mul_lt_of_lt_one_left (show 0 < ((2^k:ℕ):ℝ) by positivity) hr1)⟩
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

/-- Survival at every rational time of the positive window; both ends included. -/
def rationalWallBelow (N : ℕ) (b : ℝ) (w : BridgeSpace ℝ) : Prop :=
  ∀ q : ℚ, q ∈ Icc 0 (N:ℚ) → motion (q:ℝ) w < b

/-- The weak dyadic meshes recover the strict rational event
almost surely at every strictly positive starting distance. -/
theorem scalar_wall_rational_grids {N : ℕ} (hN : 0<N) {b : ℝ} (hb : 0<b) :
    ∀ᵐ w ∂bridgeProb ℝ, rationalWallBelow N b w ↔ ∀ k, meshBelow N k b w := by
  have hp : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have one (q : Icc (0:ℚ) N) : ∀ᵐ w ∂bridgeProb ℝ,
      (∀ k, meshBelow N k b w) → motion (q.val:ℝ) w < b := by
    let r : ℝ := q.val
    have hr : 0 ≤ r := show (0:ℝ) ≤ (q.val:ℝ) by exact_mod_cast q.prop.1
    have hr' : r ≤ N := show (q.val:ℝ) ≤ (N:ℝ) by exact_mod_cast q.prop.2
    rcases hr.eq_or_lt with he | hpos
    · have h0 : (q.val:ℝ)=0 := he.symm
      exact ae_of_all _ fun w _ => by simpa [h0,motion_zero] using hb
    have htie := endpoint_ne_level hpos b
    rcases hr'.eq_or_lt with ht | ht
    · have htime : sampleDate N 0 (0:Fin (2^0))=r := by simp [sampleDate,ht]
      filter_upwards [htie] with w hw
      intro hh
      have h0 : motion (sampleDate N 0 (0:Fin (2^0))) w ≤ b := hh 0 (0:Fin (2^0))
      rw [htime] at h0
      exact lt_of_le_of_ne h0 hw
    · obtain ⟨j,hj⟩ := normal_mesh_approaches (div_nonneg hr hp.le) ((div_lt_one hp).mpr ht)
      let s := fun k => sampleDate N k (j k)
      have hs : Tendsto s atTop (𝓝 r) := by
        have he : (r/(N:ℝ))*(N:ℝ)=r := div_mul_cancel₀ _ hp.ne'
        convert hj.mul_const (N:ℝ) using 1
        · funext k; dsimp [s,sampleDate]; ring
        · exact congrArg _ he.symm
      obtain ⟨ns,_,hc⟩ := (scalar_sampling_converges hr s
        (fun k => by dsimp [s,sampleDate]; positivity) hs).exists_seq_tendsto_ae
      filter_upwards [htie,hc] with w hw hw'
      intro hh
      exact lt_of_le_of_ne (le_of_tendsto hw' (Eventually.of_forall fun k =>
        hh (ns k) (j (ns k)))) hw
  have ha := ae_all_iff.mpr one
  filter_upwards [ha] with w hw
  constructor
  · intro h k i
    let q : ℚ := ((i.val:ℚ)+1)*((N:ℚ)/((2^k:ℕ):ℚ))
    have hl : ((i.val:ℚ)+1) ≤ (2^k:ℕ) := by exact_mod_cast i.isLt
    have hq : q ∈ Icc 0 (N:ℚ) := by
      refine ⟨by dsimp [q]; positivity,?_⟩
      dsimp only [q]
      calc
        _ ≤ ((2^k:ℕ):ℚ)*((N:ℚ)/((2^k:ℕ):ℚ)) :=
          mul_le_mul_of_nonneg_right hl (by positivity)
        _ = N := by field_simp
    have htime : (q:ℝ)=sampleDate N k i := by simp [q,sampleDate]
    exact (htime ▸ h q hq).le
  · intro h q hq
    exact hw ⟨q,hq⟩ h

open scoped Classical in
private theorem markProduct_eq (N k : ℕ) (b : ℝ) (w : BridgeSpace ℝ) :
    (∏ i : Fin (2^k), safeMark b (motion (sampleDate N k i) w)) =
      if meshBelow N k b w then 1 else 0 := by
  classical
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ => Set.indicator_of_mem (show motion (sampleDate N k i) w ∈ Iic b from h i) _
  · obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem (show motion (sampleDate N k i) w ∉ Iic b from hi) _)

open scoped Classical in
/-- The reflected heat density gives the rational survival sublaw,
not only the total survival mass, for every bounded endpoint observation. -/
theorem scalar_wall_endpoint_section {N : ℕ} (hN : 0<N) {b : ℝ} (hb : 0<b)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) (hF1 : ∀ z, F z≤1) :
    (∫⁻ w, if rationalWallBelow N b w then F (motion N w) else 0 ∂bridgeProb ℝ) =
    ∫⁻ x in Iic b, ENNReal.ofReal (gaussKernel (N:ℝ) x-gaussKernel (N:ℝ) (2*b-x))*F x := by
  classical
  let X (k : ℕ) (w : BridgeSpace ℝ) :=
    (∏ i : Fin (2^k), safeMark b (motion (sampleDate N k i) w)) * F (motion N w)
  have hm (k : ℕ) : Measurable (X k) :=
    (Finset.measurable_prod _ (fun i _ =>
      (measurable_const.indicator measurableSet_Iic).comp (measurable_motion _))).mul
        (hF.comp (measurable_motion _))
  have hl : Tendsto (fun k => ∫⁻ w, X k w ∂bridgeProb ℝ) atTop
      (𝓝 (∫⁻ w, if rationalWallBelow N b w then F (motion N w) else 0 ∂bridgeProb ℝ)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ : BridgeSpace ℝ => 1) hm
    · intro k
      exact ae_of_all _ fun w => by
        dsimp only [X]
        rw [markProduct_eq]
        split_ifs <;> simp [hF1]
    · simp
    · filter_upwards [scalar_wall_rational_grids hN hb] with w hw
      by_cases H : rationalWallBelow N b w
      · apply tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
        simp [H,X,markProduct_eq,hw.mp H k]
      · obtain ⟨k,hk⟩ := not_forall.mp (fun h => H (hw.mpr h))
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop k] with j hj
        have hnj : ¬meshBelow N j b w := fun h => hk (meshBelow_mono N b w hj (show () ∈ _ from h))
        simp [H,X,markProduct_eq,hnj]
  exact tendsto_nhds_unique hl (block_dyadic_wall_endpoint (Nat.cast_pos.mpr hN) hb.le hF hF1)

end HearingTetrahedra.GermFormula.BlockAmplitude
