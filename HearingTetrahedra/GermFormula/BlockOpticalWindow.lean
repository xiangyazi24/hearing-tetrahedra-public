import HearingTetrahedra.GermFormula.BlockAngularMeasurable

/-! # The endpoint law in the optical window

At each starting point the four endpoint measures are subprobabilities.
The signed cancellation is tested only on bounded weights, so the
finite single-wall masses cancel. Equality of resulting measures
then permits arbitrary extended nonnegative tests.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory InnerProductGeometry
open BridgeLaw
open scoped ENNReal RealInnerProductSpace

/-- The retained window of endpoints is measurable. -/
theorem localEndpoints_measurable (D : PlanarBlock) (U : OpticalWindows D)
    (n : ℕ) (x : BlockPlane) : MeasurableSet (localEndpoints D U n x) := by
  simp only [localEndpoints,crossingCut,ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals apply measurableSet_lt <;> (try unfold InnerProductGeometry.angle) <;> fun_prop

/-- The law of the endpoint in the retained window for paths that hit both walls. -/
def physicalJointSection (D : PlanarBlock) (U : OpticalWindows D)
    (n : ℕ) (x : BlockPlane) : Measure BlockPlane :=
  (((bridgeProb BlockPlane).restrict {w | zeroHit n D.a x w ∧ zeroHit n D.b x w}).map
    (fun w => x-motion (n:ℝ) w)).restrict (localEndpoints D U n x)

/-- Integration against the law of the endpoint of paths that hit both walls. -/
theorem jointSection_test (D : PlanarBlock) (U : OpticalWindows D)
    (n : ℕ) (x : BlockPlane) (g : BlockPlane → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, g y ∂physicalJointSection D U n x) =
      ∫⁻ w, zeroEndpointTest D n x
        (fun z => (localEndpoints D U n x).indicator g z.2) w ∂bridgeProb BlockPlane := by
  classical
  have hE : Measurable (fun w : BridgeSpace BlockPlane => x-motion (n:ℝ) w) :=
    measurable_const.sub (measurable_motion _)
  have hS := localEndpoints_measurable D U n x
  have hH : MeasurableSet {w : BridgeSpace BlockPlane |
      zeroHit n D.a x w ∧ zeroHit n D.b x w} :=
    ((zeroHit_set_measurable n D.a).inter (zeroHit_set_measurable n D.b)).preimage
      (measurable_id.prodMk measurable_const)
  unfold physicalJointSection
  rw [← lintegral_indicator hS,lintegral_map (hg.indicator hS) hE,
    ← lintegral_indicator hH]
  apply lintegral_congr
  intro w
  by_cases hh : zeroHit n D.a x w ∧ zeroHit n D.b x w <;>
    simp [zeroEndpointTest,hh,Set.indicator_of_mem,Set.indicator_of_notMem]

/-- The free and one-wall densities are measurable in the endpoint. -/
theorem physicalWalls_measurable (D : PlanarBlock) (n : ℕ) (x : BlockPlane) :
    Measurable (physicalFreeImage D n x) ∧ Measurable (physicalFirstWall D n x) ∧
      Measurable (physicalSecondWall D n x) := by
  have ha : Measurable (fun y : BlockPlane => angle D.wall y) := by
    unfold InnerProductGeometry.angle; fun_prop
  have h (v : BlockPlane → ℝ) (hv : Measurable v) :
      Measurable (fun y => physicalAngularImage D n x y (v y)) := by
    unfold physicalAngularImage
    exact (measurable_const.mul (by fun_prop)).mul (by fun_prop)
  have hF : Measurable (physicalFreeImage D n x) := h _ (measurable_const.sub ha)
  exact ⟨hF,hF.sub (h _ (measurable_const.add ha)),
    hF.sub (h _ ((measurable_const.add ha).sub_const _))⟩

/-- The mass of a one-wall survival section is finite for bounded tests. -/
theorem zeroWallSurvival_lintegral_ne_top (D : PlanarBlock) (n : ℕ) (e x : BlockPlane)
    {G : BlockPlane → ℝ≥0∞} (hG : ∀ y, G y≤1) :
    (∫⁻ w, zeroWallSurvival D n e x (fun z => G z.2) w ∂bridgeProb BlockPlane) ≠ ⊤ := by
  have h : (∫⁻ w, zeroWallSurvival D n e x (fun z => G z.2) w ∂bridgeProb BlockPlane) ≤
      ∫⁻ _ : BridgeSpace BlockPlane, 1 ∂bridgeProb BlockPlane := by
    apply lintegral_mono
    intro w
    unfold zeroWallSurvival zeroFreeTest
    split_ifs
    · simp
    · exact hG _
  exact ne_top_of_le_ne_top (by simp) h

/-- Inclusion and exclusion for the endpoint sections at one starting point. -/
theorem zeroSection_balance (D : PlanarBlock) (n : ℕ) (x : BlockPlane)
    {G : EndpointPair → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ w, zeroEndpointTest D n x G w ∂bridgeProb BlockPlane)+
        (∫⁻ w, zeroWallSurvival D n D.a x G w ∂bridgeProb BlockPlane)+
        (∫⁻ w, zeroWallSurvival D n D.b x G w ∂bridgeProb BlockPlane) =
      (∫⁻ w, zeroFreeTest D n x G w ∂bridgeProb BlockPlane)+
        (∫⁻ w, zeroWedgeSurvival D n x G w ∂bridgeProb BlockPlane) := by
  have hm : Measurable (fun w : BridgeSpace BlockPlane => ((w,x) : BlockThreshold)) :=
    measurable_id.prodMk measurable_const
  have hE : Measurable (fun w => zeroEndpointTest D n x G w) := (blockZeroTest_meas D n G hG).comp hm
  have hA : Measurable (fun w => zeroWallSurvival D n D.a x G w) :=
    (zeroWallSurvival_measurable D n D.a G hG).comp hm
  have hF : Measurable (fun w => zeroFreeTest D n x G w) := (zeroFreeTest_measurable D n G hG).comp hm
  rw [← lintegral_add_left hE,
    ← lintegral_add_left (f := fun w => zeroEndpointTest D n x G w+zeroWallSurvival D n D.a x G w)
      (hE.add hA),
    ← lintegral_add_left hF]
  exact lintegral_congr fun w => zero_joint_hit_balance D n x G w

/-- The optical density is measurable in the endpoint. -/
theorem physicalOpticalImage_section (D : PlanarBlock) (n : ℕ) (x : BlockPlane) :
    Measurable (fun y => physicalOpticalImage D n x y) := by
  have hx : Measurable (fun y : BlockPlane => ((x,y) : EndpointPair)) :=
    measurable_const.prodMk measurable_id
  have h := (physicalOpticalImage_measurable D n).comp hx
  simpa only [Function.comp_def] using h

/-- The two-wall density is measurable in the endpoint. -/
theorem physicalWedgeImage_section (D : PlanarBlock) (n : ℕ) (x : BlockPlane) :
    Measurable (fun y => physicalWedgeImage D n x y) := by
  have hx : Measurable (fun y : BlockPlane => ((x,y) : EndpointPair)) :=
    measurable_const.prodMk measurable_id
  have h := (physicalWedgeImage_measurable D n).comp hx
  simpa only [Function.comp_def] using h

/-- A pointwise identity between one signed and four nonnegative densities, integrated against a test. -/
theorem lintegral_signed_balance {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K A B F W : X → ℝ} (hK : Measurable K) (hA : Measurable A) (hF : Measurable F)
    (hW : Measurable W) {g : X → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ᵐ y ∂μ, (0≤F y ∧ 0≤A y ∧ 0≤B y ∧ 0≤W y) ∧ K y+A y+B y=F y+W y) :
    (∫⁻ y, ENNReal.ofReal (K y)*g y ∂μ)+(∫⁻ y, ENNReal.ofReal (A y)*g y ∂μ)+
        (∫⁻ y, ENNReal.ofReal (B y)*g y ∂μ) =
      (∫⁻ y, ENNReal.ofReal (F y)*g y ∂μ)+(∫⁻ y, ENNReal.ofReal (W y)*g y ∂μ)+
        (∫⁻ y, ENNReal.ofReal (-K y)*g y ∂μ) := by
  have hm {f : X → ℝ} (hf : Measurable f) :
      Measurable (fun y => ENNReal.ofReal (f y)*g y) := hf.ennreal_ofReal.mul hg
  have hadd {f k : X → ℝ≥0∞} (hf : Measurable f) :
      (∫⁻ y, f y ∂μ)+(∫⁻ y, k y ∂μ)=∫⁻ y, (f y+k y) ∂μ := (lintegral_add_left hf k).symm
  rw [hadd (hm hK),
    hadd (f:=fun y => ENNReal.ofReal (K y)*g y+ENNReal.ofReal (A y)*g y) ((hm hK).add (hm hA)),hadd (hm hF),
    hadd (f:=fun y => ENNReal.ofReal (F y)*g y+ENNReal.ofReal (W y)*g y) ((hm hF).add (hm hW))]
  apply lintegral_congr_ae
  filter_upwards [h] with y hy
  have he := signed_image_balance hy.1.1 hy.1.2.2.2 hy.1.2.1 hy.1.2.2.1 hy.2
  simpa only [add_mul] using congrArg (fun e : ℝ≥0∞ => e*g y) he

/-- Exact measure density of the joint-hit section from the four
independently obtained laws. -/
theorem blockJointSection_of_four (h : BlockFourEndpointLaws)
    (D : PlanarBlock) (U : OpticalWindows D) {n : ℕ} (hn : 0<n) :
    ∀ᵐ x : BlockPlane ∂volume, physicalJointSection D U n x =
      (volume.restrict (localEndpoints D U n x)).withDensity
        (fun y => ENNReal.ofReal (physicalOpticalImage D n x y)) := by
  filter_upwards [h D U n hn] with x hx
  obtain ⟨hpos,hL⟩ := hx
  have hS := localEndpoints_measurable D U n x
  have hK := physicalOpticalImage_section D n x
  obtain ⟨mF,mA,-⟩ := physicalWalls_measurable D n x
  refine signed_density_of_bounded_balance (fun y => physicalOpticalImage D n x y) hK ?_
  intro g hg hg₁
  let G := (localEndpoints D U n x).indicator g
  have hG : Measurable G := hg.indicator hS
  have hG₁ (y : BlockPlane) : G y≤1 := Set.indicator_apply_le' (fun _ => hg₁ y) (fun _ => by simp)
  have hG₀ (y : BlockPlane) (hy : y∉localEndpoints D U n x) : G y=0 := Set.indicator_of_notMem hy g
  obtain ⟨hF,hA,hB,hW⟩ := hL G hG hG₀
  have lift (f : BlockPlane → ℝ) : (∫⁻ y, ENNReal.ofReal (f y)*G y) =
      ∫⁻ y in localEndpoints D U n x, ENNReal.ofReal (f y)*g y := by
    rw [← lintegral_indicator hS]
    apply lintegral_congr
    intro y
    by_cases hy : y∈localEndpoints D U n x
    · simp only [G,Set.indicator_of_mem hy]
    · simp only [G,Set.indicator_of_notMem hy,mul_zero]
  rw [lift] at hF hA hB hW
  have hpath := zeroSection_balance D n x (G := fun z => G z.2) (hG.comp measurable_snd)
  have ha := zeroWallSurvival_lintegral_ne_top D n D.a x hG₁
  have hb := zeroWallSurvival_lintegral_ne_top D n D.b x hG₁
  rw [← jointSection_test D U n x g hg,hF,hA,hB,hW] at hpath
  rw [hA] at ha
  rw [hB] at hb
  refine signed_hit_balance ha hb hpath
    (lintegral_signed_balance hK mA mF (physicalWedgeImage_section D n x) hg ?_)
  filter_upwards [hpos,ae_restrict_mem hS] with y hp hy
  exact ⟨hp,local_image_balance D U n hn hy⟩

/-- The endpoint law in the retained window. -/
theorem blockOpticalLaw_of_four (h : BlockFourEndpointLaws) : OpticalBlockLaw := by
  intro D U n hn g hg hg0
  have hsec := blockJointSection_of_four h D U hn
  calc
    _ = ∫⁻ x : BlockPlane, ∫⁻ y, g (x,y) ∂physicalJointSection D U n x := by
      apply lintegral_congr
      intro x
      rw [jointSection_test D U n x (fun y=>g (x,y))
        (hg.comp (measurable_const.prodMk measurable_id))]
      apply lintegral_congr
      intro w
      unfold zeroEndpointTest
      split_ifs with hw
      · by_cases hc : crossingCut D U n x (x-motion (n:ℝ) w)
        · simp [localEndpoints,hc]
        · simp [localEndpoints,hc,hg0 (x,x-motion (n:ℝ) w) hc]
      · rfl
    _ = ∫⁻ x : BlockPlane, ∫⁻ y in localEndpoints D U n x,
        g (x,y)*ENNReal.ofReal (physicalOpticalImage D n x y) := by
      apply lintegral_congr_ae
      filter_upwards [hsec] with x hx
      have hK : Measurable (fun y => ENNReal.ofReal (physicalOpticalImage D n x y)) :=
        (physicalOpticalImage_section D n x).ennreal_ofReal
      have hgx : Measurable (fun y => g (x,y)) := hg.comp (measurable_const.prodMk measurable_id)
      rw [hx,lintegral_withDensity_eq_lintegral_mul _ hK hgx]
      exact lintegral_congr fun y => mul_comm _ _
    _ = _ := by
      rw [← lintegral_indicator (blockWedge_measurable D)]
      apply lintegral_congr
      intro x
      rw [← lintegral_indicator (localEndpoints_measurable D U n x)]
      by_cases hx : x∈blockWedge D
      · simp only [Set.indicator_of_mem hx]
        rw [← lintegral_indicator (blockWedge_measurable D)]
        apply lintegral_congr
        intro y
        by_cases hy : y∈localEndpoints D U n x
        · have hy' : y∈blockWedge D := by
            rcases hy with ⟨_,_,_,_,_,_,ha,hb,_,_⟩
            exact ⟨ha,hb⟩
          simp [hy,hy',physicalOpticalImage]
        · have hz := hg0 (x,y) hy
          simp only [Set.indicator_of_notMem hy]
          exact (Set.indicator_apply_eq_zero.mpr fun _ => by simp only [hz,zero_mul]).symm
      · simp only [Set.indicator_of_notMem hx]
        rw [← lintegral_zero]
        apply lintegral_congr
        intro y
        have hy : y∉localEndpoints D U n x := by
          intro hc
          rcases hc with ⟨_,_,_,_,ha,hb,_,_,_,_⟩
          exact hx ⟨ha,hb⟩
        simp [hy]

/-- The final public kernel limit, once the four finite-time
densities are identified. -/
theorem planarKernelLimit_of_blockFour (h : BlockFourEndpointLaws) :
    PlanarKernelLimit :=
  planarKernelLimit_of_opticalBlockLaw (blockOpticalLaw_of_four h)

end HearingTetrahedra.GermFormula.BlockAmplitude
