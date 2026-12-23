import HearingTetrahedra.GermFormula.BlockFreePhysicalSection
import HearingTetrahedra.GermFormula.BlockWallEndpointReweight

/-! # The first and second one-wall fields on the physical optical window

The same proof applies to either normal; no wall-swap compatibility or
ordered-angle extension is assumed. The auxiliary tangent axis is eliminated
before returning to physical endpoint Lebesgue measure.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory ProbabilityTheory Module InnerProductGeometry
open BridgeLaw
open scoped ENNReal InnerProductSpace NNReal

private theorem normalBasis {e : BlockPlane} (he : e≠0) :
    ∃ B : OrthonormalBasis (Fin 2) ℝ BlockPlane, B 0=‖e‖⁻¹ • e := by
  classical
  let u := ‖e‖⁻¹ • e
  let S : Set (Fin 2) := {0}
  let V : Fin 2 → BlockPlane := fun _ => u
  have hu : ‖u‖=1 := by
    have hp := norm_pos_iff.mpr he
    simp only [u,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have horth : Orthonormal ℝ (S.domRestrict V) := by
    rw [orthonormal_iff_ite]
    intro i j
    have h : i=j := Subtype.ext (i.property.trans j.property.symm)
    subst j
    simp [V,Set.domRestrict,hu]
  obtain ⟨B,hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ BlockPlane = Fintype.card (Fin 2) by
      simp [BlockPlane,Coordinates]) horth
  exact ⟨B,hB 0 rfl⟩

private def wallPair (B : OrthonormalBasis (Fin 2) ℝ BlockPlane) (x : BlockPlane) : ℝ×ℝ :=
  (⟪x,B 0⟫_ℝ,⟪x,B 1⟫_ℝ)

private def wallSum (B : OrthonormalBasis (Fin 2) ℝ BlockPlane) (z : ℝ×ℝ) : BlockPlane :=
  z.1 • B 0 + z.2 • B 1

private lemma wallSum_pair (B : OrthonormalBasis (Fin 2) ℝ BlockPlane) (x : BlockPlane) :
    wallSum B (wallPair B x)=x := by
  simpa only [Fin.sum_univ_two,B.repr_apply_apply,wallSum,wallPair,real_inner_comm x] using B.sum_repr x

private lemma axisBelow_iff (N : ℕ) {e : BlockPlane} (he : e≠0) (x : BlockPlane)
    (B : OrthonormalBasis (Fin 2) ℝ BlockPlane) (hB : B 0=‖e‖⁻¹ • e)
    (w : BridgeSpace BlockPlane) :
    wallPathBelow N (wallDistance e x) (fun s => ⟪motion (s:ℝ) w,B 0⟫_ℝ) ↔ ¬zeroHit N e x w := by
  have hp := norm_pos_iff.mpr he
  have idn (z : BlockPlane) : ⟪z,B 0⟫_ℝ = ⟪e,z⟫_ℝ/‖e‖ := by
    rw [hB,real_inner_smul_right,real_inner_comm z e]; ring
  constructor
  · intro h hh
    obtain ⟨q,hq,ht⟩ := hh
    have h0 : 0≤(q:ℝ) := by exact_mod_cast hq.1
    have H := h q hq
    beta_reduce at H
    rw [Real.coe_toNNReal _ h0,idn,wallDistance] at H
    exact (not_lt_of_ge ht) ((div_lt_div_iff_of_pos_right hp).mp H)
  · intro h q hq
    have h0 : 0≤(q:ℝ) := by exact_mod_cast hq.1
    beta_reduce
    rw [Real.coe_toNNReal _ h0,idn,wallDistance,div_lt_div_iff_of_pos_right hp]
    exact lt_of_not_ge (fun hg => h ⟨q,hq,hg⟩)

/-- Fully unbounded nonnegative tests, with the one-wall subdensity in
the original two-dimensional volume (not radial or Gaussian measure). -/
theorem block_wall_cartesian_section (D : PlanarBlock) {n : ℕ} (hn : 0<n)
    {e : BlockPlane} (he : e≠0) (x : BlockPlane) (hxe : 0<⟪e,x⟫_ℝ)
    {g : BlockPlane→ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ w, zeroWallSurvival D n e x (fun z => g z.2) w ∂bridgeProb BlockPlane) =
      ∫⁻ y, gaussDensity (n:ℝ) (x-y) *
        (wallWeight n (wallDistance e x) (wallDistance e (x-y))*g y) := by
  classical
  obtain ⟨B,hB⟩ := normalBasis he
  let b := wallDistance e x
  have hb : 0<b := div_pos hxe (norm_pos_iff.mpr he)
  let G := fun z : ℝ×ℝ => g (x-wallSum B z)
  have hG : Measurable G := hg.comp (measurable_const.sub (by unfold wallSum; fun_prop))
  have h := block_axis_reweight B B.orthonormal hn hb hG
  have idn (z : BlockPlane) : ⟪z,B 0⟫_ℝ = wallDistance e z := by
    rw [hB,real_inner_smul_right,real_inner_comm e z,wallDistance]; ring
  have GG (z : BlockPlane) : G (⟪z,B 0⟫_ℝ,⟪z,B 1⟫_ℝ)=g (x-z) := by
    dsimp only [G]
    change g (x-wallSum B (wallPair B z))=_
    rw [wallSum_pair]
  have hax (w : BridgeSpace BlockPlane) :
      wallPathBelow n b (fun s => ⟪motion (s:ℝ) w,B 0⟫_ℝ) ↔ ¬zeroHit n e x w :=
    axisBelow_iff n he x B hB w
  simp_rw [GG,hax] at h
  let K := fun y : BlockPlane => wallWeight n b (wallDistance e (x-y))*g y
  have hK : Measurable K := ((wallWeight_meas _ _).comp
    (by unfold wallDistance; fun_prop)).mul hg
  calc
    _ = ∫⁻ w, wallWeight n b ⟪motion (n:ℝ) w,B 0⟫_ℝ * g (x-motion (n:ℝ) w)
          ∂bridgeProb BlockPlane := h
    _ = ∫⁻ w, K (x-motion (n:ℝ) w) ∂bridgeProb BlockPlane := by
      apply lintegral_congr
      intro w
      simp [K,idn]
    _ = _ := plane_endpoint_section (Nat.cast_pos.mpr hn) x hK

/-- Both one-wall fields in `BlockFourEndpointLaws`. The output is
valid at every start, not only at almost every start. -/
theorem block_both_wall_optical_sections (D : PlanarBlock) (U : OpticalWindows D)
    {n : ℕ} (hn : 0<n) (x : BlockPlane) {g : BlockPlane→ℝ≥0∞} (hg : Measurable g)
    (hg0 : ∀ y, y∉localEndpoints D U n x → g y=0) :
    (∫⁻ w, zeroWallSurvival D n D.a x (fun z => g z.2) w ∂bridgeProb BlockPlane) =
        (∫⁻ y, ENNReal.ofReal (physicalFirstWall D n x y)*g y) ∧
    (∫⁻ w, zeroWallSurvival D n D.b x (fun z => g z.2) w ∂bridgeProb BlockPlane) =
        (∫⁻ y, ENNReal.ofReal (physicalSecondWall D n x y)*g y) := by
  classical
  by_cases h : ∃ y, y∈localEndpoints D U n x
  · obtain ⟨y₀,hy₀⟩ := h
    have hc₀ : crossingCut D U n x y₀ := hy₀
    rcases hc₀ with ⟨_,_,_,_,hxa,hxb,_,_,_,_⟩
    rw [block_wall_cartesian_section D hn (planar_a_ne D) x hxa hg,
      block_wall_cartesian_section D hn (planar_b_ne D) x hxb hg]
    have idn (e y : BlockPlane) : wallDistance e x-wallDistance e (x-y)=wallDistance e y := by
      simp only [wallDistance,inner_sub_right]; ring
    constructor <;> apply lintegral_congr <;> intro y <;> by_cases hy : y∈localEndpoints D U n x
    · obtain ⟨hA,_⟩ := optical_wall_distance_factors D U n hy
      have hc : crossingCut D U n x y := hy
      rcases hc with ⟨_,_,_,_,_,_,hya,_,_,_⟩
      have hf := (local_three_images_nonneg D U n hn hy).1
      rw [hA,ENNReal.ofReal_mul hf,physicalFreeImage_eq_gauss D n hxa hya]
      simp [gaussDensity,wallWeight,idn,mul_assoc]
    · simp [hg0 y hy]
    · obtain ⟨_,hB⟩ := optical_wall_distance_factors D U n hy
      have hc : crossingCut D U n x y := hy
      rcases hc with ⟨_,_,_,_,_,_,hya,_,_,_⟩
      have hf := (local_three_images_nonneg D U n hn hy).1
      rw [hB,ENNReal.ofReal_mul hf,physicalFreeImage_eq_gauss D n hxa hya]
      simp [gaussDensity,wallWeight,idn,mul_assoc]
    · simp [hg0 y hy]
  · have hg' : ∀ y, g y=0 := fun y => hg0 y (fun hy => h ⟨y,hy⟩)
    simp [zeroWallSurvival,zeroFreeTest,hg']

end HearingTetrahedra.GermFormula.BlockAmplitude
