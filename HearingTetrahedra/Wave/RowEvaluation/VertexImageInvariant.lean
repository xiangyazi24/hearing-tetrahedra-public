import HearingTetrahedra.Wave.ImageEvaluation.GroupUnfolding
import HearingTetrahedra.Wave.RowEvaluation.BandMarks
import HearingTetrahedra.Wave.RowEvaluation.RemainderBalls
import HearingTetrahedra.Wave.RowEvaluation.VertexImageChart

/-!
# Marks on contacts in a chain of signed groups

The invariant-weight identity for chains whose gaps and marks are described by arbitrary finite
reflection groups, with any number of faces at a mark. It covers the balls of the image models
and the balls about product vertices.
-/

noncomputable section

open MeasureTheory Set Function TopologicalSpace
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.LocalModel

namespace HearingTetrahedra.Wave.RowEvaluation

variable {m : ℕ} {v : Fin 4 → Point}

/-- **The ball about a product vertex.** If the face `i` is orthogonal to the faces `k` and `l`,
and these two meet at angle `π / (n + 1)`, then a ball about the vertex opposite the fourth face
is a ball of the group of the cut wedge. -/
theorem exists_vertex_groupBall (hv : AffineIndependent ℝ v) {i j k l : Fin 4} (hij : i ≠ j)
    (hkj : k ≠ j) (hlj : l ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) {n : ℕ} (hn : 1 ≤ n)
    (h1 : TetraGram.dihedral v i k = Real.pi / 2) (h2 : TetraGram.dihedral v i l = Real.pi / 2)
    (h3 : TetraGram.dihedral v k l = Real.pi / (n + 1)) :
    ∃ R > 0, ∃ e : Point ≃ᵃⁱ[ℝ] Point, GroupBall v (v j) R {i, k, l} (productImages n) e := by
  obtain ⟨hJ, e, h⟩ := exists_vertex_chartAt hv hij hkj hlj hik hil hkl hn h1 h2 h3
  have hopen : IsOpen (offFaces v (contactFaces v (v j))) := by
    have h4 : offFaces v (contactFaces v (v j)) =
        ⋂ a ∈ (contactFaces v (v j))ᶜ, {x | 0 < bary v a x} := by
      ext x
      simp only [mem_iInter, Finset.mem_compl]
      rfl
    rw [h4]
    exact isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (continuous_bary a)
  have hmem : v j ∈ offFaces v (contactFaces v (v j)) := by
    intro a ha
    have h5 : bary v a (v j) ≠ 0 := by simpa [contactFaces] using ha
    rw [bary_vertex v hv] at h5 ⊢
    by_cases haj : a = j
    · simp [haj]
    · simp [haj] at h5
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hopen (v j) hmem
  have hagree : (tetrahedronInterior v : Set Point) ∩ Metric.ball (v j) R =
      e ⁻¹' (productImages n).chamber ∩ Metric.ball (v j) R := by
    have h6 := congrArg (· ∩ Metric.ball (v j) R) h.agree
    simpa only [inter_assoc, inter_eq_self_of_subset_right hball] using h6
  have hcentre : ∀ a ∈ ({i, k, l} : Finset (Fin 4)), bary v a (v j) = 0 := by
    intro a ha
    rw [← hJ] at ha
    simpa [contactFaces] using ha
  have hclear : ∀ a ∉ ({i, k, l} : Finset (Fin 4)), ∀ x ∈ Metric.ball (v j) R,
      0 < bary v a x := by
    intro a ha x hx
    rw [← hJ] at ha
    exact hball hx a ha
  exact ⟨R, hR, e, ⟨_, h.isChamber⟩, productImages_sign_eq_det n, hcentre, hclear, hagree, hJ ▸ h.motions, regular_placedGap h.isChamber e,
    fun B C hC r hr hCr => sameWaves_placedGap B h.isChamber e Metric.isOpen_ball hagree hC hr hCr⟩

private theorem det_imageMotion (I : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point) (g : I.Element) :
    LinearMap.det (imageMotion I e g).linearIsometryEquiv.toLinearEquiv.toLinearMap =
      LinearMap.det (I.action g).toLinearEquiv.toLinearMap := by
  have h : (imageMotion I e g).linearIsometryEquiv.toLinearEquiv.toLinearMap =
      (e.linearIsometryEquiv.toLinearEquiv.symm : Point →ₗ[ℝ] Point) ∘ₗ
        (I.action g).toLinearEquiv.toLinearMap ∘ₗ
          (e.linearIsometryEquiv.toLinearEquiv : Point →ₗ[ℝ] Point) := rfl
  rw [h]
  have h2 := LinearMap.det_conj (I.action g).toLinearEquiv.toLinearMap
    e.linearIsometryEquiv.toLinearEquiv.symm
  rwa [LinearEquiv.symm_symm] at h2

private theorem imageMotion_apply' (I : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point) (g : I.Element)
    (x : Point) : imageMotion I e g x = e.symm (I.action g (e x)) := rfl

private theorem imageMotion_mul_apply (I : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point)
    (g g' : I.Element) (x : Point) :
    imageMotion I e (g * g') x = imageMotion I e g (imageMotion I e g' x) := by
  simp only [imageMotion_apply', map_mul, AffineIsometryEquiv.apply_symm_apply]
  rfl

private theorem measurePreserving_motion (G : Point ≃ᵃⁱ[ℝ] Point) : MeasurePreserving G := by
  have h : (G : Point → Point) = (fun y => y + G 0) ∘ G.linearIsometryEquiv := by
    funext x
    simpa using G.map_vadd 0 x
  rw [h]
  exact (measurePreserving_add_right volume (G 0)).comp G.linearIsometryEquiv.measurePreserving

/-- Almost every point is moved into the placed chamber by exactly one element. -/
private theorem ae_sum_indicator_group {I : ImageGroup} {U : Opens Point} (hC : IsChamber I U)
    (f : Point ≃ᵃⁱ[ℝ] Point) :
    ∀ᵐ x : Point, ∑ g : I.Element,
      (f ⁻¹' I.chamber).indicator (fun _ => (1 : ℂ)) (imageMotion I f g x) = 1 := by
  classical
  have hf : MeasurePreserving f := measurePreserving_motion f
  filter_upwards [hf.quasiMeasurePreserving.ae hC.unique_image] with x ⟨g₀, hg⟩
  have h3 (g : I.Element) : imageMotion I f g x ∈ f ⁻¹' I.chamber ↔ g = g₀ := by
    have h4 : f (imageMotion I f g x) = I.action g (f x) := by
      rw [imageMotion_apply', AffineIsometryEquiv.apply_symm_apply]
    rw [mem_preimage, h4, hC.chamber]
    exact hg g
  simp only [indicator_apply, h3, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Almost every tuple is moved into the product of the chambers by exactly one choice. -/
private theorem ae_sum_indicator_pi_group {G : Fin (m + 1) → ImageGroup}
    (hG : ∀ l, ∃ U : Opens Point, IsChamber (G l) U) (f : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) :
    ∀ᵐ x : Fin (m + 1) → Point, ∑ g : ∀ l, (G l).Element,
      (univ.pi fun l => f l ⁻¹' (G l).chamber).indicator (fun _ => (1 : ℂ))
        (fun l => imageMotion (G l) (f l) (g l) (x l)) = 1 := by
  classical
  have h3 : ∀ᵐ x : Fin (m + 1) → Point, ∀ l, ∑ g : (G l).Element,
      (f l ⁻¹' (G l).chamber).indicator (fun _ => (1 : ℂ))
        (imageMotion (G l) (f l) g (x l)) = 1 := by
    refine ae_all_iff.mpr fun l => ?_
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin (m + 1) => (volume : Measure Point))
      l).ae (ae_sum_indicator_group (hG l).choose_spec (f l))
  filter_upwards [h3] with x hx
  have h4 (g : ∀ l, (G l).Element) :
      (univ.pi fun l => f l ⁻¹' (G l).chamber).indicator (fun _ => (1 : ℂ))
          (fun l => imageMotion (G l) (f l) (g l) (x l)) =
        ∏ l, (f l ⁻¹' (G l).chamber).indicator (fun _ => (1 : ℂ))
          (imageMotion (G l) (f l) (g l) (x l)) := by
    by_cases h5 : (fun l => imageMotion (G l) (f l) (g l) (x l)) ∈
        univ.pi fun l => f l ⁻¹' (G l).chamber
    · rw [indicator_of_mem h5]
      exact (Finset.prod_eq_one fun l _ => indicator_of_mem (h5 l trivial) _).symm
    · obtain ⟨l, hl⟩ : ∃ l, imageMotion (G l) (f l) (g l) (x l) ∉
          f l ⁻¹' (G l).chamber := by
        by_contra h6
        push Not at h6
        exact h5 fun l _ => h6 l
      rw [indicator_of_notMem h5]
      exact (Finset.prod_eq_zero (Finset.mem_univ l) (indicator_of_notMem hl _)).symm
  simp only [h4]
  rw [← Fintype.prod_sum fun l (g : (G l).Element) =>
    (f l ⁻¹' (G l).chamber).indicator (fun _ => (1 : ℂ))
      (imageMotion (G l) (f l) g (x l))]
  exact Finset.prod_eq_one fun l _ => hx l

private theorem integrable_shell (k : ℝ) :
    Integrable fun ξ : Point => ((1 + (k - ‖ξ‖) ^ 2) ^ 3)⁻¹ := by
  refine (integrable_sixth_decay.const_mul ((2 * (1 + k ^ 2)) ^ 3)).mono'
    (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun ξ => ?_)
  · exact ((continuous_const.add ((continuous_const.sub continuous_norm).pow 2)).pow 3).inv₀
      fun ξ => pow_ne_zero 3 (by positivity : (0 : ℝ) < 1 + (k - ‖ξ‖) ^ 2).ne'
  · rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    nlinarith [sq_nonneg (‖ξ‖ - 2 * k), sq_nonneg (k - ‖ξ‖), sq_nonneg (k * (k - ‖ξ‖)),
      sq_nonneg k]

/-- The integrand of a chain of free waves on frequencies and positions. -/
private def chainDensity (N : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (u : MarkedPoint m → ℂ) (k : ℝ)
    (p : (Fin (m + 1) → Point) × (Fin (m + 1) → Point)) : ℂ :=
  (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * planeWave (p.1 j) (gapVector N p.2 j)) *
    delayTransform u (fun j => k - ‖p.1 j‖) p.2

private theorem integrable_chainDensity (N : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    {u : MarkedPoint m → ℂ} (hu : JointTest u) (k : ℝ) :
    Integrable (chainDensity N u k) (volume.prod volume) := by
  classical
  obtain ⟨C, hC, hb⟩ := delayTransform_decay hu 3
  let S : Set (Fin (m + 1) → Point) := Prod.fst '' tsupport u
  have hS : IsCompact S := hu.2.isCompact.image continuous_fst
  let c : ℝ := ‖(((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹‖
  have hA : Integrable fun ξ : Fin (m + 1) → Point =>
      c ^ (m + 1) * C * ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ 3)⁻¹ :=
    (Integrable.fintype_prod fun _ : Fin (m + 1) => integrable_shell k).const_mul _
  have hB : Integrable (S.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_lt_top.ne)
  refine (hA.mul_prod hB).mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun p => ?_)
  · refine Continuous.mul (continuous_finsetProd _ fun j _ => continuous_const.mul ?_) ?_
    · have h1 : Continuous fun p : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
          gapVector N p.2 j :=
        ((N j).continuous.comp ((continuous_apply (j + 1)).comp continuous_snd)).sub
          ((continuous_apply j).comp continuous_snd)
      unfold planeWave
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (((continuous_apply j).comp continuous_fst).inner h1)))
    · exact (continuous_delayTransform hu).comp (f := fun p :
        (Fin (m + 1) → Point) × (Fin (m + 1) → Point) => (fun j => k - ‖p.1 j‖, p.2))
        (by fun_prop)
  · by_cases hx : p.2 ∈ S
    · rw [indicator_of_mem hx, mul_one, chainDensity, norm_mul, norm_prod]
      have h1 (j : Fin (m + 1)) : ‖(((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ *
          planeWave (p.1 j) (gapVector N p.2 j)‖ = c := by
        rw [norm_mul, planeWave, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb _ _) (by positivity)
    · have h0 : delayTransform u (fun j => k - ‖p.1 j‖) p.2 = 0 := by
        have h2 (s : Fin (m + 1) → ℝ) : u (p.2, s) = 0 := by
          by_contra h
          exact hx ⟨(p.2, s), subset_tsupport _ h, rfl⟩
        rw [delayTransform]
        simp only [h2, zero_mul, integral_zero]
      rw [indicator_of_notMem hx, mul_zero, chainDensity, h0, mul_zero, norm_zero]

private theorem weight_motion {u : MarkedPoint m → ℂ} (H : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    (hinv : ∀ l, ∀ z : MarkedPoint m, u (update z.1 l (H l (z.1 l)), z.2) = u z)
    (x : Fin (m + 1) → Point) (s : Fin (m + 1) → ℝ) :
    u (fun l => H l (x l), s) = u (x, s) := by
  classical
  have h (A : Finset (Fin (m + 1))) : u (fun l => if l ∈ A then H l (x l) else x l, s) =
      u (x, s) := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert a A ha ih =>
      have h1 : (fun l => if l ∈ insert a A then H l (x l) else x l) =
          update (fun l => if l ∈ A then H l (x l) else x l) a
            (H a ((fun l => if l ∈ A then H l (x l) else x l) a)) := by
        funext l
        by_cases hl : l = a
        · subst hl
          simp [ha]
        · simp [Finset.mem_insert, hl]
      rw [h1]
      exact (hinv a (fun l => if l ∈ A then H l (x l) else x l, s)).trans ih
  simpa using h Finset.univ

/-- The motions of all marks and frequencies at once preserve the chain density. -/
private theorem chainDensity_motion (N H : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    {u : MarkedPoint m → ℂ}
    (hinv : ∀ l, ∀ z : MarkedPoint m, u (update z.1 l (H l (z.1 l)), z.2) = u z)
    {N' : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}
    (hN : ∀ j y, H j (N' j y) = N j (H (j + 1) y)) (k : ℝ)
    (p : (Fin (m + 1) → Point) × (Fin (m + 1) → Point)) :
    chainDensity N u k (fun j => (H j).linearIsometryEquiv (p.1 j), fun j => H j (p.2 j)) =
      chainDensity N' u k p := by
  have h1 (j : Fin (m + 1)) : gapVector N (fun l => H l (p.2 l)) j =
      (H j).linearIsometryEquiv (gapVector N' p.2 j) := by
    have h2 : (H j).linearIsometryEquiv (N' j (p.2 (j + 1)) - p.2 j) =
        H j (N' j (p.2 (j + 1))) - H j (p.2 j) := (H j).map_vsub _ _
    rw [gapVector, gapVector, h2, hN]
  have h3 : delayTransform u (fun j => k - ‖p.1 j‖) (fun l => H l (p.2 l)) =
      delayTransform u (fun j => k - ‖p.1 j‖) p.2 := by
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    change u (fun l => H l (p.2 l), s) * _ = u (p.2, s) * _
    rw [weight_motion H hinv]
  simp only [chainDensity, LinearIsometryEquiv.norm_map, h1, h3, planeWave,
    LinearIsometryEquiv.inner_map_map]

/-- The integral of the chain density over the positions in a set. -/
private def cutMass (N : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (u : MarkedPoint m → ℂ) (k : ℝ)
    (S : Set (Fin (m + 1) → Point)) : ℂ :=
  ∫ z, S.indicator (fun _ => (1 : ℂ)) z.2 * chainDensity N u k z ∂(volume.prod volume)

private theorem integrable_cut {N : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point} {u : MarkedPoint m → ℂ}
    (hu : JointTest u) (k : ℝ) {S : Set (Fin (m + 1) → Point)} (hS : MeasurableSet S) :
    Integrable (fun z => S.indicator (fun _ => (1 : ℂ)) z.2 * chainDensity N u k z)
      (volume.prod volume) := by
  classical
  refine ((integrable_chainDensity N hu k).indicator (measurable_snd hS)).congr
    (ae_of_all _ fun z => ?_)
  simp only [indicator_apply, mem_preimage, ite_mul, one_mul, zero_mul]

/-- The unfolded term of one choice of group elements, when the restriction to the chambers is the
indicator of a set on the support of the weight. -/
private theorem unfoldedTrace_eq_cutMass (I : Fin (m + 1) → ImageGroup)
    (e : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (γ : ∀ j, (I j).Element) {u : MarkedPoint m → ℂ}
    (hu : JointTest u) (k : ℝ) {S : Set (Fin (m + 1) → Point)} (hS : MeasurableSet S)
    (hcut : ∀ x s, u (x, s) ≠ 0 → chamberCut I e x = S.indicator (fun _ => (1 : ℂ)) x) :
    unfoldedTrace I e γ u k =
      (1 / (2 * Real.pi) : ℂ) * cutMass (chainMotion I e γ) u k S := by
  let Rl (j : Fin (m + 1)) : Point ≃ₗᵢ[ℝ] Point := (e j).linearIsometryEquiv
  let E : (Fin (m + 1) → Point) ≃ᵐ (Fin (m + 1) → Point) :=
    MeasurableEquiv.piCongrRight fun j => (Rl j).toHomeomorph.toMeasurableEquiv
  have hE : MeasurePreserving E := volume_preserving_pi fun j => (Rl j).measurePreserving
  have hEa (ξ : Fin (m + 1) → Point) (j) : E ξ j = Rl j (ξ j) := rfl
  rw [unfoldedTrace]
  congr 1
  rw [cutMass, integral_prod _ (integrable_cut hu k hS), ← hE.integral_comp E.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  have h1 (j : Fin (m + 1)) :
      planeWave (Rl j (ξ j)) ((I j).action (γ j) (e j (x (j + 1))) - e j (x j)) =
        planeWave (ξ j) (gapVector (chainMotion I e γ) x j) := by
    have h2 : (I j).action (γ j) (e j (x (j + 1))) - e j (x j) =
        Rl j (gapVector (chainMotion I e γ) x j) := by
      have h3 : Rl j (chainMotion I e γ j (x (j + 1)) - x j) =
          e j (chainMotion I e γ j (x (j + 1))) - e j (x j) := (e j).map_vsub _ _
      rw [gapVector, h3, chainMotion, imageMotion_apply', AffineIsometryEquiv.apply_symm_apply]
    rw [h2, planeWave, planeWave, LinearIsometryEquiv.inner_map_map]
  simp only [hEa, h1, LinearIsometryEquiv.norm_map, chainDensity]
  by_cases hx : ∃ s, u (x, s) ≠ 0
  · obtain ⟨s, hs⟩ := hx
    rw [hcut x s hs, mul_assoc]
  · push Not at hx
    have h3 : delayTransform u (fun j => k - ‖ξ j‖) x = 0 := by
      rw [delayTransform]
      simp only [hx, zero_mul, integral_zero]
    rw [h3, mul_zero, mul_zero, mul_zero]

/-- A motion of all marks that keeps the weight changes the motions of the gaps. -/
private theorem cutMass_motion {N N' H : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point} {u : MarkedPoint m → ℂ}
    (hinv : ∀ l, ∀ z : MarkedPoint m, u (update z.1 l (H l (z.1 l)), z.2) = u z)
    (hN : ∀ j y, H j (N' j y) = N j (H (j + 1) y)) (k : ℝ) (S : Set (Fin (m + 1) → Point)) :
    (∫ z : (Fin (m + 1) → Point) × (Fin (m + 1) → Point),
      S.indicator (fun _ => (1 : ℂ)) (fun l => H l (z.2 l)) * chainDensity N' u k z
        ∂(volume.prod volume)) = cutMass N u k S := by
  let E1 : (Fin (m + 1) → Point) ≃ᵐ (Fin (m + 1) → Point) :=
    MeasurableEquiv.piCongrRight fun j =>
      (H j).linearIsometryEquiv.toHomeomorph.toMeasurableEquiv
  let E2 : (Fin (m + 1) → Point) ≃ᵐ (Fin (m + 1) → Point) :=
    MeasurableEquiv.piCongrRight fun j => (H j).toHomeomorph.toMeasurableEquiv
  have hE1 : MeasurePreserving E1 :=
    volume_preserving_pi fun j => (H j).linearIsometryEquiv.measurePreserving
  have hE2 : MeasurePreserving E2 := volume_preserving_pi fun j => measurePreserving_motion (H j)
  have hE : MeasurePreserving (E1.prodCongr E2) (volume.prod volume) (volume.prod volume) :=
    hE1.prod hE2
  rw [cutMass, ← hE.integral_comp (E1.prodCongr E2).measurableEmbedding
    (fun z => S.indicator (fun _ => (1 : ℂ)) z.2 * chainDensity N u k z)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h2 : (E1.prodCongr E2) z =
      (fun j => (H j).linearIsometryEquiv (z.1 j), fun j => H j (z.2 j)) := rfl
  have h3 := chainDensity_motion N H hinv hN k z
  simp only [h2, h3]

/-- If almost every tuple of positions is moved into the set by exactly one choice of the motions
of the marks, then the chain over all of space is the sum of the restricted ones. -/
private theorem freeChain_eq_sum_cutMass {ι : Type*} [Fintype ι]
    (H : ι → Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) {N : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}
    (N' : ι → Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) {u : MarkedPoint m → ℂ} (hu : JointTest u)
    (hinv : ∀ g l, ∀ z : MarkedPoint m, u (update z.1 l (H g l (z.1 l)), z.2) = u z)
    (hN : ∀ g j y, H g j (N j y) = N' g j (H g (j + 1) y)) (k : ℝ)
    {S : Set (Fin (m + 1) → Point)} (hS : MeasurableSet S)
    (hone : ∀ᵐ x : Fin (m + 1) → Point,
      ∑ g, S.indicator (fun _ => (1 : ℂ)) (fun l => H g l (x l)) = 1) :
    freeChain N u k = (1 / (2 * Real.pi) : ℂ) * ∑ g, cutMass (N' g) u k S := by
  have h1 : freeChain N u k =
      (1 / (2 * Real.pi) : ℂ) * ∫ z, chainDensity N u k z ∂(volume.prod volume) := by
    rw [freeChain, integral_prod _ (integrable_chainDensity N hu k)]
    rfl
  have hmeas (g : ι) :
      MeasurableSet ((fun x : Fin (m + 1) → Point => fun l => H g l (x l)) ⁻¹' S) :=
    (measurable_pi_lambda _ fun l =>
      ((H g l).continuous.measurable.comp (measurable_pi_apply l))) hS
  have h7 (g : ι) : Integrable
      (fun z => S.indicator (fun _ => (1 : ℂ)) (fun l => H g l (z.2 l)) * chainDensity N u k z)
      (volume.prod volume) := integrable_cut hu k (hmeas g)
  have h8 : (∫ z, chainDensity N u k z ∂(volume.prod volume)) = ∑ g, cutMass (N' g) u k S := by
    rw [Finset.sum_congr rfl fun g _ => (cutMass_motion (hinv g) (hN g) k S).symm,
      ← integral_finsetSum _ fun g _ => h7 g]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hone] with z hz
    rw [← Finset.sum_mul, hz, one_mul]
  rw [h1, h8]

/-- The restriction of the marks to the chambers of two adjacent gaps, when both gaps see the
same domain at every mark. -/
private theorem chamberCut_eq_indicator (I : Fin (m + 1) → ImageGroup)
    (e : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (D : Fin (m + 1) → Set Point)
    (x : Fin (m + 1) → Point)
    (h1 : ∀ j, (I j).chamber.indicator (1 : Point → ℂ) (e j (x j)) =
      (D j).indicator (fun _ => (1 : ℂ)) (x j))
    (h2 : ∀ j, (I j).chamber.indicator (1 : Point → ℂ) (e j (x (j + 1))) =
      (D (j + 1)).indicator (fun _ => (1 : ℂ)) (x (j + 1))) :
    chamberCut I e x = (univ.pi D).indicator (fun _ => (1 : ℂ)) x := by
  classical
  have h3 : (univ.pi D).indicator (fun _ => (1 : ℂ)) x =
      ∏ l, (D l).indicator (fun _ => (1 : ℂ)) (x l) := by
    by_cases h4 : x ∈ univ.pi D
    · rw [indicator_of_mem h4]
      exact (Finset.prod_eq_one fun l _ => indicator_of_mem (h4 l trivial) _).symm
    · obtain ⟨l, hl⟩ : ∃ l, x l ∉ D l := by
        by_contra h5
        push Not at h5
        exact h4 fun l _ => h5 l
      rw [indicator_of_notMem h4]
      exact (Finset.prod_eq_zero (Finset.mem_univ l) (indicator_of_notMem hl _)).symm
  have h6 : ∏ j, (D (j + 1)).indicator (fun _ => (1 : ℂ)) (x (j + 1)) =
      ∏ l, (D l).indicator (fun _ => (1 : ℂ)) (x l) :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin (m + 1)))
      fun l => (D l).indicator (fun _ => (1 : ℂ)) (x l)
  rw [chamberCut, Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => h1 j,
    Finset.prod_congr rfl fun j _ => h2 j, h6, h3, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [indicator_apply]
  split <;> simp

/-- Changing the group element of every gap by two elements whose motions are those of its two
marks does not change the product of the signs. -/
private theorem chainSign_conj_group {I : Fin (m + 1) → ImageGroup}
    (hI : ∀ j (g : (I j).Element), ((((I j).sign g : ℤˣ) : ℤ) : ℝ) =
      LinearMap.det ((I j).action g).toLinearEquiv.toLinearMap)
    (e H : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (a b γ : ∀ j, (I j).Element)
    (ha : ∀ j, imageMotion (I j) (e j) (a j) = H j)
    (hb : ∀ j, imageMotion (I j) (e j) (b j) = H (j + 1)) :
    chainSign I (fun j => a j * γ j * (b j)⁻¹) =
      chainSign I γ := by
  let δ (l : Fin (m + 1)) : ℝ :=
    LinearMap.det (H l).linearIsometryEquiv.toLinearEquiv.toLinearMap
  have hs (j) (x : (I j).Element) (y : Point ≃ᵃⁱ[ℝ] Point) (hy : imageMotion (I j) (e j) x = y) :
      ((((I j).sign x : ℤˣ) : ℤ) : ℝ) =
        LinearMap.det y.linearIsometryEquiv.toLinearEquiv.toLinearMap := by
    rw [hI j, ← hy]
    exact (det_imageMotion _ _ _).symm
  have hsq (x : ℤˣ) : (((x : ℤ)) : ℝ) * ((x : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or x with h | h <;> simp [h]
  have h1 : ∏ j, ((((I j).sign (a j) : ℤˣ) : ℤ) : ℝ) *
      ((((I j).sign (b j) : ℤˣ) : ℤ) : ℝ) = 1 := by
    have h2 (j) : ((((I j).sign (a j) : ℤˣ) : ℤ) : ℝ) = δ j := hs j _ _ (ha j)
    have h3 (j) : ((((I j).sign (b j) : ℤˣ) : ℤ) : ℝ) = δ (j + 1) := hs j _ _ (hb j)
    rw [Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => h2 j,
      Finset.prod_congr rfl fun j _ => h3 j,
      show ∏ j, δ (j + 1) = ∏ j, δ j from Equiv.prod_comp (Equiv.addRight (1 : Fin (m + 1))) δ,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    have h := hsq ((I j).sign (a j))
    rwa [h2 j] at h
  have h4 : ∏ j, ((((I j).sign (a j * γ j * (b j)⁻¹) : ℤˣ) : ℤ) : ℝ) =
      ∏ j, ((((I j).sign (γ j) : ℤˣ) : ℤ) : ℝ) := by
    have h5 (j) : ((((I j).sign (a j * γ j * (b j)⁻¹) : ℤˣ) : ℤ) : ℝ) =
        (((((I j).sign (a j) : ℤˣ) : ℤ) : ℝ) * ((((I j).sign (b j) : ℤˣ) : ℤ) : ℝ)) *
          ((((I j).sign (γ j) : ℤˣ) : ℤ) : ℝ) := by
      rw [map_mul, map_mul, map_inv, Int.units_inv_eq_self]
      push_cast
      ring
    rw [Finset.prod_congr rfl fun j _ => h5 j, Finset.prod_mul_distrib, h1, one_mul]
  have h6 := congrArg Complex.ofReal h4
  simp only [Complex.ofReal_prod, Complex.ofReal_intCast] at h6
  exact h6

/-- **Marks on contacts, for groups.** Every mark `l` lies in a ball about a point `p l` with the
group of the faces in `K l`, and the weight is invariant in that mark under the mirrors of these
faces. The groups of the gaps contain the balls of their two marks. Then the trace of the chain of
signed groups is the signed sum of the traces of the chains of free waves, divided by the orders of
the groups of the marks. -/
theorem groupTrace_eq_sum_freeChain_of_invariant {I G : Fin (m + 1) → ImageGroup}
    (e f : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) (p q : Fin (m + 1) → Point) (h R : Fin (m + 1) → ℝ)
    (J K : Fin (m + 1) → Finset (Fin 4))
    (hgap : ∀ j, GroupBall v (q j) (R j) (J j) (I j) (e j))
    (hmark : ∀ l, GroupBall v (p l) (h l) (K l) (G l) (f l))
    (hsub0 : ∀ j, Metric.ball (p j) (h j) ⊆ Metric.ball (q j) (R j))
    (hsub1 : ∀ j, Metric.ball (p (j + 1)) (h (j + 1)) ⊆ Metric.ball (q j) (R j))
    (hK0 : ∀ j, K j ⊆ J j) (hK1 : ∀ j, K (j + 1) ⊆ J j)
    {u : MarkedPoint m → ℂ} (hu : JointTest u)
    (hsupp : ∀ z, u z ≠ 0 → ∀ l, z.1 l ∈ Metric.ball (p l) (h l))
    (hinv : ∀ l, ∀ g ∈ contactGroup v (K l), ∀ z : MarkedPoint m,
      u (update z.1 l (g (z.1 l)), z.2) = u z) (k : ℝ) :
    chainTrace (fun j => placedGap (I j) (e j)) u k =
      (∏ l, (Fintype.card (G l).Element : ℂ))⁻¹ *
        ∑ γ : ∀ j, (I j).Element, chainSign I γ * freeChain (chainMotion I e γ) u k := by
  classical
  -- the elements of the groups of the two adjacent gaps with the motion of a mark element
  have hmem (l) (g : (G l).Element) : imageMotion (G l) (f l) g ∈ contactGroup v (K l) :=
    ((hmark l).motions _).mpr ⟨g, rfl⟩
  have hex0 (j) (g : (G j).Element) :
      ∃ a : (I j).Element, imageMotion (I j) (e j) a = imageMotion (G j) (f j) g :=
    ((hgap j).motions _).mp (contactGroup_mono v (hK0 j) (hmem j g))
  have hex1 (j) (g : (G (j + 1)).Element) :
      ∃ b : (I j).Element, imageMotion (I j) (e j) b = imageMotion (G (j + 1)) (f (j + 1)) g :=
    ((hgap j).motions _).mp (contactGroup_mono v (hK1 j) (hmem _ g))
  choose a ha using hex0
  choose b hb using hex1
  -- the domain of a mark
  let D (l : Fin (m + 1)) : Set Point := f l ⁻¹' (G l).chamber
  have hchamber (j) (y : Point) : (I j).chamber.indicator (1 : Point → ℂ) (e j y) =
      (e j ⁻¹' (I j).chamber).indicator (fun _ => (1 : ℂ)) y := rfl
  have hDmeas (l) : MeasurableSet (D l) := (f l).continuous.measurable (G l).measurable
  have hDD : MeasurableSet (univ.pi D) := MeasurableSet.univ_pi hDmeas
  have hagree (j) (l) (hsub : Metric.ball (p l) (h l) ⊆ Metric.ball (q j) (R j)) (y : Point)
      (hy : y ∈ Metric.ball (p l) (h l)) : y ∈ e j ⁻¹' (I j).chamber ↔ y ∈ D l := by
    have h1 := Set.ext_iff.mp (hgap j).agree y
    have h2 := Set.ext_iff.mp (hmark l).agree y
    exact (and_iff_left (hsub hy)).symm.trans
      (h1.symm.trans ((and_congr_right fun _ => ⟨fun _ => hy, fun _ => hsub hy⟩).trans
        (h2.trans (and_iff_left hy))))
  have hcut (x : Fin (m + 1) → Point) (s : Fin (m + 1) → ℝ) (hx : u (x, s) ≠ 0) :
      chamberCut I e x = (univ.pi D).indicator (fun _ => (1 : ℂ)) x := by
    have hx' := hsupp _ hx
    refine chamberCut_eq_indicator I e D x (fun j => ?_) (fun j => ?_)
    · rw [hchamber]
      simp only [indicator_apply, hagree j j (hsub0 j) _ (hx' j)]
    · rw [hchamber]
      simp only [indicator_apply, hagree j (j + 1) (hsub1 j) _ (hx' _)]
  have hunf (γ : ∀ j, (I j).Element) := unfoldedTrace_eq_cutMass I e γ hu k hDD hcut
  -- the change of the group elements made by the motions of the marks
  let H (g : ∀ l, (G l).Element) (l : Fin (m + 1)) := imageMotion (G l) (f l) (g l)
  let σ (g : ∀ l, (G l).Element) : (∀ j, (I j).Element) ≃ (∀ j, (I j).Element) :=
    Equiv.piCongrRight fun j =>
      (Equiv.mulLeft (a j (g j))).trans (Equiv.mulRight (b j (g (j + 1)))⁻¹)
  have hσ (g γ j) : σ g γ j = a j (g j) * γ j * (b j (g (j + 1)))⁻¹ := rfl
  have hmove (g γ j y) : H g j (chainMotion I e γ j y) =
      chainMotion I e (σ g γ) j (H g (j + 1) y) := by
    have h5 : H g (j + 1) y = imageMotion (I j) (e j) (b j (g (j + 1))) y := by
      rw [hb]
    have h6 (w : Point) : H g j w = imageMotion (I j) (e j) (a j (g j)) w := by rw [ha]
    rw [chainMotion, chainMotion, hσ, h5, h6, ← imageMotion_mul_apply, ← imageMotion_mul_apply,
      inv_mul_cancel_right]
  have hfree (γ : ∀ j, (I j).Element) : freeChain (chainMotion I e γ) u k =
      (1 / (2 * Real.pi) : ℂ) *
        ∑ g : ∀ l, (G l).Element, cutMass (chainMotion I e (σ g γ)) u k (univ.pi D) :=
    freeChain_eq_sum_cutMass H (fun g => chainMotion I e (σ g γ)) hu
      (fun g l z => hinv l _ (hmem l (g l)) z) (fun g j y => hmove g γ j y) k hDD
      (ae_sum_indicator_pi_group (fun l => (hmark l).chamber) f)
  have hsign (g γ) : chainSign I (σ g γ) = chainSign I γ :=
    chainSign_conj_group (fun j => (hgap j).sign_det) e (H g) (fun j => a j (g j)) (fun j => b j (g (j + 1))) γ
      (fun j => ha j (g j)) (fun j => hb j (g (j + 1)))
  have hsum : ∑ γ, chainSign I γ * freeChain (chainMotion I e γ) u k =
      (∏ l, (Fintype.card (G l).Element : ℂ)) *
        ∑ γ, chainSign I γ * unfoldedTrace I e γ u k := by
    let T (γ : ∀ j, (I j).Element) : ℂ := cutMass (chainMotion I e γ) u k (univ.pi D)
    have h1 (g : ∀ l, (G l).Element) :
        ∑ γ, chainSign I γ * T (σ g γ) = ∑ γ, chainSign I γ * T γ := by
      rw [← Equiv.sum_comp (σ g) fun γ => chainSign I γ * T γ]
      exact Finset.sum_congr rfl fun γ _ => by rw [hsign]
    have h2 : ∑ γ, chainSign I γ * freeChain (chainMotion I e γ) u k =
        (1 / (2 * Real.pi) : ℂ) * ∑ g : ∀ l, (G l).Element, ∑ γ, chainSign I γ * T (σ g γ) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [hfree, ← Finset.mul_sum]
      exact mul_left_comm _ _ _
    have h3 (γ : ∀ j, (I j).Element) :
        unfoldedTrace I e γ u k = (1 / (2 * Real.pi) : ℂ) * T γ := hunf γ
    rw [h2, Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, nsmul_eq_mul, Nat.cast_prod]
    simp only [h3]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => by ring
  have hne : (∏ l, (Fintype.card (G l).Element : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [groupTrace_eq_unfolded I e hu k]
  change ∑ γ, chainSign I γ * unfoldedTrace I e γ u k =
    (∏ l, (Fintype.card (G l).Element : ℂ))⁻¹ *
      ∑ γ, chainSign I γ * freeChain (chainMotion I e γ) u k
  rw [hsum, inv_mul_cancel_left₀ hne]

end HearingTetrahedra.Wave.RowEvaluation
