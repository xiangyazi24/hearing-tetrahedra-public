import HearingTetrahedra.Dirichlet.EigenvalueGrowth
import HearingTetrahedra.Wave.PeriodicTrace.EigenChain
import HearingTetrahedra.Wave.LocalModel.ModeTransform

/-!
# Dirichlet eigenfunctions represent the Dirichlet form

The modes of an orthonormal Dirichlet eigenbasis of a bounded open set represent its Dirichlet
form: the resolvent is diagonal in the eigenbasis.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff Distributions InnerProductSpace ComplexConjugate
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

open PeriodicTrace

variable {U : Opens Point}

/-- An element of the energy completion of a bounded open set lies in the form domain. -/
theorem inForm_energy (hU : Bornology.IsBounded (U : Set Point)) (v : Energy U) :
    InForm U (inclusion U v : Ambient ℂ) (v : Ambient Jet) := by
  have hc : IsClosed {v : Energy U | InForm U (inclusion U v : Ambient ℂ) (v : Ambient Jet)} :=
    isClosed_closure.preimage ((continuous_subtype_val.comp (inclusion U).continuous).prodMk
      continuous_subtype_val)
  refine (dense_toClosedRange (gradientLp U)).induction_on v hc fun f => ?_
  have h : inclusion U (testEnergy U f) = testValue U f := inclusion_on_test hU f
  rw [h]
  exact inForm_test f

variable (B : DirichletEigenbasis U)

/-- An eigenfunction as an ambient square integrable function. -/
def eigenVector (n : ℕ) : Ambient ℂ := (B.basis n : Physical U)

/-- The eigenfunctions are orthonormal in the ambient space. -/
theorem orthonormal_eigenVector : Orthonormal ℂ (eigenVector B) :=
  B.basis.orthonormal.comp_linearIsometry ((testLp (V := ℂ) U).range.topologicalClosure).subtypeₗᵢ

/-- An eigenfunction solves the shifted equation. -/
theorem resolves_eigenVector (hU : Bornology.IsBounded (U : Set Point)) (l : ℝ) (n : ℕ) :
    ∃ G, Resolves U l (((B.value n + l ^ 2 : ℝ) : ℂ) • eigenVector B n) (eigenVector B n) G := by
  obtain ⟨v, hv, hform⟩ := B.graph_eigen n
  have h1 := inForm_energy hU v
  rw [hv] at h1
  refine ⟨(v : Ambient Jet), h1, fun f => ?_⟩
  have h2 : ⟪(v : Ambient Jet), gradientLp U f⟫_ℂ =
      ⟪(B.value n : ℂ) • eigenVector B n, testLp U f⟫_ℂ := by
    have h3 := hform (testEnergy U f)
    rw [inclusion_on_test hU f] at h3
    exact h3
  have h4 := congrArg conj h2
  rw [inner_conj_symm, inner_conj_symm, inner_smul_right] at h4
  rw [h4, inner_smul_right]
  push_cast
  ring

/-- The spectral measure of the eigenmodes is the counting measure on the order. -/
theorem integral_eigenGap {g : ModeIndex → ℂ} (hg : Integrable g (eigenGap B).measure) :
    ∫ a, g a ∂(eigenGap B).measure = ∑' n, g (0, n) := by
  have h1 : (eigenGap B).measure = (Measure.dirac (0 : Point)).prod Measure.count := rfl
  have h2 : Integrable (fun n => g (0, n)) (Measure.count : Measure ℕ) := by
    rw [integrable_count_iff]
    exact ((integrable_eigenGap B fun a => ‖g a‖).mp hg.norm).congr fun n => norm_norm _
  rw [h1] at hg ⊢
  rw [integral_prod _ hg, integral_dirac, integral_countable h2]
  refine tsum_congr fun n => ?_
  simp

private theorem eigen_memLp (u : Ambient ℂ) :
    MemLp (fun a : ModeIndex => ⟪eigenVector B a.2, u⟫_ℂ) 2 (eigenGap B).measure := by
  have hm : Measurable fun a : ModeIndex => ⟪eigenVector B a.2, u⟫_ℂ :=
    (measurable_from_nat (f := fun n => ⟪eigenVector B n, u⟫_ℂ)).comp measurable_snd
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable, integrable_eigenGap]
  refine ((orthonormal_eigenVector B).inner_products_summable u).congr fun n => ?_
  rw [Real.norm_of_nonneg (by positivity)]

private theorem eigen_inner (u v : Ambient ℂ) :
    ⟪(eigen_memLp B u).toLp _, (eigen_memLp B v).toLp _⟫_ℂ =
      ∑' n, conj ⟪eigenVector B n, u⟫_ℂ * ⟪eigenVector B n, v⟫_ℂ := by
  have h1 := L2.integrable_inner (𝕜 := ℂ) ((eigen_memLp B u).toLp _) ((eigen_memLp B v).toLp _)
  have h2 : (fun a => ⟪(eigen_memLp B u).toLp _ a, (eigen_memLp B v).toLp _ a⟫_ℂ)
      =ᵐ[(eigenGap B).measure] fun a : ModeIndex =>
        conj ⟪eigenVector B a.2, u⟫_ℂ * ⟪eigenVector B a.2, v⟫_ℂ := by
    filter_upwards [(eigen_memLp B u).coeFn_toLp, (eigen_memLp B v).coeFn_toLp] with a h3 h4
    rw [h3, h4, RCLike.inner_apply']
  rw [L2.inner_def, integral_congr_ae h2, integral_eigenGap B (h1.congr h2)]

private theorem eigen_norm (u : Ambient ℂ) : ‖(eigen_memLp B u).toLp _‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h1 := inner_self_eq_norm_sq (𝕜 := ℂ) ((eigen_memLp B u).toLp _)
  have h2 : ∑' n, conj ⟪eigenVector B n, u⟫_ℂ * ⟪eigenVector B n, u⟫_ℂ =
      ((∑' n, ‖⟪eigenVector B n, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [eigen_inner, h2, RCLike.re_to_complex, Complex.ofReal_re] at h1
  rw [← h1]
  exact (orthonormal_eigenVector B).tsum_inner_products_le u

/-- The expansion of a square integrable function in the eigenbasis. -/
def eigenTransform : Ambient ℂ →L[ℂ] Spectral (eigenGap B) :=
  LinearMap.mkContinuous
    { toFun := fun u => (eigen_memLp B u).toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        exact .of_forall fun a => inner_add_right _ _ _
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        exact .of_forall fun a => inner_smul_right _ _ _ }
    1 fun u => by
      rw [one_mul]
      exact eigen_norm B u

private theorem coeFn_eigenTransform (u : Ambient ℂ) :
    eigenTransform B u =ᵐ[(eigenGap B).measure] fun a => ⟪eigenVector B a.2, u⟫_ℂ :=
  (eigen_memLp B u).coeFn_toLp

private theorem adjoint_eigenTransform (n : ℕ) :
    (eigenTransform B).adjoint (eigenTransform B (eigenVector B n)) = eigenVector B n := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪(eigen_memLp B v).toLp _, (eigen_memLp B (eigenVector B n)).toLp _⟫_ℂ = _
  rw [eigen_inner, tsum_eq_single n]
  · have h1 := orthonormal_iff_ite.mp (orthonormal_eigenVector B) n n
    rw [h1, if_pos rfl, mul_one, inner_conj_symm]
  · intro k hk
    rw [orthonormal_iff_ite.mp (orthonormal_eigenVector B) k n, if_neg hk, mul_zero]

private theorem spectral_eigenVector {l : ℝ} (hl : 1 ≤ l) (n : ℕ) :
    spectralResolvent (eigenTransform B) l hl (eigenVector B n) =
      ((B.value n + l ^ 2 : ℝ) : ℂ)⁻¹ • eigenVector B n := by
  have hpos : 0 < B.value n + l ^ 2 := add_pos_of_pos_of_nonneg (B.value_pos n) (sq_nonneg l)
  have hne : ((B.value n + l ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have h1 : resolventMultiplier (eigenGap B) l hl (eigenTransform B (eigenVector B n)) =
      ((B.value n + l ^ 2 : ℝ) : ℂ)⁻¹ • eigenTransform B (eigenVector B n) := by
    apply resolventMultiplier_eq
    filter_upwards [coeFn_eigenTransform B (eigenVector B n),
      Lp.coeFn_smul ((B.value n + l ^ 2 : ℝ) : ℂ)⁻¹ (eigenTransform B (eigenVector B n))]
      with a h2 h3
    rw [h3, Pi.smul_apply, h2, orthonormal_iff_ite.mp (orthonormal_eigenVector B) a.2 n]
    by_cases ha : a.2 = n
    · have h4 : (eigenGap B).frequency a ^ 2 = B.value n := by
        change Real.sqrt (B.value a.2) ^ 2 = _
        rw [ha, Real.sq_sqrt (B.value_pos n).le]
      rw [if_pos ha, h4, smul_eq_mul, mul_one, mul_inv_cancel₀ hne]
    · rw [if_neg ha, smul_zero, mul_zero]
  rw [spectralResolvent, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1,
    map_smul, adjoint_eigenTransform]

/-- The eigenmodes of a bounded open set represent its Dirichlet form. -/
theorem represents_eigenGap (hU : Bornology.IsBounded (U : Set Point)) :
    Represents (eigenGap B) U := by
  apply represents_of_transform (eigenTransform B)
  · intro u hu _
    filter_upwards [coeFn_eigenTransform B (hu.toLp u)] with a ha
    rw [ha, L2.inner_def, GapModes.coefficient]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply']
    rfl
  · intro l hl u
    let S : Set (Ambient ℂ) := range (eigenVector B) ∪ {u | ∀ p : Physical U, ⟪(p : Ambient ℂ),
      u⟫_ℂ = 0}
    apply exists_resolves_of_dense (S := S) _ hl
    · rintro z (⟨n, rfl⟩ | hz)
      · obtain ⟨G, hG⟩ := resolves_eigenVector B hU l n
        have h1 := hG.smul ((B.value n + l ^ 2 : ℝ) : ℂ)⁻¹
        have hpos : 0 < B.value n + l ^ 2 :=
          add_pos_of_pos_of_nonneg (B.value_pos n) (sq_nonneg l)
        rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_smul] at h1
        exact ⟨_, (spectral_eigenVector B hl n).symm ▸ h1⟩
      · have h1 : eigenTransform B z = 0 := by
          apply Lp.ext
          filter_upwards [coeFn_eigenTransform B z, Lp.coeFn_zero ℂ 2 (eigenGap B).measure]
            with a h2 h3
          rw [h2, h3]
          exact hz (B.basis a.2)
        refine ⟨0, ?_⟩
        rw [spectralResolvent, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          h1, map_zero, map_zero]
        refine ⟨inForm_zero, fun f => ?_⟩
        rw [inner_zero_right, inner_zero_right, mul_zero, add_zero]
        exact (hz (testValue U f)).symm
    · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro z hz
      rw [Submodule.mem_orthogonal] at hz
      have h1 (n : ℕ) : ⟪eigenVector B n, z⟫_ℂ = 0 :=
        hz _ (Submodule.subset_span (Or.inl ⟨n, rfl⟩))
      have h2 : z ∈ S := by
        refine Or.inr fun p => ?_
        let L : Physical U →L[ℂ] ℂ :=
          (innerSL ℂ z).comp ((testLp (V := ℂ) U).range.topologicalClosure).subtypeL
        have h3 : (Submodule.span ℂ (range B.basis)).topologicalClosure ≤
            LinearMap.ker L.toLinearMap := by
          apply Submodule.topologicalClosure_minimal
          · rw [Submodule.span_le]
            rintro _ ⟨n, rfl⟩
            change ⟪z, eigenVector B n⟫_ℂ = 0
            rw [← inner_conj_symm, h1, map_zero]
          · exact L.isClosed_ker
        rw [B.basis.dense_span] at h3
        have h4 : ⟪z, (p : Ambient ℂ)⟫_ℂ = 0 := h3 (Submodule.mem_top (x := p))
        rw [← inner_conj_symm, h4, map_zero]
      exact inner_self_eq_zero.mp (hz z (Submodule.subset_span h2))

end HearingTetrahedra.Wave.LocalModel
