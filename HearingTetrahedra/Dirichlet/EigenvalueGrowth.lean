import HearingTetrahedra.Dirichlet.Eigenbasis

/-!
# Eigenvalue growth from finite-rank cell approximants

The resolvent is diagonal in a Dirichlet eigenbasis. Finite combinations of the first eigenvectors
therefore give lower bounds for its smallest resolvent eigenvalue. Cell approximants turn these
bounds into the polynomial growth needed for heat-trace convergence.
-/

noncomputable section
namespace HearingTetrahedra.Dirichlet

open TetraGram MeasureTheory Set TopologicalSpace Filter Module End
open scoped Distributions ContDiff Topology InnerProductSpace BigOperators NNReal ENNReal

/-- The real eigenvalue of the variational resolvent attached to one Dirichlet eigenvector. -/
def resolventValue {U : Opens Point} (B : DirichletEigenbasis U) (n : ℕ) : ℝ :=
  (B.value n)⁻¹

/-- Every resolvent eigenvalue is strictly positive. -/
theorem resolventValue_pos {U : Opens Point} (B : DirichletEigenbasis U) (n : ℕ) :
    0 < resolventValue B n := by
  unfold resolventValue
  exact inv_pos.mpr (B.value_pos n)

/-- Resolvent eigenvalues are nonincreasing because Dirichlet eigenvalues are nondecreasing. -/
theorem resolventValue_antitone {U : Opens Point} (B : DirichletEigenbasis U) :
    Antitone (resolventValue B) := by
  intro m n hmn
  exact inv_anti₀ (B.value_pos m) (B.value_monotone hmn)

/-- The variational resolvent acts by the reciprocal Dirichlet eigenvalue on each basis vector. -/
theorem resolvent_apply_eigenbasis {U : Opens Point} (B : DirichletEigenbasis U) (n : ℕ) :
    resolvent U (B.basis n) = ((B.value n : ℂ)⁻¹) • B.basis n := by
  have hr := (graph_iff_resolvent (B.basis n) ((B.value n : ℂ) • B.basis n)).mp (B.graph_eigen n)
  have hμ : (B.value n : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (B.value_pos n))
  calc
    resolvent U (B.basis n) =
        ((B.value n : ℂ)⁻¹) • ((B.value n : ℂ) • resolvent U (B.basis n)) := by
      rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
    _ = ((B.value n : ℂ)⁻¹) • resolvent U ((B.value n : ℂ) • B.basis n) := by
      rw [map_smul]
    _ = ((B.value n : ℂ)⁻¹) • B.basis n := by rw [hr]

/-- A finite combination of initial Dirichlet eigenvectors. -/
def partialCombination {U : Opens Point} (B : DirichletEigenbasis U) {k : ℕ}
    (x : Fin k → ℂ) : Physical U :=
  ∑ i, x i • B.basis i

/-- Initial eigenvector combinations preserve squared Euclidean norms. -/
theorem partialCombination_norm_sq {U : Opens Point} (B : DirichletEigenbasis U) {k : ℕ}
    (x : Fin k → ℂ) : ‖partialCombination B x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (partialCombination B x)]
  unfold partialCombination
  have ho : Orthonormal ℂ (fun i : Fin k => B.basis i) :=
    B.basis.orthonormal.comp (fun i : Fin k => (i : ℕ)) Fin.val_injective
  have h := ho.inner_sum (fun i => x i) (fun i => x i) Finset.univ
  have hr := congrArg RCLike.re h
  simpa only [map_sum, RCLike.conj_mul, RCLike.re_ofReal_pow] using hr

/-- The resolvent diagonalizes an initial eigenvector combination. -/
theorem resolvent_partialCombination {U : Opens Point} (B : DirichletEigenbasis U) {k : ℕ}
    (x : Fin k → ℂ) :
    resolvent U (partialCombination B x) =
      ∑ i, (x i * (B.value i : ℂ)⁻¹) • B.basis i := by
  unfold partialCombination
  simp only [map_sum, map_smul, resolvent_apply_eigenbasis, smul_smul]

/-- The squared resolvent norm of an initial combination is the weighted coordinate sum. -/
theorem resolvent_partialCombination_norm_sq {U : Opens Point} (B : DirichletEigenbasis U) {k : ℕ}
    (x : Fin k → ℂ) :
    ‖resolvent U (partialCombination B x)‖ ^ 2 = ∑ i, ‖x i * (B.value i : ℂ)⁻¹‖ ^ 2 := by
  rw [resolvent_partialCombination]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (∑ i, (x i * (B.value i : ℂ)⁻¹) • B.basis i)]
  have ho : Orthonormal ℂ (fun i : Fin k => B.basis i) :=
    B.basis.orthonormal.comp (fun i : Fin k => (i : ℕ)) Fin.val_injective
  have h := ho.inner_sum (fun i => x i * (B.value i : ℂ)⁻¹)
    (fun i => x i * (B.value i : ℂ)⁻¹) Finset.univ
  have hr := congrArg RCLike.re h
  simpa only [map_sum, RCLike.conj_mul, RCLike.re_ofReal_pow] using hr

/-- The last resolvent eigenvalue in an initial span gives a lower bound for the resolvent norm. -/
theorem resolventValue_mul_norm_le_resolvent_partialCombination {U : Opens Point}
    (B : DirichletEigenbasis U) {k : ℕ} (hk : 0 < k) (x : Fin k → ℂ) :
    resolventValue B (k - 1) * ‖partialCombination B x‖ ≤
      ‖resolvent U (partialCombination B x)‖ := by
  have hρ : 0 ≤ resolventValue B (k - 1) := (resolventValue_pos B _).le
  apply (sq_le_sq₀ (mul_nonneg hρ (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, partialCombination_norm_sq, resolvent_partialCombination_norm_sq,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi : i.val ≤ k - 1 := by omega
  have hanti := resolventValue_antitone B hi
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (B.value_pos i), ← resolventValue]
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hρ hanti 2) (sq_nonneg ‖x i‖)
  nlinarith [h]

/-- Read the resolvent of a physical vector in the finite-dimensional cell coordinates. -/
def resolventCells (U : Opens Point) (R : ℝ) (m : ℕ) :
    Physical U →L[ℂ] CellRellich.cellSpan R m :=
  (CellRellich.readCells U R m).comp (inclusion U).adjoint

/-- The finite-rank resolvent approximation obtained by returning cell coordinates to physical L². -/
def resolventApproximant (U : Opens Point) (R : ℝ) (m : ℕ) :
    Physical U →L[ℂ] Physical U :=
  (CellRellich.returnCells U R m).comp (resolventCells U R m)

/-- The cell approximation of the resolvent has the inclusion error times the inclusion norm. -/
theorem norm_resolvent_sub_approximant {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) {R : ℝ} (hR : 0 < R)
    (he : CellRellich.TestCellEstimate U R) {m : ℕ} (hm : 0 < m) :
    ‖resolvent U - resolventApproximant U R m‖ ≤
      CellRellich.cellConstant R m * ‖inclusion U‖ := by
  have hC : 0 ≤ CellRellich.cellConstant R m := by
    unfold CellRellich.cellConstant
    positivity
  have heq : resolvent U - resolventApproximant U R m =
      (inclusion U - CellRellich.approximant U R m).comp (inclusion U).adjoint := by
    apply ContinuousLinearMap.ext
    intro x
    simp [resolvent, resolventApproximant, resolventCells,
      CellRellich.approximant, CellRellich.returnCells,
      ContinuousLinearMap.sub_comp]
  rw [heq]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg (inclusion U))) ?_
  intro x
  change ‖(inclusion U - CellRellich.approximant U R m) ((inclusion U).adjoint x)‖ ≤ _
  calc
    ‖(inclusion U - CellRellich.approximant U R m) ((inclusion U).adjoint x)‖ ≤
        CellRellich.cellConstant R m * ‖(inclusion U).adjoint x‖ :=
      (inclusion U - CellRellich.approximant U R m).le_of_opNorm_le
        (CellRellich.norm_error hU hR he hm) _
    _ ≤ CellRellich.cellConstant R m * (‖inclusion U‖ * ‖x‖) := by
      have hnorm : ‖(inclusion U).adjoint‖ = ‖inclusion U‖ :=
        ContinuousLinearMap.adjoint.norm_map (inclusion U)
      rw [← hnorm]
      exact mul_le_mul_of_nonneg_left ((inclusion U).adjoint.le_opNorm x) hC
    _ = CellRellich.cellConstant R m * ‖inclusion U‖ * ‖x‖ := by ring

/-- Initial eigenvector combinations as a linear map from their coordinates. -/
def partialCombinationLM {U : Opens Point} (B : DirichletEigenbasis U) {k : ℕ} :
    (Fin k → ℂ) →ₗ[ℂ] Physical U where
  toFun := partialCombination B
  map_add' x y := by
    simp only [partialCombination, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [partialCombination, Pi.smul_apply, smul_smul, Finset.smul_sum, RingHom.id_apply,
      smul_eq_mul]

/-- The cell readout has a nonzero kernel vector among the first `m³ + 1` eigenvectors. -/
theorem exists_partialCombination_cells_eq_zero {U : Opens Point} {R : ℝ} {m : ℕ}
    (B : DirichletEigenbasis U) :
    ∃ x : Fin (m ^ 3 + 1) → ℂ, x ≠ 0 ∧ resolventCells U R m (partialCombination B x) = 0 := by
  let T : (Fin (m ^ 3 + 1) → ℂ) →ₗ[ℂ] CellRellich.cellSpan R m :=
    (resolventCells U R m).toLinearMap.comp (partialCombinationLM B)
  have hlt : Module.finrank ℂ (CellRellich.cellSpan R m) <
      Module.finrank ℂ (Fin (m ^ 3 + 1) → ℂ) := by
    calc
      Module.finrank ℂ (CellRellich.cellSpan R m) ≤ m ^ 3 :=
        CellRellich.dimension_cellSpan R m
      _ < m ^ 3 + 1 := Nat.lt_succ_self _
      _ = Module.finrank ℂ (Fin (m ^ 3 + 1) → ℂ) := by simp
  have hk : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨x, hx0, hx⟩

/-- Cell approximants bound the resolvent eigenvalue at the cubed cell count. -/
theorem resolventValue_le_cellConstant_mul_inclusionNorm {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) {R : ℝ} (hR : 0 < R)
    (hsub : (U : Set Point) ⊆ Metric.closedBall 0 R) {m : ℕ} (hm : 0 < m)
    (B : DirichletEigenbasis U) :
    resolventValue B (m ^ 3) ≤ CellRellich.cellConstant R m * ‖inclusion U‖ := by
  obtain ⟨x, hx0, hxcells⟩ := exists_partialCombination_cells_eq_zero B
  have hk : 0 < m ^ 3 + 1 := by positivity
  have hlower := resolventValue_mul_norm_le_resolvent_partialCombination B hk x
  have hzero : resolventApproximant U R m (partialCombination B x) = 0 := by
    change CellRellich.returnCells U R m (resolventCells U R m (partialCombination B x)) = 0
    rw [hxcells, map_zero]
  have hnorm : ‖resolvent U (partialCombination B x)‖ ≤
      CellRellich.cellConstant R m * ‖inclusion U‖ * ‖partialCombination B x‖ := by
    have hn := norm_resolvent_sub_approximant hU hR (CellRellich.testCellEstimate hR hsub) hm
    have hxle := (resolvent U - resolventApproximant U R m).le_of_opNorm_le hn
      (partialCombination B x)
    rw [sub_apply, hzero, sub_zero] at hxle
    exact hxle
  have hnonzero : partialCombination B x ≠ 0 := by
    intro hz
    apply hx0
    funext i
    have horth : Orthonormal ℂ (fun i : Fin (m ^ 3 + 1) => B.basis i) :=
      B.basis.orthonormal.comp (fun i : Fin (m ^ 3 + 1) => (i : ℕ)) Fin.val_injective
    exact Fintype.linearIndependent_iff.mp horth.linearIndependent x hz i
  have hpos : 0 < ‖partialCombination B x‖ := norm_pos_iff.mpr hnonzero
  have hbound := hlower.trans hnorm
  simpa using (mul_le_mul_iff_of_pos_right hpos).mp hbound

/-- The constant in the cubic-block resolvent bound. -/
def cellGrowthConstant (U : Opens Point) (R : ℝ) : ℝ := 6 * R * ‖inclusion U‖

/-- The resolvent cutoff is the growth constant divided by the grid size. -/
theorem cellConstant_mul_inclusionNorm_eq (U : Opens Point) (R : ℝ) {m : ℕ} (hm : 0 < m) :
    CellRellich.cellConstant R m * ‖inclusion U‖ = cellGrowthConstant U R / (m : ℝ) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  unfold CellRellich.cellConstant cellGrowthConstant
  field_simp [hm']
  ring

/-- A Dirichlet eigenbasis forces the cell growth constant to be positive. -/
theorem cellGrowthConstant_pos {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) {R : ℝ} (hR : 0 < R)
    (hsub : (U : Set Point) ⊆ Metric.closedBall 0 R) (B : DirichletEigenbasis U) :
    0 < cellGrowthConstant U R := by
  have hb := resolventValue_le_cellConstant_mul_inclusionNorm hU hR hsub
    (m := 1) (by norm_num) B
  have hp := resolventValue_pos B 1
  have hpos : 0 < CellRellich.cellConstant R 1 * ‖inclusion U‖ := lt_of_lt_of_le hp hb
  rw [cellConstant_mul_inclusionNorm_eq U R (by norm_num)] at hpos
  simpa using hpos

end HearingTetrahedra.Dirichlet
