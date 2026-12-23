import HearingTetrahedra.Dirichlet.CellRellich
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.NatEmbedding
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Order.Northcott
import Mathlib.Logic.Denumerable

/-!
# The Dirichlet eigenbasis on a bounded open set

The positive compact Friedrichs resolvent has finite-dimensional eigenspaces and complete
orthogonal eigenspaces. Choosing an orthonormal basis in each eigenspace and enumerating the
resulting countable family in increasing order of the reciprocal eigenvalue gives the Dirichlet
eigenbasis. Smooth tests supported in disjoint open
pieces show that a nonempty open domain has infinite-dimensional physical L² space.
-/

noncomputable section
namespace HearingTetrahedra.Dirichlet

open TetraGram MeasureTheory Set TopologicalSpace Filter Module End
open scoped Distributions ContDiff Topology InnerProductSpace BigOperators ENNReal

/-- A positive radius whose ball around a point lies in a prescribed open set. -/
private def bumpRadius (V : Opens Point) (x : Point) (hx : x ∈ V) : ℝ :=
  Classical.choose (Metric.isOpen_iff.mp V.isOpen x hx)

/-- The bump radius is positive. -/
private theorem bumpRadius_pos (V : Opens Point) (x : Point) (hx : x ∈ V) :
    0 < bumpRadius V x hx := (Classical.choose_spec (Metric.isOpen_iff.mp V.isOpen x hx)).1

/-- The ball of the bump radius lies in the prescribed open set. -/
private theorem ball_bumpRadius_subset (V : Opens Point) (x : Point) (hx : x ∈ V) :
    Metric.ball x (bumpRadius V x hx) ⊆ V :=
  (Classical.choose_spec (Metric.isOpen_iff.mp V.isOpen x hx)).2

/-- The real bump with inner and outer radii proportional to the admissible radius. -/
private def realBump (V : Opens Point) (x : Point) (hx : x ∈ V) : ContDiffBump x :=
  ⟨bumpRadius V x hx / 4, bumpRadius V x hx / 2, by
    have hr := bumpRadius_pos V x hx
    positivity, by
    have hr := bumpRadius_pos V x hx
    linarith⟩

/-- The real bump is one at its center. -/
private theorem realBump_apply (V : Opens Point) (x : Point) (hx : x ∈ V) :
    realBump V x hx x = 1 :=
  (realBump V x hx).one_of_mem_closedBall
    (Metric.mem_closedBall_self (realBump V x hx).rIn_pos.le)

/-- The real bump is supported in the prescribed open set. -/
private theorem tsupport_realBump_subset (V : Opens Point) (x : Point) (hx : x ∈ V) :
    tsupport (realBump V x hx).toFun ⊆ V := by
  rw [(realBump V x hx).tsupport_eq]
  apply Metric.closedBall_subset_ball _ |>.trans (ball_bumpRadius_subset V x hx)
  change bumpRadius V x hx / 2 < bumpRadius V x hx
  linarith [bumpRadius_pos V x hx]

/-- A complex smooth test supported in a given open subset and equal to one at its center. -/
private def bumpComplex {V U : Opens Point} (hVU : (V : Set Point) ⊆ U)
    {x : Point} (hx : x ∈ V) : 𝓓(U, ℂ) :=
  let b := realBump V x hx
  let g : 𝓓(U, ℝ) := ⟨b.toFun, b.contDiff, b.hasCompactSupport,
    (tsupport_realBump_subset V x hx).trans hVU⟩
  TestFunction.postcompCLM Complex.ofRealCLM g

/-- The bump test has value one at its center. -/
private theorem bumpComplex_apply {V U : Opens Point} (hVU : (V : Set Point) ⊆ U)
    {x : Point} (hx : x ∈ V) : bumpComplex hVU hx x = 1 := by
  change (((realBump V x hx).toFun x : ℝ) : ℂ) = 1
  rw [realBump_apply]
  norm_num

/-- The topological support of the bump test lies in the prescribed open subset. -/
private theorem tsupport_bumpComplex_subset {V U : Opens Point} (hVU : (V : Set Point) ⊆ U)
    {x : Point} (hx : x ∈ V) : tsupport (bumpComplex hVU hx : Point → ℂ) ⊆ V := by
  apply (tsupport_comp_subset (g := (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)) (map_zero _) _).trans
  exact tsupport_realBump_subset V x hx

/-- A smooth test taking value one at a point has nonzero physical L² image. -/
private theorem testValue_ne_zero_of_apply_eq_one {U : Opens Point} {f : 𝓓(U, ℂ)}
    {x : Point} (hf : f x = 1) : testValue U f ≠ 0 := by
  intro h
  have h0 : testLp U f = 0 := congrArg Subtype.val h
  have ha : (testLp U f : Point → ℂ) =ᵐ[MeasureTheory.volume] (f : Point → ℂ) :=
    MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)
  rw [h0] at ha
  have hzero : (f : Point → ℂ) =ᵐ[MeasureTheory.volume] 0 :=
    ha.symm.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := MeasureTheory.volume))
  have hz := (Continuous.ae_eq_iff_eq MeasureTheory.volume f.continuous continuous_zero).mp hzero
  have hfx := congrFun hz x
  change f x = 0 at hfx
  rw [hf] at hfx
  exact one_ne_zero hfx

/-- The physical pairing of two smooth tests is the integral of their pointwise pairing. -/
private theorem testValue_inner {U : Opens Point} (f g : 𝓓(U, ℂ)) :
    inner ℂ (testValue U f) (testValue U g) = ∫ x, star (f x) * g x := by
  change inner ℂ (testLp U f) (testLp U g) = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hf : (testLp U f : Point → ℂ) =ᵐ[MeasureTheory.volume] (f : Point → ℂ) :=
    MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)
  have hg : (testLp U g : Point → ℂ) =ᵐ[MeasureTheory.volume] (g : Point → ℂ) :=
    MemLp.coeFn_toLp (g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport)
  filter_upwards [hf, hg] with x hx hy
  rw [hx, hy]
  simp only [RCLike.inner_apply', starRingEnd_apply]

/-- Tests with disjoint topological supports are orthogonal in physical L². -/
private theorem testValue_inner_eq_zero_of_disjoint {U : Opens Point} {f g : 𝓓(U, ℂ)}
    (h : Disjoint (tsupport (f : Point → ℂ)) (tsupport (g : Point → ℂ))) :
    inner ℂ (testValue U f) (testValue U g) = 0 := by
  rw [testValue_inner]
  have hd : Disjoint (Function.support f) (Function.support g) :=
    h.mono (subset_tsupport _) (subset_tsupport _)
  have hz : ∀ x, star (f x) * g x = 0 := by
    intro x
    by_cases hf : f x = 0
    · simp [hf]
    have hg : g x = 0 := by
      by_contra hg
      exact Set.disjoint_left.mp hd hf hg
    simp [hg]
  simp_rw [hz]
  exact integral_zero Point ℂ

/-- A nonempty open subset of Euclidean space is infinite as a topological space. -/
private theorem infinite_open_subtype {U : Opens Point} (hn : (U : Set Point).Nonempty) :
    Infinite U := by
  let _ : PerfectSpace Point := perfectSpace_of_module ℝ Point
  obtain ⟨x, hx⟩ := hn
  have hpre : Preperfect (U : Set Point) := by
    have h := (PerfectSpace.univ_preperfect (α := Point)).open_inter U.isOpen
    simpa using h
  have hacc : (𝓝[≠] x ⊓ 𝓟 (U : Set Point)).NeBot := hpre x hx
  have hsne : (𝓝[≠] (⟨x, hx⟩ : U)).NeBot := nhds_ne_subtype_neBot_iff.mpr hacc
  refine not_finite_iff_infinite.mp fun hfin => ?_
  let _ := hfin
  let _ : DiscreteTopology U := inferInstance
  have hbot : 𝓝[≠] (⟨x, hx⟩ : U) = ⊥ := by
    simp only [nhdsWithin, nhds_discrete]
    rw [← disjoint_iff, disjoint_principal_right]
    simp
  exact hsne.ne hbot

/-- Disjoint open pieces of a nonempty open domain give an infinite orthonormal test family. -/
private theorem exists_orthonormal_test_sequence {U : Opens Point}
    (hn : (U : Set Point).Nonempty) : ∃ w : ℕ → Physical U, Orthonormal ℂ w := by
  let _ := infinite_open_subtype hn
  obtain ⟨V, hVinf, hVo, hVd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint U
  let W : ℕ → Opens Point := fun n =>
    ⟨Subtype.val '' V n, U.isOpen.isOpenMap_subtype_val _ (hVo n)⟩
  have hWU (n : ℕ) : (W n : Set Point) ⊆ U := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have hWd : Pairwise fun m n => Disjoint (W m : Set Point) (W n : Set Point) := by
    intro m n hmn
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hab' : a = b := Subtype.ext hab.symm
    subst b
    exact Set.disjoint_left.mp (hVd hmn) ha hb
  choose x hxV using fun n => (hVinf n).nonempty
  let c (n : ℕ) : Point := (x n : Point)
  have hcW (n : ℕ) : c n ∈ W n := ⟨x n, hxV n, rfl⟩
  let f (n : ℕ) : 𝓓(U, ℂ) := bumpComplex (hWU n) (hcW n)
  let u (n : ℕ) : Physical U := testValue U (f n)
  have hu (n : ℕ) : u n ≠ 0 :=
    testValue_ne_zero_of_apply_eq_one (bumpComplex_apply (hWU n) (hcW n))
  have horth : Pairwise fun m n => inner ℂ (u m) (u n) = 0 := by
    intro m n hmn
    apply testValue_inner_eq_zero_of_disjoint
    exact (hWd hmn).mono (tsupport_bumpComplex_subset (hWU m) (hcW m))
      (tsupport_bumpComplex_subset (hWU n) (hcW n))
  let w (n : ℕ) : Physical U := (‖u n‖ : ℂ)⁻¹ • u n
  refine ⟨w, ?_⟩
  constructor
  · intro n
    dsimp only [w]
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu n))
  · intro m n hmn
    dsimp only [w]
    rw [inner_smul_right ((‖u m‖ : ℂ)⁻¹ • u m) (u n) ((‖u n‖ : ℂ)⁻¹),
      inner_smul_left (u m) (u n) ((‖u m‖ : ℂ)⁻¹), horth hmn]
    simp

/-- Physical L² on a nonempty open domain is not finite-dimensional. -/
private theorem not_finiteDimensional_physical {U : Opens Point}
    (hn : (U : Set Point).Nonempty) : ¬ FiniteDimensional ℂ (Physical U) := by
  obtain ⟨w, hw⟩ := exists_orthonormal_test_sequence hn
  intro hfd
  let _ := hfd
  have hfin : Finite ℕ := hw.linearIndependent.finite
  exact not_finite ℕ

/-- An eigenvalue in the subtype has a corresponding nonzero eigenvector. -/
private theorem exists_eigenvector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →L[ℂ] E} (μ : Eigenvalues (T : Module.End ℂ E)) :
    ∃ v, HasEigenvector (T : Module.End ℂ E) μ v :=
  Module.End.HasEigenvalue.exists_hasEigenvector (Module.End.hasEigenvalue_iff.mp μ.prop)

/-- An injective continuous linear map has no zero eigenvalue. -/
private theorem eigenvalue_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →L[ℂ] E} (hT : Function.Injective T) (μ : Eigenvalues (T : Module.End ℂ E)) :
    (μ : ℂ) ≠ 0 := by
  intro hzero
  obtain ⟨v, hv, hv0⟩ := exists_eigenvector μ
  have hTv : T v = 0 := by
    rw [mem_eigenspace_iff, hzero, zero_smul] at hv
    exact hv
  exact hv0 (hT (by simpa using hTv))

/-- A compact operator has only finitely many members of an orthonormal eigenfamily whose
eigenvalues have norm above a positive threshold. -/
private theorem finite_orthonormal_eigenfamily {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsCompactOperator T)
    {v : ι → E} (hv : Orthonormal ℂ v) {a : ι → ℂ} (ha : ∀ j, T (v j) = a j • v j)
    {c : ℝ} (hc : 0 < c) : {j : ι | c ≤ ‖a j‖}.Finite := by
  by_contra hfin
  let _ : Infinite {j : ι | c ≤ ‖a j‖} := Set.Infinite.to_subtype hfin
  let e : ℕ → {j : ι | c ≤ ‖a j‖} := Infinite.natEmbedding _
  let y (n : ℕ) : E := T (v (e n).1)
  obtain ⟨K, hK, hKy⟩ := hT.image_closedBall_subset_compact 1
  have hyK (n : ℕ) : y n ∈ K := hKy ⟨v (e n).1, by
    simp [Metric.mem_closedBall, hv.1], rfl⟩
  obtain ⟨z, hzK, φ, hφ, hyφ⟩ := hK.tendsto_subseq hyK
  have hsep : Pairwise fun m n => c ≤ dist (y m) (y n) := by
    intro m n hmn
    have hjk : (e m).1 ≠ (e n).1 := fun h =>
      hmn ((Infinite.natEmbedding _).injective (Subtype.ext h))
    have hi : inner ℂ (a (e m).1 • v (e m).1) (a (e n).1 • v (e n).1) = 0 := by
      rw [inner_smul_right (a (e m).1 • v (e m).1) (v (e n).1) (a (e n).1),
        inner_smul_left (v (e m).1) (v (e n).1) (a (e m).1), hv.2 hjk]
      simp
    have hsq : ‖y m - y n‖ ^ 2 = ‖a (e m).1‖ ^ 2 + ‖a (e n).1‖ ^ 2 := by
      dsimp only [y]
      rw [ha, ha, @norm_sub_sq ℂ, hi]
      simp only [norm_smul, hv.1, mul_one, map_zero, mul_zero, sub_zero]
    have hm : c ≤ ‖a (e m).1‖ := (e m).2
    have hn : c ≤ ‖a (e n).1‖ := (e n).2
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (y m - y n)]
  have hC := hyφ.cauchySeq
  rw [Metric.cauchySeq_iff'] at hC
  obtain ⟨N, hN⟩ := hC c hc
  have hlt := hN (N + 1) (by omega)
  exact (not_lt_of_ge (hsep (hφ.injective.ne (by omega)))) hlt

/-- Every resolvent eigenvalue is real. -/
private theorem resolvent_eigenvalue_real {U : Opens Point}
    (μ : Eigenvalues (resolvent U : Module.End ℂ (Physical U))) :
    ((μ : ℂ).re : ℂ) = (μ : ℂ) := by
  exact RCLike.conj_eq_iff_re.mp
    ((resolvent_selfAdjoint U).isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_iff.mp μ.prop))

/-- Resolvent eigenvalues on a bounded open domain have positive real part. -/
private theorem resolvent_eigenvalue_pos {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point))
    (μ : Eigenvalues (resolvent U : Module.End ℂ (Physical U))) : 0 < (μ : ℂ).re := by
  have hμreal : HasEigenvalue (resolvent U : Module.End ℂ (Physical U)) ((μ : ℂ).re) := by
    rw [resolvent_eigenvalue_real μ]
    exact Module.End.hasEigenvalue_iff.mp μ.prop
  have hn : 0 ≤ (μ : ℂ).re := eigenvalue_nonneg_of_nonneg hμreal
    (resolvent_positive (U := U))
  have h0 : (μ : ℂ) ≠ 0 := eigenvalue_ne_zero (resolvent_injective hU) μ
  have hre : (μ : ℂ).re ≠ 0 := by
    intro h
    apply h0
    rw [← resolvent_eigenvalue_real μ, h]
    simp
  exact lt_of_le_of_ne hn (Ne.symm hre)

/-- Eigenvectors counted with multiplicity: an eigenvalue and an index in its finite eigenspace. -/
private abbrev SpectralIndex (U : Opens Point) :=
  Σ μ : Eigenvalues (resolvent U : Module.End ℂ (Physical U)),
    Fin (Module.finrank ℂ (eigenspace (resolvent U : Module.End ℂ (Physical U)) μ))

/-- Compactness makes every nonzero resolvent eigenspace finite-dimensional. -/
private theorem finiteDimensional_resolvent_eigenspace {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point))
    (μ : Eigenvalues (resolvent U : Module.End ℂ (Physical U))) :
    FiniteDimensional ℂ (eigenspace (resolvent U : Module.End ℂ (Physical U)) μ) :=
  ContinuousLinearMap.finite_dimensional_eigenspace (CellRellich.resolvent_compact hU) (μ : ℂ)
    (eigenvalue_ne_zero (resolvent_injective hU) μ)

/-- The orthonormal eigenvector selected by an eigenvalue-with-multiplicity index. -/
private abbrev spectralVector {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    (j : SpectralIndex U) : Physical U :=
  let _ : FiniteDimensional ℂ (eigenspace (resolvent U : Module.End ℂ (Physical U)) j.1) :=
    finiteDimensional_resolvent_eigenspace hU j.1
  (stdOrthonormalBasis ℂ (eigenspace (resolvent U : Module.End ℂ (Physical U)) j.1) j.2 :
    Physical U)

/-- Each selected spectral vector lies in the eigenspace named by its first index. -/
private theorem spectralVector_mem {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    (j : SpectralIndex U) :
    spectralVector hU j ∈ eigenspace (resolvent U : Module.End ℂ (Physical U)) j.1 := by
  let _ : ∀ μ : Eigenvalues (resolvent U : Module.End ℂ (Physical U)),
      FiniteDimensional ℂ (eigenspace (resolvent U : Module.End ℂ (Physical U)) μ) :=
    fun μ => finiteDimensional_resolvent_eigenspace hU μ
  exact (stdOrthonormalBasis ℂ (eigenspace (resolvent U : Module.End ℂ (Physical U)) j.1)
    j.2).property

/-- The family of spectral vectors is orthonormal, both within and across eigenspaces. -/
private theorem spectralVector_orthonormal {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) : Orthonormal ℂ (spectralVector hU) := by
  constructor
  · intro j
    let _ := finiteDimensional_resolvent_eigenspace hU j.1
    simpa only [spectralVector, Submodule.coe_norm] using
      (stdOrthonormalBasis ℂ (eigenspace (resolvent U : Module.End ℂ (Physical U)) j.1)).orthonormal.1
        j.2
  · intro j k hjk
    by_cases hμ : j.1 = k.1
    · cases j with | mk μ i =>
      cases k with | mk ν l =>
      dsimp only at hμ hjk ⊢
      subst ν
      let _ := finiteDimensional_resolvent_eigenspace hU μ
      have hil : i ≠ l := by
        intro h
        subst l
        exact hjk rfl
      simpa only [spectralVector, ← Submodule.coe_inner] using
        (stdOrthonormalBasis ℂ (eigenspace (resolvent U : Module.End ℂ (Physical U)) μ)).orthonormal.2
          hil
    · exact (resolvent_selfAdjoint U).isSymmetric.orthogonalFamily_eigenspaces' hμ
        ⟨spectralVector hU j, spectralVector_mem hU j⟩
        ⟨spectralVector hU k, spectralVector_mem hU k⟩

/-- The span of the spectral vectors has trivial orthogonal complement. -/
private theorem spectralVector_span_orthogonal {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) :
    (Submodule.span ℂ (Set.range (spectralVector hU)))ᗮ = ⊥ := by
  let _ : ∀ μ : Eigenvalues (resolvent U : Module.End ℂ (Physical U)),
      FiniteDimensional ℂ (eigenspace (resolvent U : Module.End ℂ (Physical U)) μ) :=
    fun μ => finiteDimensional_resolvent_eigenspace hU μ
  have hle : (⨆ μ : Eigenvalues (resolvent U : Module.End ℂ (Physical U)),
      eigenspace (resolvent U : Module.End ℂ (Physical U)) μ) ≤
      Submodule.span ℂ (Set.range (spectralVector hU)) := by
    apply iSup_le
    intro μ x hx
    let y : eigenspace (resolvent U : Module.End ℂ (Physical U)) μ := ⟨x, hx⟩
    change (y : Physical U) ∈ Submodule.span ℂ (Set.range (spectralVector hU))
    have hy : y ∈ Submodule.span ℂ (Set.range (stdOrthonormalBasis ℂ
        (eigenspace (resolvent U : Module.End ℂ (Physical U)) μ))) := by
      rw [← OrthonormalBasis.coe_toBasis,
        (stdOrthonormalBasis ℂ (eigenspace (resolvent U : Module.End ℂ (Physical U)) μ)).toBasis.span_eq]
      trivial
    exact Submodule.span_induction
      (s := Set.range (stdOrthonormalBasis ℂ
        (eigenspace (resolvent U : Module.End ℂ (Physical U)) μ)))
      (p := fun y _ => (y : Physical U) ∈ Submodule.span ℂ (Set.range (spectralVector hU)))
      (fun y hy => by
        obtain ⟨i, rfl⟩ := hy
        exact Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩)
      (Submodule.zero_mem _)
      (fun x y _ _ hx hy => Submodule.add_mem _ hx hy)
      (fun a x _ hx => Submodule.smul_mem _ a hx) hy
  have hspec : (⨆ μ : Eigenvalues (resolvent U : Module.End ℂ (Physical U)),
      eigenspace (resolvent U : Module.End ℂ (Physical U)) μ)ᗮ = ⊥ := by
    change (⨆ μ : {μ : ℂ // eigenspace (resolvent U : Module.End ℂ (Physical U)) μ ≠ ⊥},
      eigenspace (resolvent U : Module.End ℂ (Physical U)) μ)ᗮ = ⊥
    rw [iSup_ne_bot_subtype]
    exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      (CellRellich.resolvent_compact hU) (resolvent_selfAdjoint U).isSymmetric
  apply le_antisymm _ bot_le
  rw [← hspec]
  exact Submodule.orthogonal_le hle

/-- The complete orthonormal family before sorting its eigenvalues. -/
private def unsortedEigenbasis {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point)) :
    HilbertBasis (SpectralIndex U) ℂ (Physical U) :=
  HilbertBasis.mkOfOrthogonalEqBot (spectralVector_orthonormal hU)
    (spectralVector_span_orthogonal hU)

/-- The unsorted basis evaluates to the chosen spectral vectors. -/
private theorem unsortedEigenbasis_apply {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) (j : SpectralIndex U) :
    unsortedEigenbasis hU j = spectralVector hU j := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (spectralVector_orthonormal hU)
    (spectralVector_span_orthogonal hU)) j

/-- A nonempty open domain has infinitely many spectral vectors with multiplicity. -/
private theorem infinite_spectralIndex {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    (hn : (U : Set Point).Nonempty) : Infinite (SpectralIndex U) := by
  refine not_finite_iff_infinite.mp fun hfin => ?_
  let _ := hfin
  let _ : Fintype (SpectralIndex U) := Fintype.ofFinite _
  exact not_finiteDimensional_physical hn
    (unsortedEigenbasis hU).toOrthonormalBasis.toBasis.finiteDimensional_of_finite

/-- The Dirichlet eigenvalue is the reciprocal of the real resolvent eigenvalue. -/
private def spectralValue {U : Opens Point} (j : SpectralIndex U) : ℝ := ((j.1 : ℂ).re)⁻¹

/-- Every Dirichlet eigenvalue is positive. -/
private theorem spectralValue_pos {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    (j : SpectralIndex U) : 0 < spectralValue j :=
  inv_pos.mpr (resolvent_eigenvalue_pos hU j.1)

/-- The resolvent equation for a selected spectral vector. -/
private theorem spectralVector_eigen {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    (j : SpectralIndex U) :
    resolvent U (spectralVector hU j) = (j.1 : ℂ) • spectralVector hU j :=
  mem_eigenspace_iff.mp (spectralVector_mem hU j)

/-- A selected spectral vector satisfies the Friedrichs graph eigenvalue equation. -/
private theorem spectralVector_graph {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    (j : SpectralIndex U) :
    graph U (spectralVector hU j) ((spectralValue j : ℂ) • spectralVector hU j) := by
  apply (graph_iff_resolvent _ _).mpr
  rw [map_smul, spectralVector_eigen hU j, smul_smul, ← resolvent_eigenvalue_real j.1]
  have hre : (j.1 : ℂ).re ≠ 0 := (resolvent_eigenvalue_pos hU j.1).ne'
  simp only [spectralValue, Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hre),
    one_smul]

/-- Only finitely many spectral vectors have Dirichlet eigenvalue below a fixed bound. -/
private theorem finite_spectralValue_le {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) (r : ℝ) :
    {j : SpectralIndex U | spectralValue j ≤ r}.Finite := by
  by_cases hr : 0 < r
  · apply (finite_orthonormal_eigenfamily (CellRellich.resolvent_compact hU)
      (spectralVector_orthonormal hU) (spectralVector_eigen hU) (inv_pos.mpr hr)).subset
    intro j hj
    have hre := resolvent_eigenvalue_pos hU j.1
    have hnorm : ‖(j.1 : ℂ)‖ = (j.1 : ℂ).re := by
      conv_lhs => rw [← resolvent_eigenvalue_real j.1]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre]
    change r⁻¹ ≤ ‖(j.1 : ℂ)‖
    rw [hnorm]
    change spectralValue j ≤ r at hj
    exact (inv_le_comm₀ hre hr).mp hj
  · have he : {j : SpectralIndex U | spectralValue j ≤ r} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact (not_le_of_gt ((le_of_not_gt hr).trans_lt (spectralValue_pos hU j))) hj
    rw [he]
    exact Set.finite_empty

/-- A least value outside a finite set of indices, which is nonempty for an infinite index type. -/
private theorem minimumRemaining {ι : Type*} [Infinite ι] (f : ι → ℝ) [Northcott f]
    (s : Finset ι) : ∃ a, a ∉ s ∧ ∀ a', a' ∉ s → f a ≤ f a' :=
  Northcott.exists_min_image f {x | x ∉ s} s.finite_toSet.infinite_compl.nonempty

/-- The least remaining index chosen after a finite prefix. -/
private def sortedChoice {ι : Type*} [Infinite ι] (f : ι → ℝ) [Northcott f]
    (s : Finset ι) : ι := Classical.choose (minimumRemaining f s)

/-- The chosen least remaining index does not occur in the prefix. -/
private theorem sortedChoice_notMem {ι : Type*} [Infinite ι] (f : ι → ℝ) [Northcott f]
    (s : Finset ι) : sortedChoice f s ∉ s :=
  (Classical.choose_spec (minimumRemaining f s)).1

/-- The chosen remaining value is no larger than every other remaining value. -/
private theorem sortedChoice_min {ι : Type*} [Infinite ι] (f : ι → ℝ) [Northcott f]
    (s : Finset ι) {x : ι} (hx : x ∉ s) : f (sortedChoice f s) ≤ f x :=
  (Classical.choose_spec (minimumRemaining f s)).2 x hx

/-- The finite set of indices selected before each stage. -/
private def sortedPrefixes {ι : Type*} [Infinite ι] (f : ι → ℝ) [Northcott f] : ℕ → Finset ι := by
  classical
  intro n
  induction n with
  | zero => exact ∅
  | succ n ih => exact insert (sortedChoice f ih) ih

/-- The successively selected least remaining indices. -/
private def sortedSequence {ι : Type*} [Infinite ι] (f : ι → ℝ) [Northcott f] (n : ℕ) : ι :=
  sortedChoice f (sortedPrefixes f n)

/-- Selection makes the prefixes grow by one new index at each stage. -/
private theorem sortedPrefixes_mono {ι : Type*} [Infinite ι] (f : ι → ℝ) [Northcott f] :
    Monotone (sortedPrefixes f) := by
  classical
  apply monotone_nat_of_le_succ
  intro n
  exact Finset.subset_insert _ _

/-- Membership in a prefix means being one of the earlier selected indices. -/
private theorem mem_sortedPrefixes {ι : Type*} [Infinite ι] (f : ι → ℝ) [Northcott f]
    (n : ℕ) (i : ι) : i ∈ sortedPrefixes f n ↔ ∃ k < n, sortedSequence f k = i := by
  classical
  induction n with
  | zero => simp [sortedPrefixes]
  | succ n ih =>
      rw [show sortedPrefixes f (n + 1) =
        insert (sortedSequence f n) (sortedPrefixes f n) from rfl, Finset.mem_insert, ih]
      constructor
      · intro h
        rcases h with h | ⟨k, hk, hki⟩
        · exact ⟨n, Nat.lt_succ_self n, h.symm⟩
        · exact ⟨k, hk.trans (Nat.lt_succ_self n), hki⟩
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact Or.inr ⟨k, hk, rfl⟩
        · exact Or.inl rfl

/-- An earlier selected index belongs to every later prefix. -/
private theorem sortedSequence_mem_of_lt {ι : Type*} [Infinite ι] (f : ι → ℝ) [Northcott f]
    {m n : ℕ} (h : m < n) : sortedSequence f m ∈ sortedPrefixes f n := by
  apply sortedPrefixes_mono f h
  exact (mem_sortedPrefixes f (m + 1) (sortedSequence f m)).mpr ⟨m, Nat.lt_succ_self m, rfl⟩

/-- The least-remaining enumeration is injective. -/
private theorem sortedSequence_injective {ι : Type*} [Infinite ι] (f : ι → ℝ) [Northcott f] :
    Function.Injective (sortedSequence f) := by
  intro m n heq
  by_contra hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · have hm := sortedSequence_mem_of_lt f h
    rw [heq] at hm
    exact sortedChoice_notMem f (sortedPrefixes f n) hm
  · have hn := sortedSequence_mem_of_lt f h
    rw [← heq] at hn
    exact sortedChoice_notMem f (sortedPrefixes f m) hn

/-- Successive selected values are nondecreasing. -/
private theorem sortedSequence_monotone {ι : Type*} [Infinite ι] (f : ι → ℝ) [Northcott f] :
    Monotone (f ∘ sortedSequence f) := by
  apply monotone_nat_of_le_succ
  intro n
  apply sortedChoice_min
  intro hmem
  have hnot := sortedChoice_notMem f (sortedPrefixes f (n + 1))
  exact hnot (sortedPrefixes_mono f (Nat.le_succ n) hmem)

/-- Every index occurs in the least-remaining enumeration. -/
private theorem sortedSequence_surjective {ι : Type*} [Infinite ι] (f : ι → ℝ) [Northcott f] :
    Function.Surjective (sortedSequence f) := by
  intro i
  by_contra hi
  have hiprefix (n : ℕ) : i ∉ sortedPrefixes f n := by
    intro h
    obtain ⟨k, _, hki⟩ := (mem_sortedPrefixes f n i).mp h
    exact hi ⟨k, hki⟩
  have hle (n : ℕ) : f (sortedSequence f n) ≤ f i := sortedChoice_min f _ (hiprefix n)
  have hrange : Set.range (sortedSequence f) ⊆ {j | f j ≤ f i} := by
    rintro _ ⟨n, rfl⟩
    exact hle n
  exact (Set.infinite_range_of_injective (sortedSequence_injective f)).not_finite
    ((Northcott.finite_le (h := f) (f i)).subset hrange)

/-- A finite-sublevel function on an infinite type has a monotone enumeration tending to infinity. -/
private theorem exists_sortedEquiv {ι : Type*} [Infinite ι] (f : ι → ℝ)
    (hf : ∀ r, {j | f j ≤ r}.Finite) :
    ∃ e : ℕ ≃ ι, Monotone (f ∘ e) ∧ Tendsto (f ∘ e) atTop atTop := by
  let _ : Northcott f := ⟨hf⟩
  let e : ℕ ≃ ι := Equiv.ofBijective (sortedSequence f)
    ⟨sortedSequence_injective f, sortedSequence_surjective f⟩
  refine ⟨e, ?_, ?_⟩
  · exact sortedSequence_monotone f
  · have hdiv : Tendsto f cofinite atTop := (northcott_iff_tendsto f).mp inferInstance
    have hecof : Tendsto (sortedSequence f) atTop cofinite :=
      Nat.cofinite_eq_atTop ▸ (sortedSequence_injective f).tendsto_cofinite
    exact hdiv.comp hecof

/-- The spectral vectors have an enumeration with nondecreasing eigenvalues tending to infinity. -/
private theorem exists_sortedSpectralEquiv {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) (hn : (U : Set Point).Nonempty) :
    ∃ e : ℕ ≃ SpectralIndex U, Monotone (spectralValue ∘ e) ∧
      Tendsto (spectralValue ∘ e) atTop atTop := by
  let _ := infinite_spectralIndex hU hn
  exact exists_sortedEquiv spectralValue (finite_spectralValue_le hU)

/-- A complete orthonormal Dirichlet eigenbasis with its increasingly ordered eigenvalues. -/
structure DirichletEigenbasis (U : Opens Point) where
  /-- The eigenfunctions form a complete orthonormal Hilbert basis of physical L². -/
  basis : HilbertBasis ℕ ℂ (Physical U)
  /-- The Dirichlet eigenvalue attached to each basis vector. -/
  value : ℕ → ℝ
  /-- Each basis vector satisfies the Friedrichs graph eigenvalue equation. -/
  graph_eigen : ∀ n, graph U (basis n) ((value n : ℂ) • basis n)
  /-- Every Dirichlet eigenvalue is strictly positive. -/
  value_pos : ∀ n, 0 < value n
  /-- Eigenvalues are listed in nondecreasing order. -/
  value_monotone : Monotone value
  /-- The ordered eigenvalues tend to infinity. -/
  value_tendsto : Tendsto value atTop atTop

/-- On every bounded nonempty open subset of three-space the Dirichlet Laplacian has a complete
orthonormal basis of eigenfunctions, and its eigenvalues are positive, nondecreasing, and tend to
infinity. -/
theorem exists_dirichletEigenbasis {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    (hn : (U : Set Point).Nonempty) : Nonempty (DirichletEigenbasis U) := by
  obtain ⟨e, hm, ht⟩ := exists_sortedSpectralEquiv hU hn
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range ((unsortedEigenbasis hU) ∘ e))).topologicalClosure := by
    rw [e.surjective.range_comp]
    exact (unsortedEigenbasis hU).dense_span.ge
  let b : HilbertBasis ℕ ℂ (Physical U) :=
    HilbertBasis.mk ((unsortedEigenbasis hU).orthonormal.comp e e.injective) hsp
  have hb (n : ℕ) : b n = unsortedEigenbasis hU (e n) := by
    simp only [b, HilbertBasis.coe_mk, Function.comp_apply]
  refine ⟨{
    basis := b
    value := spectralValue ∘ e
    graph_eigen := ?_
    value_pos := ?_
    value_monotone := hm
    value_tendsto := ht }⟩
  · intro n
    rw [hb, unsortedEigenbasis_apply, Function.comp_apply]
    exact spectralVector_graph hU (e n)
  · intro n
    exact spectralValue_pos hU (e n)

/-- Each real number is the eigenvalue of only finitely many members of a Dirichlet eigenbasis. -/
theorem DirichletEigenbasis.finite_value_fiber {U : Opens Point} (B : DirichletEigenbasis U)
    (r : ℝ) : {n | B.value n = r}.Finite := by
  have hev : ∀ᶠ n in atTop, r < B.value n := B.value_tendsto.eventually (eventually_gt_atTop r)
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hfin : {n | B.value n ≤ r}.Finite := by
    apply (Set.finite_Iio N).subset
    intro n hn
    by_contra hnn
    exact (not_lt_of_ge hn) (hN n (le_of_not_gt hnn))
  exact hfin.subset fun n hn => hn.le

end HearingTetrahedra.Dirichlet
