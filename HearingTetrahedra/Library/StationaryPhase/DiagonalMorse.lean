import HearingTetrahedra.Library.StationaryPhase.SymmetricDiagonal
import HearingTetrahedra.Library.StationaryPhase.DiagonalMoments
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Diagonal Morse coordinates with parameters

The symmetric form in the joint Morse lemma is diagonalized by its spectral basis. The resulting
map is joint-smooth and has an explicitly invertible spatial derivative at the basepoint. Its
centered phase is a sum of signed squares with nonzero coefficients.
-/

noncomputable section

open Filter Topology
open scoped ContDiff BigOperators

namespace HearingTetrahedra.StationaryPhase

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A nondegenerate critical point has diagonal Morse coordinates jointly smooth
in a finite-dimensional parameter and the spatial variable. -/
theorem exists_diagonal_morse_coordinates {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] (f : P × E → ℝ) (hf : ContDiff ℝ ∞ f)
    (dφ : ∀ p, fderiv ℝ (fun x => f (p, x)) 0 = 0) (p₀ : P)
    (hi : ((2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fun x => f (p₀, x))) 0).IsInvertible) :
    ∃ (q : P × E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (d : Fin (Module.finrank ℝ E) → ℝ)
      (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      ContDiffAt ℝ ∞ q (p₀, 0) ∧ q (p₀, 0) = 0 ∧ (∀ i, d i ≠ 0) ∧
      HasFDerivAt q (e.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ P E)) (p₀, 0) ∧
      ∀ᶠ z in 𝓝 (p₀, 0), f z = f (z.1, 0) + DiagonalMoments.quad d (q z) := by
  let H : Bilinear E := (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fun x => f (p₀, x))) 0
  have hs : ∀ u v, H u v = H v u := by
    intro u v
    have h2 : ContDiff ℝ 2 (fun x => f (p₀, x)) :=
      contDiff_infty.mp (hf.comp (contDiff_const.prodMk contDiff_id)) 2
    have h0 : ContDiffAt ℝ 2 (fun x => f (p₀, x)) 0 := h2.contDiffAt
    have h := ContDiffAt.isSymmSndFDerivAt h0 (by simp) u v
    simp only [H, smul_apply, smul_eq_mul]
    rw [h]
  obtain ⟨e, d, hd, hdiag⟩ := exists_diagonal_form H hs hi
  obtain ⟨q₀, hq, hq0, hqd, hn⟩ := morse_right f hf dφ p₀ hi
  let q : P × E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun z => e (q₀ z)
  have hQ : ContDiffAt ℝ ∞ q (p₀, 0) := e.toContinuousLinearMap.contDiff.contDiffAt.comp (p₀, 0) hq
  have hQ0 : q (p₀, 0) = 0 := by simp [q, hq0]
  have hQd : HasFDerivAt q
      (e.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ P E)) (p₀, 0) :=
    e.toContinuousLinearMap.hasFDerivAt.comp (p₀, 0) hqd
  refine ⟨q, d, e, hQ, hQ0, hd, hQd, ?_⟩
  filter_upwards [hn] with z hz
  rw [hz]
  congr 1
  simp only [q, DiagonalMoments.quad]
  rw [hdiag (q₀ z) (q₀ z)]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The product chart associated with diagonal Morse coordinates. -/
theorem exists_diagonal_morse_chart {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (f : P × E → ℝ) (hf : ContDiff ℝ ∞ f)
    (dφ : ∀ p, fderiv ℝ (fun x => f (p, x)) 0 = 0) (p₀ : P)
    (hi : ((2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fun x => f (p₀, x))) 0).IsInvertible) :
    ∃ (c : OpenPartialHomeomorph (P × E)
        (P × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (d : Fin (Module.finrank ℝ E) → ℝ),
      (p₀, 0) ∈ c.source ∧ c (p₀, 0) = (p₀, 0) ∧ (∀ i, d i ≠ 0) ∧
      ContDiffAt ℝ ∞ c (p₀, 0) ∧ ContDiffAt ℝ ∞ c.symm (c (p₀, 0)) ∧
      ∀ᶠ z in 𝓝 (p₀, 0), f z = f (z.1, 0) + DiagonalMoments.quad d (c z).2 := by
  obtain ⟨q, d, e, hq, hq0, hd, hqd, hn⟩ := exists_diagonal_morse_coordinates f hf dφ p₀ hi
  let eP : (P × E) ≃L[ℝ] (P × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ P) e
  let Q : P × E → P × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun z => (z.1, q z)
  have hQ : ContDiffAt ℝ ∞ Q (p₀, 0) := contDiffAt_fst.prodMk hq
  have hQd : HasFDerivAt Q (eP : (P × E) →L[ℝ]
      (P × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) (p₀, 0) := by
    have heP : (eP : (P × E) →L[ℝ]
        (P × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) =
        (ContinuousLinearMap.fst ℝ P E).prod
          (e.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ P E)) := by
      apply ContinuousLinearMap.ext
      intro z
      rfl
    rw [heP]
    exact hasFDerivAt_fst.prodMk hqd
  let c : OpenPartialHomeomorph (P × E)
      (P × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    hQ.toOpenPartialHomeomorph Q hQd (by simp)
  have hmem : (p₀, 0) ∈ c.source := hQ.mem_toOpenPartialHomeomorph_source hQd (by simp)
  have hc0 : c (p₀, 0) = (p₀, 0) := by simp [c, Q, hq0]
  have hcs : ContDiffAt ℝ ∞ c.symm (c (p₀, 0)) := by
    have hinv : c.symm (c (p₀, 0)) = (p₀, 0) := c.left_inv hmem
    apply c.contDiffAt_symm (c.map_source hmem)
    · rw [hinv]
      exact hQd
    · rw [hinv]
      exact hQ
  refine ⟨c, d, hmem, hc0, hd, hQ, hcs, ?_⟩
  filter_upwards [hn] with z hz
  exact hz

end HearingTetrahedra.StationaryPhase
