import HearingTetrahedra.Wave.PeriodicTrace.PlaneWaves
import HearingTetrahedra.Wave.LocalModel.ImageCore
import HearingTetrahedra.Wave.LocalModel.Comparison

/-!
# Isometric placement of represented forms

If a mode family represents the Dirichlet form of an open set, then the family moved by an
affine isometry represents the form of the moved set.
-/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff Distributions InnerProductSpace ComplexConjugate
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

open PeriodicTrace

/-- The change of the coordinates of a complex gradient under a linear isometry. -/
def turnLinear (A : Point ≃ₗᵢ[ℝ] Point) : Jet →ₗ[ℂ] Jet where
  toFun z := WithLp.toLp 2 fun i => ∑ j, ((⟪A (frame i), frame j⟫_ℝ : ℝ) : ℂ) * z j
  map_add' z z' := by
    ext i
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The gradient of a composition with an isometry. -/
theorem samples_comp (A : Point ≃ₗᵢ[ℝ] Point) (d : Point →L[ℝ] ℂ) :
    samples (d.comp (A : Point →L[ℝ] Point)) = turnLinear A (samples d) := by
  ext i
  change d (A (frame i)) = ∑ j, ((⟪A (frame i), frame j⟫_ℝ : ℝ) : ℂ) * d (frame j)
  conv_lhs => rw [← frame.sum_repr (A (frame i)), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Complex.real_smul, frame.repr_apply_apply, real_inner_comm]

/-- The change of coordinates preserves inner products. -/
theorem inner_turnLinear (A : Point ≃ₗᵢ[ℝ] Point) (z z' : Jet) :
    ⟪turnLinear A z, turnLinear A z'⟫_ℂ = ⟪z, z'⟫_ℂ := by
  let c (i j : Fin 3) : ℝ := ⟪A (frame i), frame j⟫_ℝ
  have hc (j k : Fin 3) : ∑ i, c i j * c i k = if j = k then 1 else 0 := by
    have h1 := (frame.map A).sum_inner_mul_inner (frame j) (frame k)
    have h2 := orthonormal_iff_ite.mp frame.orthonormal j k
    rw [h2] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪A (frame i), frame j⟫_ℝ * _ = ⟪frame j, frame.map A i⟫_ℝ * _
    rw [real_inner_comm (frame j)]
    rfl
  have h3 (i : Fin 3) : turnLinear A z i = ∑ j, (c i j : ℂ) * z j := rfl
  have h4 (i : Fin 3) : turnLinear A z' i = ∑ j, (c i j : ℂ) * z' j := rfl
  simp only [PiLp.inner_apply, RCLike.inner_apply, h3, h4, map_sum, map_mul, Complex.conj_ofReal,
    Finset.sum_mul_sum]
  calc
    _ = ∑ j, ∑ k, ((∑ i, c i j * c i k : ℝ) : ℂ) * (z' j * conj (z k)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [hc, if_pos rfl, Complex.ofReal_one, one_mul]
      · intro k _ hk
        rw [hc, if_neg hk.symm, Complex.ofReal_zero, zero_mul]
      · exact fun h => (h (Finset.mem_univ j)).elim

/-- The change of coordinates as an isometry. -/
def turn (A : Point ≃ₗᵢ[ℝ] Point) : Jet →ₗᵢ[ℂ] Jet :=
  (turnLinear A).isometryOfInner (inner_turnLinear A)

variable (e : Point ≃ᵃⁱ[ℝ] Point)

/-- The derivative of an affine isometry is its linear part. -/
theorem hasFDerivAt_affine (x : Point) :
    HasFDerivAt e (e.linearIsometryEquiv : Point →L[ℝ] Point) x := by
  have h : (e : Point → Point) = fun y => e.linearIsometryEquiv y + e 0 := by
    funext y
    have h1 := e.map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at h1
    exact h1
  rw [h]
  exact (e.linearIsometryEquiv : Point →L[ℝ] Point).hasFDerivAt.add_const _

/-- Composition of square integrable fields with an affine isometry. -/
def moved (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] : Ambient V →ₗᵢ[ℂ] Ambient V :=
  Lp.compMeasurePreservingₗᵢ ℂ e (measurePreserving_affine e)

/-- Pointwise value of the composition. -/
theorem coeFn_moved {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (w : Ambient V) :
    moved e V w =ᵐ[volume] fun x => w (e x) :=
  Lp.coeFn_compMeasurePreserving w (measurePreserving_affine e)

/-- Composition of a gradient with an affine isometry, in the moved coordinates. -/
def movedGradient : Ambient Jet →L[ℂ] Ambient Jet :=
  (ContinuousLinearMap.compLpL 2 volume
    (turn e.linearIsometryEquiv).toContinuousLinearMap).comp
    (moved e Jet).toContinuousLinearMap

/-- Pointwise value of the moved gradient. -/
theorem coeFn_movedGradient (G : Ambient Jet) :
    movedGradient e G =ᵐ[volume] fun x => turn e.linearIsometryEquiv (G (e x)) := by
  have h1 := ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := (volume : Measure Point))
    (turn e.linearIsometryEquiv).toContinuousLinearMap (moved e Jet G)
  filter_upwards [h1, coeFn_moved e G] with x h2 h3
  change ContinuousLinearMap.compLpL 2 volume _ (moved e Jet G) x = _
  rw [h2, h3]
  rfl

/-- The moved gradient preserves inner products. -/
theorem inner_movedGradient (G G' : Ambient Jet) :
    ⟪movedGradient e G, movedGradient e G'⟫_ℂ = ⟪G, G'⟫_ℂ := by
  rw [← (moved e Jet).inner_map_map G G', L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_movedGradient e G, coeFn_movedGradient e G', coeFn_moved e G,
    coeFn_moved e G'] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, (turn e.linearIsometryEquiv).inner_map_map]

variable {U U' : Opens Point}

/-- The class of a moved test function. -/
theorem testLp_pullTest (h : e ⁻¹' (U : Set Point) ⊆ U') (f : 𝓓(U, ℂ)) :
    testLp U' (ImageCore.pullTest e h f) = moved e ℂ (testLp U f) := by
  apply Lp.ext
  filter_upwards [coeFn_testLp (ImageCore.pullTest e h f), coeFn_moved e (testLp U f),
    (measurePreserving_affine e).quasiMeasurePreserving.ae (coeFn_testLp f)] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- The gradient of a moved test function. -/
theorem gradientLp_pullTest (h : e ⁻¹' (U : Set Point) ⊆ U') (f : 𝓓(U, ℂ)) :
    gradientLp U' (ImageCore.pullTest e h f) = movedGradient e (gradientLp U f) := by
  apply Lp.ext
  filter_upwards [coeFn_gradientLp (ImageCore.pullTest e h f),
    coeFn_movedGradient e (gradientLp U f),
    (measurePreserving_affine e).quasiMeasurePreserving.ae (coeFn_gradientLp f)] with x h1 h2 h3
  rw [h1, h2, h3]
  have hd : HasFDerivAt (ImageCore.pullTest e h f)
      ((fderiv ℝ f (e x)).comp (e.linearIsometryEquiv : Point →L[ℝ] Point)) x :=
    ((f.contDiff.differentiable (by simp) (e x)).hasFDerivAt).comp x (hasFDerivAt_affine e x)
  rw [hd.fderiv, samples_comp]
  rfl

/-- The form domain moves with the open set. -/
theorem InForm.moved {w : Ambient ℂ} {G : Ambient Jet} (hw : InForm U w G)
    (h : e ⁻¹' (U : Set Point) ⊆ U') :
    InForm U' (LocalModel.moved e ℂ w) (movedGradient e G) := by
  have hc : Continuous fun p : Ambient ℂ × Ambient Jet =>
      (LocalModel.moved e ℂ p.1, movedGradient e p.2) :=
    ((LocalModel.moved e ℂ).continuous.comp continuous_fst).prodMk
      ((movedGradient e).continuous.comp continuous_snd)
  refine map_mem_closure (f := fun p : Ambient ℂ × Ambient Jet =>
    (LocalModel.moved e ℂ p.1, movedGradient e p.2)) hc hw ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨ImageCore.pullTest e h f, by
    simp only [testLp_pullTest e h f, gradientLp_pullTest e h f]⟩

/-- Weak solutions move with the open set. -/
theorem Resolves.moved {l : ℝ} {u w : Ambient ℂ} {G : Ambient Jet} (hw : Resolves U l u w G)
    (h : (U' : Set Point) = e ⁻¹' U) :
    Resolves U' l (LocalModel.moved e ℂ u) (LocalModel.moved e ℂ w) (movedGradient e G) := by
  refine ⟨hw.inForm.moved e h.ge, fun f => ?_⟩
  have h' : e.symm ⁻¹' (U' : Set Point) ⊆ U := by
    rw [h]
    intro x hx
    simpa using hx
  let g : 𝓓(U, ℂ) := ImageCore.pullTest e.symm h' f
  have hg : ImageCore.pullTest e h.ge g = f := by
    apply TestFunction.ext
    intro x
    change f (e.symm (e x)) = f x
    rw [e.symm_apply_apply]
  have h1 := hw.weak g
  rw [← hg, testLp_pullTest e h.ge g, gradientLp_pullTest e h.ge g, inner_movedGradient,
    (LocalModel.moved e ℂ).inner_map_map, (LocalModel.moved e ℂ).inner_map_map]
  exact h1

/-- A mode family moved by an isometry represents the form of the moved open set. -/
theorem Represents.moved {F F' : GapModes} (hF : Represents F U)
    (h : (U' : Set Point) = e ⁻¹' U) (hμ : F'.measure = F.measure)
    (hω : F'.frequency = F.frequency) (hm : ∀ a x, F'.mode a x = F.mode a (e x)) :
    Represents F' U' := by
  have hcoef (u : Point → ℂ) : F'.coefficient u = F.coefficient (u ∘ e.symm) := by
    funext a
    have h1 := (measurePreserving_affine e).integral_comp
      e.toHomeomorph.measurableEmbedding (fun z => conj (F.mode a z) * (u ∘ e.symm) z)
    simp only [Function.comp, AffineIsometryEquiv.symm_apply_apply] at h1
    simp only [GapModes.coefficient, hm, Function.comp]
    exact h1
  have hsupp {u : Point → ℂ} (hu : ∃ R, Function.support u ⊆ Metric.closedBall 0 R) :
      ∃ R, Function.support (u ∘ e.symm) ⊆ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hu
    refine ⟨R + dist (e 0) 0, fun z hz => ?_⟩
    have h1 := Metric.mem_closedBall.mp (hR hz)
    rw [Metric.mem_closedBall]
    calc
      dist z 0 ≤ dist z (e 0) + dist (e 0) 0 := dist_triangle _ _ _
      _ = dist (e.symm z) 0 + dist (e 0) 0 := by
        rw [← e.dist_map (e.symm z) 0, e.apply_symm_apply]
      _ ≤ _ := by linarith
  have hmem {u : Point → ℂ} (hu : MemLp u 2 volume) : MemLp (u ∘ e.symm) 2 volume :=
    hu.comp_measurePreserving (measurePreserving_affine e.symm)
  have hback {u : Point → ℂ} (hu : MemLp u 2 volume) :
      LocalModel.moved e ℂ ((hmem hu).toLp _) = hu.toLp u := by
    apply Lp.ext
    filter_upwards [coeFn_moved e ((hmem hu).toLp _), hu.coeFn_toLp,
      (measurePreserving_affine e).quasiMeasurePreserving.ae (hmem hu).coeFn_toLp]
      with x h1 h2 h3
    rw [h1, h2, h3, Function.comp, e.symm_apply_apply]
  refine ⟨fun u hu hu' => ?_, fun l hl u v hu hv hu' hv' => ?_⟩
  · rw [hcoef, hμ]
    exact hF.bessel _ (hmem hu) (hsupp hu')
  · obtain ⟨w, G, hw, h1⟩ := hF.resolvent l hl _ _ (hmem hu) (hmem hv) (hsupp hu') (hsupp hv')
    have h2 := hw.moved e h
    rw [hback hu] at h2
    refine ⟨_, _, h2, ?_⟩
    rw [hcoef, hcoef, hμ, hω, h1, ← hback hv, (LocalModel.moved e ℂ).inner_map_map]

end HearingTetrahedra.Wave.LocalModel
