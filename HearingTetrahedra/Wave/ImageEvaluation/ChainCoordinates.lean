import HearingTetrahedra.Wave.ImageEvaluation.FreeChain
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Coordinates adapted to an isolated closed line

The linear parts of the motions of a chain act on the tuples of vectors by an orthogonal map. If its
fixed vectors are the multiples of the directions `ν` of one closed line, positions and covectors
have coordinates in which the bilinear part of the phase of the chain is the standard inner product,
and the remaining coordinate of each is the multiple of `ν`.
-/

noncomputable section

open MeasureTheory Set Module
open scoped RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m : ℕ}

/-- The tuples of vectors with the sum of the squares of the norms. -/
private abbrev Tuple (m : ℕ) := PiLp 2 fun _ : Fin (m + 1) => Point

private def shiftMap (A : Fin (m + 1) → Point ≃ₗᵢ[ℝ] Point) : Tuple m →ₗ[ℝ] Tuple m where
  toFun x := WithLp.toLp 2 fun j => A j (x (j + 1))
  map_add' x y := by
    ext1 j
    simp
  map_smul' c x := by
    ext1 j
    simp

private theorem inner_shiftMap (A : Fin (m + 1) → Point ≃ₗᵢ[ℝ] Point) (x y : Tuple m) :
    ⟪shiftMap A x, shiftMap A y⟫ = ⟪x, y⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [shiftMap, LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.inner_map_map]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) fun j => ⟪x j, y j⟫

/-- Coordinates of the positions and of the covectors adapted to an isolated closed line. -/
theorem exists_chain_coordinates (A : Fin (m + 1) → Point ≃ₗᵢ[ℝ] Point) {ν : Fin (m + 1) → Point}
    (hν : ∀ j, ‖ν j‖ = 1) (hA : ∀ j, A j (ν (j + 1)) = ν j)
    (hiso : ∀ x : Fin (m + 1) → Point, (∀ j, A j (x (j + 1)) = x j) → ∃ c : ℝ, x = c • ν) :
    ∃ (n : ℕ) (E F : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] (Fin (m + 1) → Point)),
      (∀ t, E (0, t) = t • ν) ∧ (∀ t, F (0, t) = t • ν) ∧
        ∀ y t w u, ∑ j, ⟪F (w, u) j, A j (E (y, t) (j + 1)) - E (y, t) j⟫ = ⟪w, y⟫ := by
  let n₀ : Tuple m := WithLp.toLp 2 ν
  have hn : ⟪n₀, n₀⟫ = ((m + 1 : ℕ) : ℝ) := by
    rw [PiLp.inner_apply]
    simp [n₀, hν]
  have hn0 : ⟪n₀, n₀⟫ ≠ 0 := by
    rw [hn]
    exact Nat.cast_ne_zero.mpr m.succ_ne_zero
  have hfix : shiftMap A n₀ = n₀ := by
    ext1 j
    exact hA j
  let V : Submodule ℝ (Tuple m) := (ℝ ∙ n₀)ᗮ
  have hV (x : Tuple m) : x ∈ V ↔ ⟪n₀, x⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right
  let T : V →ₗ[ℝ] V := ((shiftMap A - LinearMap.id).comp V.subtype).codRestrict V fun x => by
    have h1 : ⟪n₀, shiftMap A x⟫ = ⟪n₀, (x : Tuple m)⟫ := by
      conv_lhs => rw [← hfix]
      exact inner_shiftMap A n₀ x
    rw [hV]
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply,
      LinearMap.id_apply]
    rw [inner_sub_right, h1, sub_self]
  have hT (x : V) : (T x : Tuple m) = shiftMap A x - x := rfl
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : shiftMap A x = x := by
      rw [← sub_eq_zero, ← hT, hx, Submodule.coe_zero]
    obtain ⟨c, hc⟩ := hiso (fun j => (x : Tuple m) j) fun j =>
      congrArg (fun z : Tuple m => z j) h1
    have h2 : (x : Tuple m) = c • n₀ := by
      ext1 j
      exact congrFun hc j
    have h3 := (hV x).mp x.2
    rw [h2, real_inner_smul_right] at h3
    have h4 : c = 0 := (mul_eq_zero.mp h3).resolve_right hn0
    ext1
    rw [h2, h4, zero_smul, Submodule.coe_zero]
  let T' : V ≃ₗ[ℝ] V := LinearEquiv.ofInjectiveEndo T hinj
  let S : (V × ℝ) →ₗ[ℝ] Tuple m := V.subtype.coprod (LinearMap.toSpanSingleton ℝ _ n₀)
  have hS (p : V × ℝ) : S p = (p.1 : Tuple m) + p.2 • n₀ := by
    simp [S, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply]
  have hSb : Function.Bijective S := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨x, t⟩ h
      rw [hS] at h
      have h1 := congrArg (fun z => ⟪n₀, z⟫) h
      simp only [inner_add_right, real_inner_smul_right, (hV x).mp x.2, zero_add,
        inner_zero_right] at h1
      have h2 : t = 0 := (mul_eq_zero.mp h1).resolve_right hn0
      rw [h2, zero_smul, add_zero] at h
      exact Prod.ext (Subtype.ext h) h2
    · intro x
      have h1 : x - (⟪n₀, x⟫ / ⟪n₀, n₀⟫) • n₀ ∈ V := by
        rw [hV, inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hn0, sub_self]
      refine ⟨(⟨_, h1⟩, ⟪n₀, x⟫ / ⟪n₀, n₀⟫), ?_⟩
      rw [hS]
      exact sub_add_cancel _ _
  let S' : (V × ℝ) ≃ₗ[ℝ] Tuple m := LinearEquiv.ofBijective S hSb
  let b := (stdOrthonormalBasis ℝ V).repr
  let ι : Tuple m ≃ₗ[ℝ] (Fin (m + 1) → Point) := WithLp.linearEquiv 2 ℝ _
  let F : (EuclideanSpace ℝ (Fin (finrank ℝ V)) × ℝ) ≃ₗ[ℝ] (Fin (m + 1) → Point) :=
    ((b.symm.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)).trans S').trans ι
  let E : (EuclideanSpace ℝ (Fin (finrank ℝ V)) × ℝ) ≃ₗ[ℝ] (Fin (m + 1) → Point) :=
    (((b.symm.toLinearEquiv.trans T'.symm).prodCongr (LinearEquiv.refl ℝ ℝ)).trans S').trans ι
  have hF (w) (u : ℝ) : WithLp.toLp 2 (F (w, u)) = (b.symm w : Tuple m) + u • n₀ := hS (b.symm w, u)
  have hE (y) (t : ℝ) : WithLp.toLp 2 (E (y, t)) = (T'.symm (b.symm y) : Tuple m) + t • n₀ :=
    hS (T'.symm (b.symm y), t)
  clear_value E F
  refine ⟨finrank ℝ V, E.toContinuousLinearEquiv, F.toContinuousLinearEquiv, fun t => ?_,
    fun t => ?_, fun y t w u => ?_⟩
  · have h := hE 0 t
    rw [map_zero, map_zero, Submodule.coe_zero, zero_add] at h
    exact congrArg WithLp.ofLp h
  · have h := hF 0 t
    rw [map_zero, Submodule.coe_zero, zero_add] at h
    exact congrArg WithLp.ofLp h
  · let x : Tuple m := WithLp.toLp 2 (E (y, t))
    have h1 : shiftMap A x - x = (b.symm y : Tuple m) := by
      have h2 : T (T'.symm (b.symm y)) = b.symm y := T'.apply_symm_apply _
      have h3 := congrArg (Subtype.val) h2
      rw [hT] at h3
      rw [← h3]
      change shiftMap A x - x = _
      rw [show x = (T'.symm (b.symm y) : Tuple m) + t • n₀ from hE y t, map_add, map_smul, hfix]
      abel
    have h4 : ⟪(b.symm w : Tuple m) + u • n₀, (b.symm y : Tuple m)⟫ = ⟪w, y⟫ := by
      rw [inner_add_left, real_inner_smul_left, (hV _).mp (b.symm y).2, mul_zero, add_zero]
      exact b.symm.inner_map_map w y
    calc _ = ⟪(WithLp.toLp 2 (F (w, u)) : Tuple m), shiftMap A x - x⟫ := by
          rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun j _ => rfl
      _ = ⟪(b.symm w : Tuple m) + u • n₀, (b.symm y : Tuple m)⟫ :=
          congrArg₂ (fun p q : Tuple m => ⟪p, q⟫) (hF w u) h1
      _ = ⟪w, y⟫ := h4

/-- An integral in linear coordinates is the integral of the composition up to a constant. -/
theorem exists_integral_coordinates {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (η : Measure W)
    [η.IsAddHaarMeasure] (μ : Measure X) [μ.IsAddHaarMeasure] (E : W ≃L[ℝ] X) :
    ∃ c : ℝ, ∀ f : X → ℂ, ∫ x, f x ∂μ = c * ∫ p, f (E p) ∂η := by
  let μ' : Measure X := η.map E
  have : μ'.IsAddHaarMeasure := E.isAddHaarMeasure_map _
  refine ⟨(μ.addHaarScalarFactor μ' : ℝ), fun f => ?_⟩
  have h1 : μ = μ.addHaarScalarFactor μ' • μ' := Measure.isAddLeftInvariant_eq_smul μ μ'
  have h2 : ∫ x, f x ∂μ' = ∫ p, f (E p) ∂η := integral_map_equiv E.toHomeomorph.toMeasurableEquiv f
  conv_lhs => rw [h1]
  rw [integral_smul_nnreal_measure, h2, NNReal.smul_def, Complex.real_smul]

end HearingTetrahedra.Wave.ImageEvaluation
