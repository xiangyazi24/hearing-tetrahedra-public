/-
This file is adapted from openai/math, https://github.com/openai/math, file
lean/OAI/DifferentialTopology/MorseLemma.lean.
It is licensed under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
Changes: the proofs use Mathlib's Fréchet derivative and inverse function theorem instead of the
interfaces of the original, and the versions with a parameter are new.
-/
import HearingTetrahedra.Library.StationaryPhase.Hadamard
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A smooth quadratic representation at a critical point

Two applications of Hadamard's formula represent a smooth function with zero first derivative by
a smooth family of bilinear forms. Differentiating that identity identifies the value at zero
with half the Hessian. This is the algebraic input to the Morse normalization.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace HearingTetrahedra.StationaryPhase

/-- A continuous bilinear real form. -/
abbrev Bilinear (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Differentiating a smooth quadratic representation identifies the Hessian. -/
theorem hessian_of_quadratic_representation (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (B : E → Bilinear E) (hB : ContDiff ℝ ∞ B)
    (hrepr : ∀ z, f z = f 0 + B z z z) (u v : E) :
    fderiv ℝ (fderiv ℝ f) 0 u v = B 0 u v + B 0 v u := by
  have hfdB : Differentiable ℝ B := hB.differentiable (by simp)
  have hfdF : ContDiff ℝ ∞ (fun x : E => (fderiv ℝ B x) v) :=
    (hB.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hfd₁ : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have m (v : E) : (fun x => fderiv ℝ f x v) =
      fun x => B x x v + (B x v + fderiv ℝ B x v x) x := by
    funext x
    have heq : f = fun z => f 0 + B z z z := funext hrepr
    rw [heq, fderiv_const_add]
    change (fderiv ℝ (fun y => (B y) (id y) (id y)) x) v = _
    rw [fderiv_clm_apply ((hfdB x).clm_apply differentiableAt_id) differentiableAt_id]
    rw [fderiv_clm_apply (hfdB x) differentiableAt_id]
    simp only [fderiv_id, id_eq,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.flip_apply, add_apply]
  let D₁ : E → ℝ := fun x => B x x v
  let D₂ : E → E →L[ℝ] ℝ := fun x => B x v
  let D₃ : E → E →L[ℝ] ℝ := fun x => fderiv ℝ B x v x
  let D₄ : E → E →L[ℝ] ℝ := fun x => D₂ x + D₃ x
  have hB' : HasFDerivAt B (fderiv ℝ B 0) 0 := (hfdB 0).hasFDerivAt
  have hD₁ : HasFDerivAt D₁ ((B 0).flip v) 0 := by
    have h := (hB'.clm_apply (hasFDerivAt_id (0 : E))).clm_apply
      (hasFDerivAt_const v (0 : E))
    simpa [D₁] using h
  have hD₂ : DifferentiableAt ℝ D₂ 0 := (hfdB 0).clm_apply (differentiableAt_const v)
  have hD₃ : DifferentiableAt ℝ D₃ 0 :=
    (hfdF.clm_apply contDiff_id).differentiable (by simp) 0
  have hD₄ : HasFDerivAt (fun x => D₄ x x) (B 0 v) 0 := by
    have h := ((hD₂.hasFDerivAt).add hD₃.hasFDerivAt).clm_apply (hasFDerivAt_id (0 : E))
    simpa [D₂, D₃, D₄] using h
  have hR : HasFDerivAt (fun x => D₁ x + D₄ x x) ((B 0).flip v + B 0 v) 0 := hD₁.add hD₄
  have hM : HasFDerivAt (fun x => fderiv ℝ f x v) ((B 0).flip v + B 0 v) 0 :=
    hR.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (by simpa [D₁, D₂, D₃, D₄] using m v))
  have hleft : HasFDerivAt (fun x => fderiv ℝ f x v)
      ((fderiv ℝ (fderiv ℝ f) 0).flip v) 0 := by
    simpa using (hfd₁ 0).hasFDerivAt.clm_apply (hasFDerivAt_const v (0 : E))
  simpa only [add_apply, ContinuousLinearMap.flip_apply] using
    DFunLike.congr_fun (hleft.unique hM) u

/-- Hadamard's quadratic representation, with its value and symmetry at zero. -/
theorem quadratic_representation (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (d : fderiv ℝ f 0 = 0) :
    ∃ B : E → Bilinear E, ContDiff ℝ ∞ B ∧
      B 0 = (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) 0 ∧
      (∀ u v : E, B 0 u v = B 0 v u) ∧
      ∀ z, f z = f 0 + B z z z := by
  obtain ⟨g, hg, hg0, hfg⟩ := hadamard f hf
  obtain ⟨B, hB, _, hgB⟩ := hadamard g hg
  have hrepr (z : E) : f z = f 0 + B z z z := by
    rw [hfg z, hgB z, hg0, d]
    simp
  let H : Bilinear E := (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) 0
  have hHz (z : E) : H z z = B 0 z z := by
    have hz := hessian_of_quadratic_representation f hf B hB hrepr z z
    simp only [H, smul_apply, smul_eq_mul]
    rw [hz]
    ring
  refine ⟨fun x => B x + (H - B 0), hB.add contDiff_const, by dsimp [H]; abel, ?_, ?_⟩
  · intro u v
    have huv := hessian_of_quadratic_representation f hf B hB hrepr u v
    have hvu := hessian_of_quadratic_representation f hf B hB hrepr v u
    simp only [H, add_apply, sub_apply, smul_apply, smul_eq_mul]
    rw [huv, hvu]
    ring
  · intro z
    rw [hrepr z]
    simp only [add_apply, sub_apply]
    rw [show H z z = B 0 z z from hHz z]
    ring

/-- Hadamard's quadratic representation in the right factor of a product. -/
theorem quadratic_representation_right {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (f : P × E → ℝ) (hf : ContDiff ℝ ∞ f)
    (d : ∀ p, fderiv ℝ (fun x => f (p, x)) 0 = 0) :
    ∃ B : P × E → Bilinear E, ContDiff ℝ ∞ B ∧
      (∀ p, B (p, 0) = (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fun x => f (p, x))) 0) ∧
      (∀ p u v, B (p, 0) u v = B (p, 0) v u) ∧
      ∀ p z, f (p, z) = f (p, 0) + B (p, z) z z := by
  obtain ⟨g, hg, hg0, hfg⟩ := hadamard_right f hf
  obtain ⟨B, hB, _, hgB⟩ := hadamard_right g hg
  have hrepr (p : P) (z : E) : f (p, z) = f (p, 0) + B (p, z) z z := by
    rw [hfg p z, hgB p z, hg0 p, d p]
    simp
  let B₀ : P × E → Bilinear E := fun z => B (z.1, 0)
  have hB₀ : ContDiff ℝ ∞ B₀ := hB.comp (contDiff_fst.prodMk contDiff_const)
  let flipMap : Bilinear E ≃ₗᵢ[ℝ] Bilinear E := ContinuousLinearMap.flipₗᵢ ℝ E E ℝ
  let S : P × E → Bilinear E := fun z => (2 : ℝ)⁻¹ • (B₀ z + (B₀ z).flip)
  have hS : ContDiff ℝ ∞ S := by
    have hfc : ContDiff ℝ ∞ (flipMap.toContinuousLinearEquiv.toContinuousLinearMap :
        Bilinear E →L[ℝ] Bilinear E) := ContinuousLinearMap.contDiff _
    have hflip : ContDiff ℝ ∞ (fun z => flipMap (B₀ z)) := hfc.comp hB₀
    exact (hB₀.add hflip).const_smul (2 : ℝ)⁻¹
  have hhalf (p : P) : S (p, 0) =
      (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fun x => f (p, x))) 0 := by
    have hf' : ContDiff ℝ ∞ (fun x => f (p, x)) :=
      hf.comp (contDiff_const.prodMk contDiff_id)
    have hB' : ContDiff ℝ ∞ (fun x => B (p, x)) :=
      hB.comp (contDiff_const.prodMk contDiff_id)
    have huv := hessian_of_quadratic_representation (fun x => f (p, x)) hf'
      (fun x => B (p, x)) hB' (hrepr p)
    ext u v
    simp only [S, B₀, add_apply, smul_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [huv]
  have hhalf' (p : P) : B (p, 0) + (S (p, 0) - B₀ (p, 0)) =
      (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fun x => f (p, x))) 0 := by
    dsimp [B₀]
    rw [show B (p, 0) + (S (p, 0) - B (p, 0)) = S (p, 0) by abel]
    exact hhalf p
  refine ⟨fun z => B z + (S z - B₀ z), hB.add (hS.sub hB₀), hhalf', ?_, ?_⟩
  · intro p u v
    simp only [S, B₀, add_apply, sub_apply,
      smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  · intro p z
    rw [hrepr p z]
    simp only [S, B₀, add_apply, sub_apply,
      smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring

/-- The quadratic perturbation used to absorb a varying bilinear form. -/
def inducedForm (H : Bilinear E) (T : E →L[ℝ] E) : Bilinear E :=
  H + H ∘L T + (4 : ℝ)⁻¹ •
    (((ContinuousLinearMap.compL ℝ E E ℝ).flip T) ∘L H ∘L T)

omit [FiniteDimensional ℝ E] in
/-- The perturbation vanishes at the zero operator. -/
theorem inducedForm_zero (H : Bilinear E) : inducedForm H 0 = H := by
  simp [inducedForm]
  abel

omit [FiniteDimensional ℝ E] in
/-- On diagonal arguments the perturbation is an affine change of the argument. -/
theorem inducedForm_diag {H : Bilinear E} (hs : ∀ u v, H u v = H v u)
    (T : E →L[ℝ] E) (x : E) :
    inducedForm H T x x = H (x + (2 : ℝ)⁻¹ • T x) (x + (2 : ℝ)⁻¹ • T x) := by
  simp [inducedForm]
  rw [hs x (T x)]
  ring

omit [FiniteDimensional ℝ E] in
/-- The perturbation depends smoothly on the operator. -/
theorem contDiff_inducedForm (H : Bilinear E) : ContDiff ℝ ∞ (inducedForm H) := by
  unfold inducedForm
  fun_prop

omit [FiniteDimensional ℝ E] in
/-- Its derivative at zero is composition with the original form. -/
theorem inducedForm_fderiv (H : Bilinear E) (U : E →L[ℝ] E) :
    fderiv ℝ (inducedForm H) 0 U = H ∘L U := by
  let L : (E →L[ℝ] E) →L[ℝ] Bilinear E :=
    ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ) H
  have hfc : ContDiff ℝ 1 L := by apply ContinuousLinearMap.contDiff
  have hL : HasFDerivAt L L 0 := by
    have h := hfc.differentiable (by simp) (0 : E →L[ℝ] E) |>.hasFDerivAt
    simpa using h
  have h₁ := hL.const_add H
  let C : (E →L[ℝ] E) → Bilinear E := fun T =>
    ((ContinuousLinearMap.compL ℝ E E ℝ).flip T) ∘L H
  have hC : HasFDerivAt C (fderiv ℝ C 0) 0 := by
    have hF : ContDiff ℝ 1 ((ContinuousLinearMap.compL ℝ E E ℝ).flip) := by
      apply ContinuousLinearMap.contDiff
    have hfc : ContDiff ℝ 1 C := by
      exact ContDiff.clm_comp hF contDiff_const
    exact (hfc.differentiable (by simp) (0 : E →L[ℝ] E)).hasFDerivAt
  have h₂ := HasFDerivAt.clm_comp (c := C) (d := fun y : E →L[ℝ] E => id y) hC
    (hasFDerivAt_id (𝕜 := ℝ) (0 : E →L[ℝ] E))
  have h := h₁.add (h₂.const_smul (4 : ℝ)⁻¹)
  have he : inducedForm H = (fun x : E →L[ℝ] E => H + L x) +
      (4 : ℝ)⁻¹ • (fun y : E →L[ℝ] E => C y ∘L id y) := by
    unfold inducedForm
    funext T
    simp [L, C, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_assoc, id_eq]
  have hC0 : C 0 = 0 := by
    change ((ContinuousLinearMap.compL ℝ E E ℝ).flip 0) ∘L H = 0
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_zero, zero_apply]
  simp only [id_eq] at h₂
  have hLU : L U = H ∘L U := by
    ext x
    rfl
  have hD : fderiv ℝ ((fun x : E →L[ℝ] E => H + L x) +
      (4 : ℝ)⁻¹ • (fun y : E →L[ℝ] E => C y ∘L id y)) 0 = L := by
    rw [h.fderiv]
    simp [hC0]; rfl
  rw [he, ← hLU]
  exact DFunLike.congr_fun hD U

/-- A smooth family of nondegenerate quadratic forms has a local normalizing map. -/
theorem exists_form_normalization {B : E → Bilinear E} (hB : ContDiff ℝ ∞ B)
    {H : Bilinear E} (hB0 : B 0 = H) (hs : ∀ u v, H u v = H v u)
    (hi : H.IsInvertible) :
    ∃ p : E → E, ContDiffAt ℝ ∞ p 0 ∧ p 0 = 0 ∧
      HasFDerivAt p (1 : E →L[ℝ] E) 0 ∧
      ∀ᶠ x in 𝓝 (0 : E), B x x x = H (p x) (p x) := by
  let L : (E →L[ℝ] E) →L[ℝ] Bilinear E :=
    ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ) H
  let Linv : Bilinear E →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E H.inverse
  let eLlin : (E →L[ℝ] E) ≃ₗ[ℝ] Bilinear E := by
    refine
      { toFun := L
        invFun := Linv
        map_add' := by intros x y; simp
        map_smul' := by intros c x; simp
        left_inv := ?_
        right_inv := ?_ }
    · intro U
      apply ContinuousLinearMap.ext
      intro x
      change H.inverse (H (U x)) = U x
      exact hi.inverse_apply_self (U x)
    · intro V
      apply ContinuousLinearMap.ext
      intro x
      change H (H.inverse (V x)) = V x
      exact hi.self_apply_inverse (V x)
  let eL : (E →L[ℝ] E) ≃L[ℝ] Bilinear E :=
    { toLinearEquiv := eLlin, continuous_toFun := L.continuous,
      continuous_invFun := Linv.continuous }
  have hsmooth : ContDiffAt ℝ ∞ (inducedForm H) 0 := (contDiff_inducedForm H).contDiffAt
  have hderiv : HasFDerivAt (inducedForm H) (eL : (E →L[ℝ] E) →L[ℝ] Bilinear E) 0 := by
    have hd := (contDiff_inducedForm H).differentiable (by simp) 0 |>.hasFDerivAt
    have he : fderiv ℝ (inducedForm H) 0 = L := by
      apply ContinuousLinearMap.ext
      intro U
      exact inducedForm_fderiv H U
    rw [he] at hd
    exact hd
  let u : Bilinear E → E →L[ℝ] E := hsmooth.localInverse hderiv (by simp)
  have hu : ContDiffAt ℝ ∞ u H := by
    simpa [inducedForm_zero] using hsmooth.to_localInverse hderiv (by simp)
  let t : E → E →L[ℝ] E := u ∘ B
  have hu0 : ContDiffAt ℝ ∞ u (B 0) := by rwa [hB0]
  have ht : ContDiffAt ℝ ∞ t 0 := hu0.comp 0 hB.contDiffAt
  have ht0 : t 0 = 0 := by
    have hi0 := hsmooth.localInverse_apply_image hderiv (by simp)
    simpa [t, u, hB0, inducedForm_zero] using hi0
  let p : E → E := fun x => x + (2 : ℝ)⁻¹ • t x x
  have hp : ContDiffAt ℝ ∞ p 0 := by
    exact contDiffAt_id.add ((ht.clm_apply contDiffAt_id).const_smul (2 : ℝ)⁻¹)
  have hp0 : p 0 = 0 := by simp [p, ht0]
  have hpd : HasFDerivAt p (1 : E →L[ℝ] E) 0 := by
    change HasFDerivAt p (ContinuousLinearMap.id ℝ E) 0
    have hT := (ht.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_id (0 : E))
    have h := (hasFDerivAt_id (0 : E)).add (hT.const_smul (2 : ℝ)⁻¹)
    have hfun : (id + (2 : ℝ)⁻¹ • fun y => (t y) (id y)) =
        (fun x : E => x + (2 : ℝ)⁻¹ • (t x) x) := by
      funext x
      simp [id_eq]
    rw [hfun] at h
    simpa only [p, ht0, id_eq, zero_add, add_zero, smul_zero,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
      ContinuousLinearMap.flip_zero, ContinuousLinearMap.flip_apply, map_zero] using h
  have hright := (hsmooth.toOpenPartialHomeomorph (inducedForm H) hderiv (by simp)).eventually_right_inverse'
    (hsmooth.mem_toOpenPartialHomeomorph_source hderiv (by simp))
  have hBU : ∀ᶠ x in 𝓝 (0 : E), inducedForm H (t x) = B x := by
    have hn : ∀ᶠ V in 𝓝 H, inducedForm H (u V) = V := by
      simpa [u, ContDiffAt.localInverse, ContDiffAt.toOpenPartialHomeomorph,
        inducedForm_zero, HasStrictFDerivAt.localInverse_def] using hright
    have hn0 : ∀ᶠ V in 𝓝 (B 0), inducedForm H (u V) = V := by rwa [hB0]
    exact hB.continuous.continuousAt.eventually hn0
  refine ⟨p, hp, hp0, hpd, ?_⟩
  filter_upwards [hBU] with x hx
  rw [← hx]
  exact inducedForm_diag hs (t x) x

/-- A product family of nondegenerate quadratic forms has a joint-smooth normalizing map. -/
theorem exists_form_normalization_right {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : P × E → Bilinear E} {z₀ : P × E} (hB : ContDiffAt ℝ ∞ B z₀)
    (hz₀ : z₀.2 = 0) {H : Bilinear E} (hB0 : B z₀ = H)
    (hs : ∀ u v, H u v = H v u) (hi : H.IsInvertible) :
    ∃ q : P × E → E, ContDiffAt ℝ ∞ q z₀ ∧ q z₀ = 0 ∧
      HasFDerivAt q (ContinuousLinearMap.snd ℝ P E) z₀ ∧
      ∀ᶠ z in 𝓝 z₀, B z z.2 z.2 = H (q z) (q z) := by
  let L : (E →L[ℝ] E) →L[ℝ] Bilinear E :=
    ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ) H
  let Linv : Bilinear E →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E H.inverse
  let eLlin : (E →L[ℝ] E) ≃ₗ[ℝ] Bilinear E := by
    refine
      { toFun := L
        invFun := Linv
        map_add' := by intros x y; simp
        map_smul' := by intros c x; simp
        left_inv := ?_
        right_inv := ?_ }
    · intro U
      apply ContinuousLinearMap.ext
      intro x
      change H.inverse (H (U x)) = U x
      exact hi.inverse_apply_self (U x)
    · intro V
      apply ContinuousLinearMap.ext
      intro x
      change H (H.inverse (V x)) = V x
      exact hi.self_apply_inverse (V x)
  let eL : (E →L[ℝ] E) ≃L[ℝ] Bilinear E :=
    { toLinearEquiv := eLlin, continuous_toFun := L.continuous,
      continuous_invFun := Linv.continuous }
  have hsmooth : ContDiffAt ℝ ∞ (inducedForm H) 0 := (contDiff_inducedForm H).contDiffAt
  have hderiv : HasFDerivAt (inducedForm H) (eL : (E →L[ℝ] E) →L[ℝ] Bilinear E) 0 := by
    have hd := (contDiff_inducedForm H).differentiable (by simp) 0 |>.hasFDerivAt
    have he : fderiv ℝ (inducedForm H) 0 = L := by
      apply ContinuousLinearMap.ext
      intro U
      exact inducedForm_fderiv H U
    rw [he] at hd
    exact hd
  let u : Bilinear E → E →L[ℝ] E := hsmooth.localInverse hderiv (by simp)
  have hu : ContDiffAt ℝ ∞ u H := by
    simpa [inducedForm_zero] using hsmooth.to_localInverse hderiv (by simp)
  let t : P × E → E →L[ℝ] E := u ∘ B
  have hu0 : ContDiffAt ℝ ∞ u (B z₀) := by rwa [hB0]
  have ht : ContDiffAt ℝ ∞ t z₀ := hu0.comp z₀ hB
  have ht0 : t z₀ = 0 := by
    have hi0 := hsmooth.localInverse_apply_image hderiv (by simp)
    simpa [t, u, hB0, inducedForm_zero] using hi0
  let q : P × E → E := fun z => z.2 + (2 : ℝ)⁻¹ • t z z.2
  have hq : ContDiffAt ℝ ∞ q z₀ := by
    exact contDiffAt_snd.add ((ht.clm_apply contDiffAt_snd).const_smul (2 : ℝ)⁻¹)
  have hq0 : q z₀ = 0 := by simp [q, ht0, hz₀]
  have hqd : HasFDerivAt q (ContinuousLinearMap.snd ℝ P E) z₀ := by
    have hT := (ht.differentiableAt (by simp)).hasFDerivAt.clm_apply hasFDerivAt_snd
    have hTzero : (fderiv ℝ t z₀).flip z₀.2 = 0 := by rw [hz₀]; simp
    have h := hasFDerivAt_snd.add (hT.const_smul (2 : ℝ)⁻¹)
    have h := hasFDerivAt_snd.add (hT.const_smul (2 : ℝ)⁻¹)
    have hfun : (Prod.snd + (2 : ℝ)⁻¹ • fun y => (t y) y.2) =
        (fun z : P × E => z.2 + (2 : ℝ)⁻¹ • (t z) z.2) := by
      funext z
      simp
    rw [hfun] at h
    simpa only [q, ht0, hTzero, zero_add, add_zero, smul_zero,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
      ContinuousLinearMap.flip_zero, ContinuousLinearMap.flip_apply, map_zero] using h
  have hright := (hsmooth.toOpenPartialHomeomorph (inducedForm H) hderiv (by simp)).eventually_right_inverse'
    (hsmooth.mem_toOpenPartialHomeomorph_source hderiv (by simp))
  have hBU : ∀ᶠ z in 𝓝 z₀, inducedForm H (t z) = B z := by
    have hn : ∀ᶠ V in 𝓝 H, inducedForm H (u V) = V := by
      simpa [u, ContDiffAt.localInverse, ContDiffAt.toOpenPartialHomeomorph,
        inducedForm_zero, HasStrictFDerivAt.localInverse_def] using hright
    have hn0 : ∀ᶠ V in 𝓝 (B z₀), inducedForm H (u V) = V := by rwa [hB0]
    exact (ContDiffAt.continuousAt hB).eventually hn0
  refine ⟨q, hq, hq0, hqd, ?_⟩
  filter_upwards [hBU] with z hz
  rw [← hz]
  exact inducedForm_diag hs (t z) z.2

/-- The Morse normal form at a nondegenerate critical point, jointly smooth in parameters. -/
theorem morse_right {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (f : P × E → ℝ) (hf : ContDiff ℝ ∞ f)
    (d : ∀ p, fderiv ℝ (fun x => f (p, x)) 0 = 0) (p₀ : P)
    (hi : ((2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fun x => f (p₀, x))) 0).IsInvertible) :
    ∃ q : P × E → E, ContDiffAt ℝ ∞ q (p₀, 0) ∧ q (p₀, 0) = 0 ∧
      HasFDerivAt q (ContinuousLinearMap.snd ℝ P E) (p₀, 0) ∧
      ∀ᶠ z in 𝓝 (p₀, 0), f z = f (z.1, 0) +
        ((2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fun x => f (p₀, x))) 0) (q z) (q z) := by
  obtain ⟨B, hB, hB0, hs, hrepr⟩ := quadratic_representation_right f hf d
  let H : Bilinear E := (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fun x => f (p₀, x))) 0
  obtain ⟨q, hq, hq0, hqd, hn⟩ := exists_form_normalization_right
    (z₀ := (p₀, 0)) (H := H) hB.contDiffAt rfl (hB0 p₀) (by
      intro u v
      have h := hs p₀ u v
      rw [hB0 p₀] at h
      exact h) hi
  refine ⟨q, hq, hq0, hqd, ?_⟩
  filter_upwards [hn] with z hz
  rw [hrepr z.1 z.2, hz]

end HearingTetrahedra.StationaryPhase
