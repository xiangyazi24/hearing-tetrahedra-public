import HearingTetrahedra.CrossMoment.OUNoiseLaw
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Transposition of finite Gaussian innovation arrays

Two independent Brownian coordinates each give a time-indexed Gaussian
record. Flattening and transposing the array proves the OU tape law.
No covariance-only inference for non-Gaussian variables is used.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace HearingTetrahedra.CrossMoment.OUPlanarNoise
open OUNoiseLaw OUGridLaw OUStopped

/-- Flatten a finite product of finite products of the same probability
measure. The assertion is proved on the scalar measurable rectangles. -/
theorem flatten_preserving {I J E : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : I → J → E => fun p : I×J => x p.1 p.2)
      (Measure.pi (fun _ : I => Measure.pi (fun _ : J => μ)))
      (Measure.pi (fun _ : I×J => μ)) := by
  classical
  let f := fun x : I → J → E => fun p : I×J => x p.1 p.2
  have hm : Measurable f := measurable_pi_iff.mpr fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hm,?_⟩
  apply (Measure.pi_eq ?_).symm
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : f ⁻¹' (univ.pi s) =
      univ.pi (fun i : I => univ.pi (fun j : J => s (i,j))) := by
    ext x
    simp only [f,mem_preimage,mem_univ_pi]
    exact ⟨fun h i j => h (i,j),fun h ij => h ij.1 ij.2⟩
  rw [hpre,Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun ij : I × J => μ (s ij))).symm

/-- Swap the axes of a fully independent array without changing its law. -/
theorem transpose_preserving {I J E : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : I → J → E => fun j i => x i j)
      (Measure.pi (fun _ : I => Measure.pi (fun _ : J => μ)))
      (Measure.pi (fun _ : J => Measure.pi (fun _ : I => μ))) := by
  classical
  let e : (I → J → E) ≃ᵐ (I×J → E) :=
    { toEquiv := (Equiv.curry I J E).symm
      measurable_toFun := (flatten_preserving μ).measurable
      measurable_invFun := measurable_pi_iff.mpr fun i =>
        measurable_pi_iff.mpr fun j => measurable_pi_apply (i,j) }
  let d : (J → I → E) ≃ᵐ (J×I → E) :=
    { toEquiv := (Equiv.curry J I E).symm
      measurable_toFun := (flatten_preserving μ).measurable
      measurable_invFun := measurable_pi_iff.mpr fun j =>
        measurable_pi_iff.mpr fun i => measurable_pi_apply (j,i) }
  have he : MeasurePreserving e _ _ := flatten_preserving μ
  have hd : MeasurePreserving d _ _ := flatten_preserving μ
  have hswap := measurePreserving_piCongrLeft (fun _ : J×I => μ) (Equiv.prodComm I J)
  exact (hd.symm d).comp (hswap.comp he)

/-- Realize all two-dimensional innovations on the product of two Brownian path spaces. -/
theorem planar_record {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    {n : ℕ} {t : Fin (n+1) → ℝ≥0} (ht : StrictMono t) :
    HasLaw (fun (ω : Fin 2 → Ω) i r => innovation B t i (ω r))
      (OUGridLaw.law n) (Measure.pi (fun _ : Fin 2 => μ)) := by
  let X := fun ω i => innovation B t i ω
  have hX := innovation_record hB ht
  let ν : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have hmap : μ.map X = ν := hX.map_eq
  have hm : ∀ r : Fin 2, AEMeasurable X μ := fun _ => hX.aemeasurable
  let (r : Fin 2) : SigmaFinite (μ.map X) := hmap ▸ inferInstance
  have h1 : HasLaw (fun (ω : Fin 2 → Ω) r => X (ω r))
      (Measure.pi (fun _ : Fin 2 => ν)) (Measure.pi (fun _ : Fin 2 => μ)) := by
    refine ⟨aemeasurable_pi_lambda _ fun r =>
      (hm r).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 2 => μ) r),?_⟩
    rw [Measure.pi_map_pi hm]
    simp only [hmap]
  have h2 := transpose_preserving (I:=Fin 2) (J:=Fin n) (gaussianReal 0 1)
  exact h2.hasLaw.comp h1

end HearingTetrahedra.CrossMoment.OUPlanarNoise
