import HearingTetrahedra.Wave.ForbiddenTrace.UnitBox

/-! # Exact reconstruction of buffered coefficients in normalized coordinates

The periodic boundary has no jump. The dual-lattice samples of the
Schwartz Fourier transform are absolutely summable, so the pointwise sum
is equal to the original test including at identifications of cell faces.
-/
noncomputable section
open MeasureTheory Set
open scoped SchwartzMap FourierTransform
namespace HearingTetrahedra.Wave.ForbiddenTrace
variable {ι : Type*} [Fintype ι]

/-- A buffered test descends continuously across the identified faces of
the unit cube. The proof uses a compact quotient, not continuity of the
half-open choice of representatives at the seam. -/
theorem continuous_unitCellRepresentative (o : ι → ℝ) (a : 𝓢(EuclideanSpace ℝ ι,ℂ))
    (buffer : ∀ x : ι → ℝ, (¬ ∀ i, x i ∈ Ioo (o i) (o i+1)) → a (WithLp.toLp 2 x) = 0) :
    Continuous (unitCellRepresentative o a) := by
  classical
  let Z := ∀ i, Icc (o i) (o i+1)
  let π : Z → UnitAddTorus ι := fun y i => ((y i).val : UnitAddCircle)
  have hπ : Continuous π := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp (continuous_apply i))
  have hs : Function.Surjective π := by
    intro t
    let r := UnitAddTorus.measurableEquivPiIoc o t
    refine ⟨fun i => ⟨r.val i,(r.property i).1.le,(r.property i).2⟩,?_⟩
    exact (UnitAddTorus.measurableEquivPiIoc o).symm_apply_apply t
  apply (Topology.IsQuotientMap.of_surjective_continuous hs hπ).continuous_iff.mpr
  have he : unitCellRepresentative o a ∘ π = fun y : Z => a (WithLp.toLp 2 (fun i => (y i).val)) := by
    funext y
    by_cases good : ∀ i, o i < (y i).val
    · exact unitCellRepresentative_on_chart o a (fun i => ⟨good i,(y i).property.2⟩)
    · push Not at good
      obtain ⟨i,hi⟩ := good
      have hleft : (y i).val = o i := hi.antisymm (y i).property.1
      have hright : ((AddCircle.equivIoc 1 (o i)) (((y i).val : ℝ) : UnitAddCircle)).val
          = o i+1 := by
        calc
          _ = (AddCircle.equivIoc 1 (o i) ((o i + 1 : ℝ) : UnitAddCircle)).val := by
            rw [hleft, AddCircle.coe_add_period]
          _ = _ := AddCircle.equivIoc_coe_of_mem (p:=1) (a:=o i) ⟨by linarith,le_rfl⟩
      change a (WithLp.toLp 2 (fun j => (AddCircle.equivIoc 1 (o j) (π y j)).val)) = _
      have hrep : ¬ ∀ j, (AddCircle.equivIoc 1 (o j) (π y j)).val ∈ Ioo (o j) (o j + 1) := by
        intro H
        have hh := (H i).2
        change (AddCircle.equivIoc 1 (o i) (((y i).val : ℝ) : UnitAddCircle)).val < o i+1 at hh
        rw [hright] at hh
        exact (lt_irrefl _) hh
      rw [buffer _ hrep]
      exact (buffer _ (fun H => (H i).1.not_ge hi)).symm
  rw [he]
  exact a.continuous.comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)))

/-- Absolute summability in torus coordinates is a consequence of rapid
decay and the concrete coordinate isomorphism with the integer lattice. -/
theorem integerSamples_summable (a : 𝓢(EuclideanSpace ℝ ι,ℂ)) :
    Summable fun n : ι → ℤ => (𝓕 a) (integerFrequency n) := by
  classical
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  let L := Submodule.span ℤ (Set.range b)
  let : DiscreteTopology L := inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b)))
  let e : (ι → ℤ) ≃ₗ[ℤ] L := (b.restrictScalars ℤ).equivFun.symm
  have he (n : ι → ℤ) : ((e n : L) : EuclideanSpace ℝ ι) = integerFrequency n := by
    apply PiLp.ext
    intro i
    have hi := b.restrictScalars_repr_apply ℤ (e n) i
    have hni : (b.restrictScalars ℤ).repr (e n) i = n i :=
      congrFun ((b.restrictScalars ℤ).equivFun.apply_symm_apply n) i
    rw [hni] at hi
    simpa [b, integerFrequency] using hi.symm
  obtain ⟨J,C,hC,H⟩ := jointLatticeModeEstimate (Y:=ℂ) L 0
  have hz : Summable (fun z : L => (𝓕 a) (z:EuclideanSpace ℝ ι)) := by
    apply Summable.of_norm
    simpa using (H a (fun _ => (1:ℂ)) 1 (by norm_num) (by intro z; simp)).1
  have hn := (e.toEquiv.summable_iff).mpr hz
  have hcomp : ((fun z : L => (𝓕 a) (z:EuclideanSpace ℝ ι)) ∘ e.toEquiv)
      = fun n => (𝓕 a) (integerFrequency n) :=
    funext fun n => congrArg (fun v => (𝓕 a) v) (he n)
  rw [hcomp] at hn
  exact hn

/-- Canonical box reconstruction: the normalized Fourier expansion
recovers the original buffered test pointwise, without a separate
coefficient summability or smooth periodic extension assumption. -/
theorem unitCell_reconstruct (o : ι → ℝ) (a : 𝓢(EuclideanSpace ℝ ι,ℂ))
    (buffer : ∀ x : ι → ℝ, (¬ ∀ i, x i ∈ Ioo (o i) (o i+1)) → a (WithLp.toLp 2 x) = 0)
    {x : ι → ℝ} (hx : x ∈ unitCell o) :
    HasSum (fun n : ι → ℤ => (𝓕 a) (integerFrequency n) •
      UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle))) (a (WithLp.toLp 2 x)) := by
  let f : C(UnitAddTorus ι,ℂ) := ⟨unitCellRepresentative o a, continuous_unitCellRepresentative o a buffer⟩
  have hcoef (n) : UnitAddTorus.mFourierCoeff f n = (𝓕 a) (integerFrequency n) :=
    unitCellCoefficient_eq_fourier o a
      (fun y hy => buffer y (fun h => hy (fun i => ⟨(h i).1,(h i).2.le⟩))) n
  have hs : Summable (UnitAddTorus.mFourierCoeff f) := by
    rw [show UnitAddTorus.mFourierCoeff f = _ from funext hcoef]
    exact integerSamples_summable a
  have H := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := f) hs
    (fun i => (x i : UnitAddCircle))
  simpa only [hcoef, show f (fun i => (x i : UnitAddCircle)) = _ from
    unitCellRepresentative_on_chart o a hx] using H

end HearingTetrahedra.Wave.ForbiddenTrace
