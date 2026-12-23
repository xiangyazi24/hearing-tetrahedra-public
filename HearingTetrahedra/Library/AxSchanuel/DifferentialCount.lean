import HearingTetrahedra.Library.AxSchanuel.Derivations
import Mathlib.FieldTheory.FinTrdeg

/-!
# Counting differentials in a generated field

The dimension argument in Ax, *On Schanuel's conjectures* (1971), Theorem 3.
We take all differentials in the ambient field. The differentials of elements
of a subfield lie in the span of the differentials of its transcendence
basis, even when the derivations do not preserve the subfield.
-/

noncomputable section

namespace HearingTetrahedra.AxSchanuel

open Module Submodule

variable {C K I J T : Type*} [Field C] [Field K] [Algebra C K]

/-- A derivation vanishing on a transcendence basis of an intermediate
field vanishes on the entire intermediate field. -/
theorem vanishes_on_field [CharZero K] (F : IntermediateField C K)
    (b : T → F) (hb : IsTranscendenceBasis C b) (d : Derivation C K K)
    (hd : ∀ i, d (b i) = 0) (x : F) : d x = 0 := by
  let E := IntermediateField.adjoin C (Set.range b)
  have hE : Algebra.IsAlgebraic E F := hb.isAlgebraic_field
  have hzero (u : E) : d (algebraMap E K u) = 0 := by
    change d (F.val u.val) = 0
    refine IntermediateField.adjoin_induction C
      (p := fun a _ => d (F.val a) = 0) ?_ ?_ ?_ ?_ ?_ u.property
    · rintro _ ⟨i, rfl⟩
      exact hd i
    · intro c
      rw [AlgHom.commutes, Derivation.map_algebraMap]
    · intro a b _ _ ha hb
      rw [map_add, map_add, ha, hb, add_zero]
    · intro a _ ha
      rw [map_inv₀, Derivation.leibniz_inv, ha, smul_zero]
    · intro a b _ _ ha hb
      rw [map_mul, Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  let dE := overConstants E (d.restrictScalars ℤ) hzero
  exact derivation_eq_zero_of_isAlgebraic dE
    ((hE.isAlgebraic x).algHom (IsScalarTower.toAlgHom E F K))

/-- The differentials of a transcendence basis of a subfield span the
ambient differentials of all elements algebraic over that subfield. -/
theorem differential_mem_span [CharZero K] (F : IntermediateField C K)
    (b : T → F) (hb : IsTranscendenceBasis C b) {x : K} (hx : IsAlgebraic F x) :
    KaehlerDifferential.D C K x ∈
      span K (Set.range (fun i => KaehlerDifferential.D C K (b i))) := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  let d := φ.compDer (KaehlerDifferential.D C K)
  have hd (i : T) : d (b i) = 0 :=
    (Submodule.mem_dualAnnihilator _).mp hφ _ (subset_span ⟨i, rfl⟩)
  let dF := overConstants F (d.restrictScalars ℤ) (vanishes_on_field F b hb d hd)
  exact derivation_eq_zero_of_isAlgebraic dF hx

/-- A field of finite transcendence degree determines a finite-dimensional
space containing the differentials of all its algebraic elements. -/
theorem exists_differential_span [CharZero K] (F : IntermediateField C K) [FinTrdeg C F] :
    ∃ W : Submodule K (KaehlerDifferential C K), FiniteDimensional K W ∧
      (finrank K W : Cardinal) ≤ Algebra.trdeg C F ∧
      ∀ x : K, IsAlgebraic F x → KaehlerDifferential.D C K x ∈ W := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis C F
  let db := fun i : s => KaehlerDifferential.D C K ((i.val : F) : K)
  refine ⟨span K (Set.range db), Module.Finite.span_of_finite K (Set.finite_range db),
    ?_, fun _ hx => differential_mem_span F _ hs hx⟩
  rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
  exact_mod_cast finrank_range_le_card db

/-- In a finite-dimensional subspace, independent vectors killed by a map
and independent directions seen by the map count towards disjoint dimensions. -/
theorem kernel_image_count {V U : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] [Fintype T] (W : Submodule K V)
    [FiniteDimensional K W] (L : V →ₗ[K] U) (w : T → V) (v : I → V)
    (hw : LinearIndependent K w) (hwW : ∀ t, w t ∈ W) (hker : ∀ t, L (w t) = 0)
    (hvW : ∀ i, v i ∈ W) :
    Fintype.card T + finrank K (span K (Set.range (L ∘ v))) ≤ finrank K W := by
  let A := L.comp W.subtype
  let u : T → LinearMap.ker A := fun t => ⟨⟨w t, hwW t⟩, hker t⟩
  have hu : LinearIndependent K u :=
    LinearIndependent.of_comp (W.subtype.comp (LinearMap.ker A).subtype) hw
  have hr : span K (Set.range (L ∘ v)) ≤ LinearMap.range A := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨v i, hvW i⟩, rfl⟩
  rw [← A.finrank_range_add_finrank_ker, add_comm]
  exact Nat.add_le_add (Submodule.finrank_mono hr) hu.fintype_card_le_finrank

/-- The column of derivatives of an element along a family of derivations.
Its kernel is the common field of constants. -/
def derivativeColumn (D : J → Derivation C K K) (x : K) : J → K :=
  fun j => D j x

/-- The rank of the matrix with entries `D j (y i)`, measured by its
column space over the ambient field. The family of rows may be infinite. -/
def derivativeRank (D : J → Derivation C K K) (y : I → K) : ℕ :=
  finrank K (span K (Set.range (fun i => derivativeColumn D (y i))))

/-- Evaluation of ambient Kähler differentials on a family of derivations. -/
def contraction (D : J → Derivation C K K) : KaehlerDifferential C K →ₗ[K] (J → K) :=
  LinearMap.pi fun j => (D j).liftKaehlerDifferential

/-- Contracting an exact differential gives its column of derivatives. -/
theorem contraction_differential (D : J → Derivation C K K) (x : K) :
    contraction D (KaehlerDifferential.D C K x) = derivativeColumn D x := by
  funext j
  exact (D j).liftKaehlerDifferential_comp_D x

/-- The field generated by the two tuples in the exponential equation. -/
def pairField (C : Type*) [Field C] [Algebra C K] (y z : I → K) : IntermediateField C K :=
  IntermediateField.adjoin C (Set.range y ∪ Set.range z)

/-- For an exponential tuple, every element algebraic over the generated
field has derivative column in the span of the additive columns. -/
theorem derivativeColumn_mem_span [CharZero K] (D : J → Derivation C K K) (y z : I → K)
    (he : ∀ j i, D j (z i) = z i * D j (y i)) {x : K}
    (hx : IsAlgebraic (pairField C y z) x) :
    derivativeColumn D x ∈ span K (Set.range fun i => derivativeColumn D (y i)) := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  let d := (φ.comp (contraction D)).compDer (KaehlerDifferential.D C K)
  have hd (a : K) : d a = φ (derivativeColumn D a) :=
    congrArg φ (contraction_differential D a)
  have hdy (i : I) : d (y i) = 0 :=
    (hd _).trans ((Submodule.mem_dualAnnihilator _).mp hφ _ (subset_span ⟨i, rfl⟩))
  have hdz (i : I) : d (z i) = 0 := by
    have hcol : derivativeColumn D (z i) = z i • derivativeColumn D (y i) :=
      funext fun j => he j i
    rw [hd, hcol, map_smul, ← hd, hdy, smul_zero]
  let F := pairField C y z
  have hF (a : F) : d (algebraMap F K a) = 0 := by
    refine IntermediateField.adjoin_induction C (p := fun b _ => d b = 0)
      ?_ ?_ ?_ ?_ ?_ a.property
    · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact hdy i
      · exact hdz i
    · exact d.map_algebraMap
    · intro b c _ _ hb hc
      rw [map_add, hb, hc, zero_add]
    · intro b _ hb
      rw [d.leibniz_inv, hb, smul_zero]
    · intro b c _ _ hb hc
      rw [d.leibniz, hb, hc, smul_zero, smul_zero, zero_add]
  rw [← hd]
  exact derivation_eq_zero_of_isAlgebraic (overConstants F (d.restrictScalars ℤ) hF) hx

/-- A tuple of algebraic functions of an exponential tuple cannot increase
the derivative rank beyond that of its additive coordinates. -/
theorem derivativeRank_le_of_isAlgebraic [CharZero K] [Fintype I]
    (D : J → Derivation C K K) (y z : I → K) (he : ∀ j i, D j (z i) = z i * D j (y i))
    (f : T → K) (hf : ∀ t, IsAlgebraic (pairField C y z) (f t)) :
    derivativeRank D f ≤ derivativeRank D y := by
  have : FiniteDimensional K (span K (Set.range fun i => derivativeColumn D (y i))) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl⟩
  exact derivativeColumn_mem_span D y z he (hf t)

/-- The independent exponential forms in the kernel and the derivative
columns in the image count towards the dimension of any subspace containing
the differentials of the two tuples. -/
theorem finrank_bound_of_independent_forms [Fintype T]
    (D : J → Derivation C K K) (y z : I → K)
    (hz : ∀ i, z i ≠ 0) (he : ∀ j i, D j (z i) = z i * D j (y i))
    (e : T → I) (hli : LinearIndependent K
      (fun t => exponentialForm C (y (e t)) (z (e t))))
    (W : Submodule K (KaehlerDifferential C K)) [FiniteDimensional K W]
    (hdy : ∀ i, KaehlerDifferential.D C K (y i) ∈ W)
    (hdz : ∀ i, KaehlerDifferential.D C K (z i) ∈ W) :
    Fintype.card T + derivativeRank D y ≤ finrank K W := by
  let w := fun t : T => exponentialForm C (y (e t)) (z (e t))
  have hw (t : T) : w t ∈ W :=
    W.sub_mem (W.smul_mem _ (hdz (e t))) (hdy (e t))
  have hker (t : T) : contraction D (w t) = 0 := by
    funext j
    change (D j).liftKaehlerDifferential (exponentialForm C (y (e t)) (z (e t))) = 0
    rw [contract_exponentialForm, he, mul_div_cancel_left₀ _ (hz _), sub_self]
  have h := kernel_image_count W (contraction D) w
    (fun i => KaehlerDifferential.D C K (y i)) hli hw hker hdy
  have hcol : contraction D ∘ (fun i => KaehlerDifferential.D C K (y i)) =
      (fun i => derivativeColumn D (y i)) := funext fun i => contraction_differential D (y i)
  rw [hcol] at h
  exact h

end HearingTetrahedra.AxSchanuel
