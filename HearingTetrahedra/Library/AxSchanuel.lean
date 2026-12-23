import HearingTetrahedra.Library.AxSchanuel.MeromorphicGerm
import HearingTetrahedra.Library.AxSchanuel.LogarithmicDifferential
import HearingTetrahedra.Library.AxSchanuel.PowerSeries
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Ax's differential Schanuel theorem

J. Ax, *On Schanuel's conjectures*, Annals of Mathematics 93 (1971), 252–268,
Theorem 3 and the one-variable cases of Corollaries 1 and 2. The numbering
follows J. Kirby, *Exponential algebraicity in exponential fields*, Theorem 5.1
and *Variants of Schanuel's conjecture*, Theorems 5.2 and 5.3.

For a family of derivations with common constant field `C`, the transcendence
degree of `C(y,z)` for exponential solutions is at least the rational dimension
of `y` modulo `C` plus the rank of the matrix of derivatives of `y`.
The coordinates `z` are nonzero. Without this condition the pair `(t,0)` in
`C(t)` with its ordinary derivative would have to generate a field of
transcendence degree at least two.

The proof takes all Kähler differentials in the ambient field. The kernel
of evaluation on the given derivations contains the independent forms
`dz / z - dy` for a rational basis modulo constants. The image contains
the columns of derivatives of `y`. This counts both contributions without
requiring the derivations to preserve the generated field.

The one-variable corollaries use the field of complex meromorphic germs
and the fraction field of a formal power series ring, respectively.
-/

noncomputable section

open Filter Module Submodule
open scoped Topology

namespace HearingTetrahedra.AxSchanuel

variable {C K I J : Type*} [Field C] [Field K] [Algebra C K]
  [Fintype I]

/-- The column rank in the differential inequality is the usual matrix rank. -/
theorem derivativeRank_eq_matrix_rank (D : J → Derivation C K K) (y : I → K) :
    derivativeRank D y = (Matrix.of fun j i => D j (y i)).rank := by
  rw [Matrix.rank_eq_finrank_span_cols]
  rfl

/-- A nonzero two-by-two minor witnesses two independent derivative columns. -/
theorem two_le_derivativeRank (D : J → Derivation C K K) (y : I → K)
    (a b : J) (p q : I)
    (hminor : D a (y p) * D b (y q) - D a (y q) * D b (y p) ≠ 0) :
    2 ≤ derivativeRank D y := by
  let M := Matrix.of fun j i => D j (y i)
  have hdet : (M.submatrix ![a, b] ![p, q]).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    exact hminor
  have hr := M.rank_submatrix_le ![a, b] ![p, q]
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hr
  rw [derivativeRank_eq_matrix_rank]
  exact hr

variable [CharZero K]

/-- A single derivation gives rank one on a nonempty tuple with rationally
independent derivatives. -/
theorem derivativeRank_single [Nonempty I] (D : Derivation C K K) (y : I → K)
    (hli : LinearIndependent ℚ (fun i => D (y i))) :
    derivativeRank (fun _ : Unit => D) y = 1 := by
  let d := fun _ : Unit => D
  apply Nat.le_antisymm
  · rw [derivativeRank_eq_matrix_rank]
    exact (Matrix.rank_le_card_height _).trans (Fintype.card_unit.le)
  · obtain ⟨i⟩ := ‹Nonempty I›
    let S := span K (Set.range fun k => derivativeColumn d (y k))
    have : FiniteDimensional K S := Module.Finite.span_of_finite K (Set.finite_range _)
    change 1 ≤ finrank K S
    apply Submodule.one_le_finrank_iff.mpr
    intro h
    have hx : derivativeColumn d (y i) ∈ S := subset_span ⟨i, rfl⟩
    rw [h, Submodule.mem_bot] at hx
    exact hli.ne_zero i (congrFun hx ())

variable [CharZero C]

/-- The image of the base field as a rational vector subspace. -/
def constantSpace (C K : Type*) [Field C] [Field K] [Algebra C K]
    [CharZero C] [CharZero K] : Submodule ℚ K :=
  (LinearMap.range (Algebra.linearMap C K)).restrictScalars ℚ

/-- The quotient map to the rational vector space of elements modulo constants. -/
def modConstants (C K : Type*) [Field C] [Field K] [Algebra C K]
    [CharZero C] [CharZero K] : K →ₗ[ℚ] (K ⧸ constantSpace C K) :=
  (constantSpace C K).mkQ

/-- The rational dimension of the span of a tuple in the quotient by the base field. -/
def rationalRankModulo (C : Type*) [Field C] [Algebra C K] [CharZero C] (y : I → K) : ℕ :=
  finrank ℚ (span ℚ (Set.range (fun i => modConstants C K (y i))))

/-- A class modulo constants vanishes exactly on the image of the base field. -/
theorem modConstants_eq_zero_iff (C : Type*) [Field C] [Algebra C K] [CharZero C] (x : K) :
    modConstants C K x = 0 ↔ x ∈ Set.range (algebraMap C K) := by
  rw [modConstants, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

/-- Independence modulo the common constants is equivalent to independence of
the columns of derivatives over the rationals. -/
theorem independent_modConstants_iff (D : J → Derivation C K K)
    (hC : ∀ x : K, (∀ j, D j x = 0) ↔ x ∈ Set.range (algebraMap C K)) (y : I → K) :
    LinearIndependent ℚ (fun i => modConstants C K (y i)) ↔
      LinearIndependent ℚ (fun i => derivativeColumn D (y i)) := by
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  refine forall_congr' fun q => imp_congr_left ?_
  have hq : modConstants C K (∑ i, q i • y i) = ∑ i, q i • modConstants C K (y i) := by
    rw [map_sum]
    simp only [map_smul]
  rw [← hq, modConstants_eq_zero_iff, ← hC, funext_iff]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, derivativeColumn,
    map_sum, map_rat_smul]

/-- The sum of the two ranks in Ax's inequality bounds from below the
dimension of any subspace containing all the coordinate differentials. -/
theorem ax_schanuel_finrank (D : J → Derivation C K K)
    (hC : ∀ x : K, (∀ j, D j x = 0) ↔ x ∈ Set.range (algebraMap C K))
    (y z : I → K) (hz : ∀ i, z i ≠ 0) (he : ∀ j i, D j (z i) = z i * D j (y i))
    (W : Submodule K (KaehlerDifferential C K)) [FiniteDimensional K W]
    (hdy : ∀ i, KaehlerDifferential.D C K (y i) ∈ W)
    (hdz : ∀ i, KaehlerDifferential.D C K (z i) ∈ W) :
    rationalRankModulo C y + derivativeRank D y ≤ finrank K W := by
  classical
  let v := fun i => modConstants C K (y i)
  obtain ⟨T, e, hinj, hspan, hind⟩ := exists_linearIndependent' ℚ v
  have : Finite T := Finite.of_injective e hinj
  let _ := Fintype.ofFinite T
  have hcard : rationalRankModulo C y = Fintype.card T := by
    change finrank ℚ (span ℚ (Set.range v)) = _
    rw [← hspan, finrank_span_eq_card hind]
  have hli := (independent_modConstants_iff D hC (y ∘ e)).mp hind
  have hw := linearIndependent_exponentialForm D (fun x => (hC x).mp) (y ∘ e) (z ∘ e)
    (fun t => hz (e t)) (fun j t => he j (e t)) hli
  rw [hcard]
  exact finrank_bound_of_independent_forms D y z hz he e hw W hdy hdz

/-- Ax's differential inequality for a tuple of any rational rank modulo
constants. There is no commutativity or finiteness assumption on the family
of derivations. The multiplicative coordinates must be nonzero. -/
theorem ax_schanuel_rank (D : J → Derivation C K K)
    (hC : ∀ x : K, (∀ j, D j x = 0) ↔ x ∈ Set.range (algebraMap C K))
    (y z : I → K) (hz : ∀ i, z i ≠ 0) (he : ∀ j i, D j (z i) = z i * D j (y i)) :
    ((rationalRankModulo C y + derivativeRank D y : ℕ) : Cardinal) ≤
      Algebra.trdeg C (pairField C y z) := by
  let F := pairField C y z
  have : Algebra.EssFiniteType C F := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite ((Set.finite_range y).union (Set.finite_range z)))
  obtain ⟨W, hW, htr, hd⟩ := exists_differential_span F
  have hd' (x : K) (hx : x ∈ Set.range y ∪ Set.range z) :
      KaehlerDifferential.D C K x ∈ W :=
    hd x (isAlgebraic_algebraMap (A := K) (⟨x, IntermediateField.subset_adjoin C _ hx⟩ : F))
  exact (Nat.cast_le.mpr (ax_schanuel_finrank D hC y z hz he W
    (fun i => hd' _ (Or.inl ⟨i, rfl⟩)) (fun i => hd' _ (Or.inr ⟨i, rfl⟩)))).trans htr

/-- Relative count for two intermediate fields. If the additive coordinates
are algebraic over one field and the multiplicative coordinates over the
other, a common nonconstant algebraic element contributes an additional
unit to the lower bound on the sum of the transcendence degrees. -/
theorem ax_schanuel_relative (D : J → Derivation C K K)
    (hC : ∀ x : K, (∀ j, D j x = 0) ↔ x ∈ Set.range (algebraMap C K))
    (y z : I → K) (hz : ∀ i, z i ≠ 0) (he : ∀ j i, D j (z i) = z i * D j (y i))
    (B T : IntermediateField C K) (hyT : ∀ i, IsAlgebraic T (y i))
    (hzB : ∀ i, IsAlgebraic B (z i))
    (u : K) (hu : u ∉ Set.range (algebraMap C K))
    (huB : IsAlgebraic B u) (huT : IsAlgebraic T u) :
    ((rationalRankModulo C y + derivativeRank D y + 1 : ℕ) : Cardinal) ≤
      Algebra.trdeg C B + Algebra.trdeg C T := by
  by_cases hf : Algebra.trdeg C B + Algebra.trdeg C T < Cardinal.aleph0
  · obtain ⟨hfB, hfT⟩ := Cardinal.add_lt_aleph0_iff.mp hf
    have : FinTrdeg C B := FinTrdeg.of_trdeg hfB
    have : FinTrdeg C T := FinTrdeg.of_trdeg hfT
    obtain ⟨V, hV, hB, hdB⟩ := exists_differential_span B
    obtain ⟨W, hW, hT, hdT⟩ := exists_differential_span T
    have hi : 1 ≤ finrank K ↥(V ⊓ W) := by
      apply Submodule.one_le_finrank_iff.mpr
      intro h
      have hdu : KaehlerDifferential.D C K u ∈ V ⊓ W := ⟨hdB u huB, hdT u huT⟩
      rw [h, Submodule.mem_bot] at hdu
      apply hu
      apply (hC u).mp
      intro j
      rw [← (D j).liftKaehlerDifferential_comp_D u, hdu, map_zero]
    have hs := ax_schanuel_finrank D hC y z hz he (V ⊔ W)
      (fun i => Submodule.mem_sup_right (hdT _ (hyT i)))
      (fun i => Submodule.mem_sup_left (hdB _ (hzB i)))
    have h := Nat.add_le_add hs hi
    rw [Submodule.finrank_sup_add_finrank_inf_eq] at h
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_add]
    exact add_le_add hB hT
  · exact Cardinal.natCast_lt_aleph0.le.trans (not_lt.mp hf)

/-- Ax's differential Schanuel theorem for rationally independent classes
modulo the common field of constants. -/
theorem ax_schanuel (D : J → Derivation C K K)
    (hC : ∀ x : K, (∀ j, D j x = 0) ↔ x ∈ Set.range (algebraMap C K))
    (y z : I → K) (hz : ∀ i, z i ≠ 0) (he : ∀ j i, D j (z i) = z i * D j (y i))
    (hli : LinearIndependent ℚ (fun i => modConstants C K (y i))) :
    ((Fintype.card I + derivativeRank D y : ℕ) : Cardinal) ≤
      Algebra.trdeg C (pairField C y z) := by
  simpa only [rationalRankModulo, finrank_span_eq_card hli] using
    ax_schanuel_rank D hC y z hz he

/-- Ax's bound for a tuple independent modulo constants with a nonzero
two-by-two minor of its derivative matrix. -/
theorem ax_schanuel_of_minor (D : J → Derivation C K K)
    (hC : ∀ x : K, (∀ j, D j x = 0) ↔ x ∈ Set.range (algebraMap C K))
    (y z : I → K) (hz : ∀ i, z i ≠ 0) (he : ∀ j i, D j (z i) = z i * D j (y i))
    (hli : LinearIndependent ℚ (fun i => modConstants C K (y i)))
    (a b : J) (p q : I)
    (hminor : D a (y p) * D b (y q) - D a (y q) * D b (y p) ≠ 0) :
    ((Fintype.card I + 2 : ℕ) : Cardinal) ≤ Algebra.trdeg C (pairField C y z) := by
  apply le_trans _ (ax_schanuel D hC y z hz he hli)
  exact_mod_cast Nat.add_le_add (Nat.le_refl (Fintype.card I))
    (two_le_derivativeRank D y a b p q hminor)

/-- One-variable differential-field form of Ax's theorem. The hypothesis
on derivatives expresses rational linear independence modulo constants. -/
theorem ax_schanuel_one_derivation [Nonempty I] (D : Derivation C K K)
    (hC : ∀ x : K, D x = 0 ↔ x ∈ Set.range (algebraMap C K))
    (y z : I → K) (hz : ∀ i, z i ≠ 0) (he : ∀ i, D (z i) = z i * D (y i))
    (hli : LinearIndependent ℚ (fun i => D (y i))) :
    ((Fintype.card I + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg C (pairField C y z) := by
  let d := fun _ : Unit => D
  have hc (x : K) : (∀ j, d j x = 0) ↔ x ∈ Set.range (algebraMap C K) :=
    ⟨fun h => (hC x).mp (h ()), fun h _ => (hC x).mpr h⟩
  let ev : (Unit → K) →ₗ[ℚ] K := LinearMap.proj ()
  have hind : LinearIndependent ℚ (fun i => derivativeColumn d (y i)) :=
    LinearIndependent.of_comp ev hli
  have h := ax_schanuel d hc y z hz (fun _ => he)
    ((independent_modConstants_iff d hc y).mpr hind)
  rw [show derivativeRank d y = 1 from derivativeRank_single D y hli] at h
  exact h

/-- The one-variable formal corollary of Ax's theorem over any field of
characteristic zero. The series have zero constant term, so substitution
into the formal exponential is defined and independence modulo constants
is ordinary rational linear independence. -/
theorem ax_schanuel_powerSeries [Nonempty I] (y : I → PowerSeries C)
    (hy : ∀ i, PowerSeries.constantCoeff (y i) = 0) (hli : LinearIndependent ℚ y) :
    ((Fintype.card I + 1 : ℕ) : Cardinal) ≤
      Algebra.trdeg C (pairField C
        (fun i => algebraMap (PowerSeries C) (FractionRing (PowerSeries C)) (y i))
        (fun i => algebraMap (PowerSeries C) (FractionRing (PowerSeries C))
          ((PowerSeries.exp C).subst (y i)))) := by
  have : CharZero (FractionRing (PowerSeries C)) :=
    charZero_of_injective_algebraMap (algebraMap C (FractionRing (PowerSeries C))).injective
  obtain ⟨D, hC, hz, he, hder⟩ :=
    powerSeries_ax_data (L := FractionRing (PowerSeries C)) y hy hli
  exact ax_schanuel_one_derivation D hC _ _ hz he hder

/-- The one-variable analytic corollary of Ax's theorem. If no nonzero
rational combination of a nonempty family of analytic germs is locally
constant, the field generated over ℂ by those germs and their exponentials
has transcendence degree at least the size of the family plus one. -/
theorem ax_schanuel_analytic [Nonempty I] (a : ℂ) (y : I → ℂ → ℂ)
    (hy : ∀ i, AnalyticAt ℂ (y i) a)
    (hind : ∀ (q : I → ℚ) (c : ℂ),
      (fun t => ∑ i, (q i : ℂ) * y i t) =ᶠ[𝓝 a] (fun _ => c) → ∀ i, q i = 0) :
    ((Fintype.card I + 1 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℂ (pairField ℂ
        (fun i => analyticGerm a (y i) (hy i))
        (fun i => analyticGerm a (fun t => Complex.exp (y i t)) (hy i).cexp')) := by
  exact ax_schanuel_one_derivation (germDerivation a) (germDerivation_eq_zero_iff a)
    (fun i => analyticGerm a (y i) (hy i))
    (fun i => analyticGerm a (fun t => Complex.exp (y i t)) (hy i).cexp')
    (fun i => analyticGerm_exp_ne_zero a (y i) (hy i))
    (fun i => germDerivation_exp a (y i) (hy i))
    (linearIndependent_analyticGermDerivation a y hy hind)

/-- On a connected set, independence modulo constants can be checked on
the entire set. The bound holds in the meromorphic germs at every point. -/
theorem ax_schanuel_analyticOnNhd [Nonempty I] {U : Set ℂ} (hU : IsPreconnected U)
    {a : ℂ} (ha : a ∈ U) (y : I → ℂ → ℂ) (hy : ∀ i, AnalyticOnNhd ℂ (y i) U)
    (hind : ∀ (q : I → ℚ) (c : ℂ),
      Set.EqOn (fun t => ∑ i, (q i : ℂ) * y i t) (fun _ => c) U → ∀ i, q i = 0) :
    ((Fintype.card I + 1 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℂ (pairField ℂ
        (fun i => analyticGerm a (y i) (hy i a ha))
        (fun i => analyticGerm a (fun t => Complex.exp (y i t)) (hy i a ha).cexp')) := by
  refine ax_schanuel_analytic a y (fun i => hy i a ha) ?_
  intro q c hq
  apply hind q c
  have hs : AnalyticOnNhd ℂ (fun t => ∑ i, (q i : ℂ) * y i t) U := fun t ht =>
    Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul (hy i t ht)
  exact hs.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) hU ha hq

/-- In particular, the coordinate germ and its exponential generate a field
of transcendence degree at least two over ℂ at every center. -/
theorem two_le_trdeg_id_exp (a : ℂ) :
    (2 : Cardinal) ≤ Algebra.trdeg ℂ (IntermediateField.adjoin ℂ
      {analyticGerm a id analyticAt_id,
        analyticGerm a Complex.exp (analyticAt_id (𝕜 := ℂ) (E := ℂ) (z := a)).cexp'}) := by
  let y := fun _ : Unit => (id : ℂ → ℂ)
  have hy : ∀ i, AnalyticOnNhd ℂ (y i) Set.univ := fun _ _ _ => analyticAt_id
  have hind (q : Unit → ℚ) (c : ℂ)
      (h : Set.EqOn (fun t => ∑ i, (q i : ℂ) * y i t) (fun _ => c) Set.univ) :
      ∀ i, q i = 0 := by
    have hzero := h (Set.mem_univ (0 : ℂ))
    have hone := h (Set.mem_univ (1 : ℂ))
    simp only [Fintype.sum_unique, y, id_eq, mul_zero] at hzero
    simp only [Fintype.sum_unique, y, id_eq, mul_one] at hone
    rintro ⟨⟩
    exact Rat.cast_eq_zero.mp (hone.trans hzero.symm)
  have h := ax_schanuel_analyticOnNhd isPreconnected_univ (Set.mem_univ a) y hy hind
  rw [Fintype.card_unit, pairField, Set.range_unique, Set.range_unique, Set.singleton_union] at h
  exact h

end HearingTetrahedra.AxSchanuel
