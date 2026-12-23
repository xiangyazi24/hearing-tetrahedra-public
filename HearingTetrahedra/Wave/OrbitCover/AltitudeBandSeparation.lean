import HearingTetrahedra.Wave.ImageEvaluation.SectionCover
import Mathlib.Data.Nat.ModEq
import HearingTetrahedra.Wave.OrbitCover.AltitudeCoverFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import HearingTetrahedra.Wave.ImageEvaluation.SectionWeights

/-! # Finite windows from compact supported pairs

This step is separate from the finite mark-block telescope. It converts
path separation for the compact supported comparison set to finitely many
open time windows, valid uniformly over that set, including zero first gap.
-/

noncomputable section

open Filter Set
open scoped Topology
open HearingTetrahedra.TetraGram
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ}

/-- A compact set of pairs of different paths can be separated by a finite
list of open intervals if each pair differs at some interior time. The
particular window that separates a pair is allowed to depend on the pair. -/
theorem exists_finite_comparison_windows {Q : Set (Path × Path)} (hQ : IsCompact Q)
    (witness : ∀ p ∈ Q, ∃ t ∈ Ioo 0 L, p.1 t ≠ p.2 t) :
    ∃ (r : ℕ) (V : Fin r → Set ℝ),
      (∀ i, ∃ a b : ℝ, a < b ∧ V i = Ioo a b ∧ V i ⊆ Ioo 0 L) ∧
      ∀ p ∈ Q, ∃ i, ∀ t ∈ V i, p.1 t ≠ p.2 t := by
  classical
  let D : Set ((Path × Path) × ℝ) :=
    {u | u.1.1 u.2 ≠ u.1.2 u.2 ∧ u.2 ∈ Ioo 0 L}
  have h₁ : Continuous (fun u : (Path × Path) × ℝ => u.1.1 u.2) :=
    continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)
  have h₂ : Continuous (fun u : (Path × Path) × ℝ => u.1.2 u.2) :=
    continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)
  have hD : IsOpen D := (isClosed_eq h₁ h₂).isOpen_compl.inter
    (isOpen_Ioo.preimage continuous_snd)
  have local_windows (p : Q) : ∃ (U : Set (Path × Path)) (a b : ℝ),
      IsOpen U ∧ (p : Path × Path) ∈ U ∧ a < b ∧ Ioo a b ⊆ Ioo 0 L ∧
      ∀ q ∈ U, ∀ t ∈ Ioo a b, q.1 t ≠ q.2 t := by
    obtain ⟨t, ht, hd⟩ := witness p p.2
    obtain ⟨U, W, hU, hp, hW, hWt, hUW⟩ :=
      mem_nhds_prod_iff'.mp (hD.mem_nhds (show ((p : Path × Path),t) ∈ D from ⟨hd,ht⟩))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hWt)
    have hwin : Ioo (t-ε) (t+ε) ⊆ W := by
      intro u hu
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine ⟨U,t-ε,t+ε,hU,hp,by linarith, ?_, ?_⟩
    · intro u hu
      exact (hUW (show ((p : Path × Path),u) ∈ U ×ˢ W from ⟨hp,hwin hu⟩)).2
    · intro q hq u hu
      exact (hUW (show (q,u) ∈ U ×ˢ W from ⟨hq,hwin hu⟩)).1
  choose U a b ho hm hlt hsub hd using local_windows
  have cover : Q ⊆ ⋃ i, U i := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hm ⟨p,hp⟩⟩
  obtain ⟨F,hF⟩ := hQ.elim_finite_subcover U ho cover
  let e : ↥F ≃ Fin (Fintype.card ↥F) := Fintype.equivFin _
  refine ⟨Fintype.card ↥F, fun j => Ioo (a (e.symm j).val) (b (e.symm j).val), ?_, ?_⟩
  · intro j
    exact ⟨_,_,hlt (e.symm j).val,rfl,hsub (e.symm j).val⟩
  · intro p hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hF hp)
    obtain ⟨hjF,hpU⟩ := mem_iUnion.mp hj
    refine ⟨e ⟨j,hjF⟩, ?_⟩
    simpa only [Equiv.symm_apply_apply] using hd j p hpU

/-- The potentially relevant passing/other pair and first-gap triples.
Both first positions must agree and still lie in the support of the base.
-/
def altitudeSupportedTests (X : RaySection v L) (mesh : ℝ) : Set (Path × Path × ℝ) :=
  {q | q.1 ∈ X.passing ∧ q.2.1 ∈ X.other ∧ q.2.2 ∈ Icc 0 mesh ∧
    q.1 0 = q.2.1 0 ∧ q.1 q.2.2 = q.2.1 q.2.2 ∧
      (q.1 0,q.1 q.2.2) ∈ tsupport X.base}

/-- Compactness is preserved by retaining only supported matching first
samples. The first gap is in a closed interval which includes zero. -/
theorem isCompact_altitudeSupportedTests (X : RaySection v L) (mesh : ℝ) :
    IsCompact (altitudeSupportedTests X mesh) := by
  let A : Set (Path × Path × ℝ) := X.passing ×ˢ (X.other ×ˢ Icc 0 mesh)
  let Z : Set (Path × Path × ℝ) :=
    {q | q.1 0 = q.2.1 0 ∧ q.1 q.2.2 = q.2.1 q.2.2 ∧
      (q.1 0,q.1 q.2.2) ∈ tsupport X.base}
  have hA : IsCompact A := X.compact_passing.prod (X.compact_other.prod isCompact_Icc)
  have h0 : Continuous (fun q : Path × Path × ℝ => q.1 0) :=
    continuous_eval.comp (continuous_fst.prodMk continuous_const)
  have h0' : Continuous (fun q : Path × Path × ℝ => q.2.1 0) :=
    continuous_eval.comp (continuous_snd.fst.prodMk continuous_const)
  have hs : Continuous (fun q : Path × Path × ℝ => q.1 q.2.2) :=
    continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd)
  have hs' : Continuous (fun q : Path × Path × ℝ => q.2.1 q.2.2) :=
    continuous_eval.comp (continuous_snd.fst.prodMk continuous_snd.snd)
  have hZ : IsClosed Z := (isClosed_eq h0 h0').inter ((isClosed_eq hs hs').inter
    ((isClosed_tsupport _).preimage (h0.prodMk hs)))
  have e : altitudeSupportedTests X mesh = A ∩ Z := by
    ext q
    simp only [altitudeSupportedTests, A, Z, mem_inter_iff, mem_prod, mem_ofPred_eq, and_assoc]
  rw [e]
  exact hA.inter_right hZ

private theorem differs_in_period {y z : Path} (hL : 0 < L)
    (hy : Function.Periodic y L) (hz : Function.Periodic z L)
    (h0 : y 0 = z 0) (hne : y ≠ z) : ∃ t ∈ Ioo 0 L, y t ≠ z t := by
  by_contra! h
  apply hne
  refine ContinuousMap.ext fun t => ?_
  let u := toIcoMod hL 0 t
  have hu : u ∈ Ico 0 L := by simpa only [zero_add] using toIcoMod_mem_Ico hL 0 t
  have hyu : y u = y t := by
    change y (t-(toIcoDiv hL 0 t) • L) = y t
    exact hy.sub_zsmul_eq _
  have hzu : z u = z t := by
    change z (t-(toIcoDiv hL 0 t) • L) = z t
    exact hz.sub_zsmul_eq _
  rw [← hyu,← hzu]
  rcases hu.1.eq_or_lt with hu0 | hup
  · rwa [← hu0]
  · exact h u ⟨hup,hu.2⟩

/-- The hypothesis is that the path of the band is not among the supported tests. This is where
the application's strict plateau-at-the-buffer argument belongs. -/
theorem exists_altitude_separating_windows (X : RaySection v L) (hL : 0 < L) (mesh : ℝ)
    (distinct : ∀ q ∈ altitudeSupportedTests X mesh, q.1 ≠ q.2.1) :
    ∃ (r : ℕ) (V : Fin r → Set ℝ),
      (∀ i, ∃ a b : ℝ, a < b ∧ V i = Ioo a b ∧ V i ⊆ Ioo 0 L) ∧
      X.Separates V mesh := by
  let f : Path × Path × ℝ → Path × Path := fun p => (p.1,p.2.1)
  let Q := f '' altitudeSupportedTests X mesh
  have hQ : IsCompact Q :=
    (isCompact_altitudeSupportedTests X mesh).image (continuous_fst.prodMk continuous_snd.fst)
  have wit (u : Path × Path) (hu : u ∈ Q) : ∃ t ∈ Ioo 0 L, u.1 t ≠ u.2 t := by
    obtain ⟨p,hp,rfl⟩ := hu
    exact differs_in_period hL
      (PeriodicRay.periodic (X.passing_subset hp.1))
      (PeriodicRay.periodic (X.other_subset hp.2.1)) hp.2.2.2.1 (distinct p hp)
  obtain ⟨r,V,hV,w⟩ := exists_finite_comparison_windows hQ wit
  refine ⟨r,V,hV,?_⟩
  intro y hy z hz s hs h0 hs' eq support
  have hp : (y,z,s) ∈ altitudeSupportedTests X mesh := ⟨hy,hz,hs,h0,hs',support⟩
  obtain ⟨j,hj⟩ := w (y,z) ⟨(y,z,s),hp,rfl⟩
  obtain ⟨t,ht,he⟩ := eq j
  exact hj t ht he

end HearingTetrahedra.Wave.OrbitCover
