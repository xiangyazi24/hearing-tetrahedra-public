import HearingTetrahedra.Wave.PeriodicTrace.FiniteCarriers
import HearingTetrahedra.Wave.ImageEvaluation.DirectedOrbit
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Components isolated by their phase orbits

The open-neighborhood hypothesis is the output of the local ray argument;
no carrier equality is assumed. Compact phase orbits close the topological
part, including the passage from the particular witness to any carrier
member and the compact complement used by the section construction.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

/-- Positive phase representatives of a periodic path may be restricted
to one compact interval. -/
theorem phase_range_eq_image {L : ℝ} {y : Path} (hL : 0 < L)
    (hp : Function.Periodic y L) :
    range (timeShift y) = timeShift y '' Icc 0 L := by
  apply Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    let m : ℤ := -⌊s / L⌋
    have hlo := (le_div_iff₀ hL).mp (Int.floor_le (s / L))
    have hhi := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (s / L))
    refine ⟨s + (m : ℝ) * L, ⟨?_, ?_⟩, timeShift_int_mul hp s m⟩
    · dsimp only [m]
      push_cast
      linarith
    · dsimp only [m]
      push_cast
      linarith
  · rintro _ ⟨s, _, rfl⟩
    exact ⟨s, rfl⟩

/-- A compact, preconnected subset of an ambient subspace is a component
when each of its points has an ambient open neighborhood detecting it. -/
theorem component_eq_of_isolated {E : Type*} [TopologicalSpace E] [T2Space E]
    {R S : Set E} {x : E} (hx : x ∈ S) (hs : S ⊆ R)
    (hcompact : IsCompact S) (hcon : IsPreconnected S)
    (hloc : ∀ z ∈ S, ∃ U : Set E, IsOpen U ∧ z ∈ U ∧ U ∩ R ⊆ S) :
    connectedComponentIn R x = S := by
  let C := connectedComponentIn R x
  let W : Set E := ⋃₀ {U : Set E | IsOpen U ∧ U ∩ R ⊆ S}
  have hW : IsOpen W := isOpen_sUnion (fun _ h => h.1)
  have hSW : S ⊆ W := by
    intro z hz
    obtain ⟨U, ho, hzU, hU⟩ := hloc z hz
    exact ⟨U, ⟨ho, hU⟩, hzU⟩
  have hWR : W ∩ R ⊆ S := by
    rintro z ⟨⟨U, hU, hzU⟩, hzR⟩
    exact hU.2 ⟨hzU, hzR⟩
  have hCR : C ⊆ R := connectedComponentIn_subset R x
  have hxC : x ∈ C := mem_connectedComponentIn (hs hx)
  apply Subset.antisymm
  · intro z hz
    by_contra hzS
    have hcover : C ⊆ W ∪ Sᶜ := by
      intro u _
      by_cases hu : u ∈ S
      · exact Or.inl (hSW hu)
      · exact Or.inr hu
    obtain ⟨u, hu, huW, huS⟩ := isPreconnected_connectedComponentIn W Sᶜ
      hW hcompact.isClosed.isOpen_compl hcover ⟨x, hxC, hSW hx⟩ ⟨z, hz, hzS⟩
    exact huS (hWR ⟨huW, hCR hu⟩)
  · exact hcon.subset_connectedComponentIn hx hs

/-- Once isolated in the period space, the time shifts form exactly the
directed component of the given ray. -/
theorem component_eq_phase_range {v : Fin 4 → Point} {L : ℝ} {y : Path}
    (hL : 0 < L) (hy : y ∈ rays v L)
    (shift : ∀ s, timeShift y s ∈ rays v L)
    (hlocal : ∀ z ∈ range (timeShift y),
      ∃ U : Set Path, IsOpen U ∧ z ∈ U ∧ U ∩ rays v L ⊆ range (timeShift y)) :
    connectedComponentIn (rays v L) y = range (timeShift y) := by
  have sub : range (timeShift y) ⊆ rays v L := by rintro _ ⟨s, rfl⟩; exact shift s
  have self : y ∈ range (timeShift y) := by
    refine ⟨0, ContinuousMap.ext fun t => ?_⟩
    rw [timeShift_apply, add_zero]
  have he := phase_range_eq_image hL (PeriodicRay.periodic hy)
  apply component_eq_of_isolated self sub ?_ ?_ hlocal
  · rw [he]
    exact isCompact_Icc.image (continuous_timeShift y)
  · rw [he]
    exact isPreconnected_Icc.image _ (continuous_timeShift y).continuousOn

/-- Time reversal acts continuously on the space of continuous paths with
the compact-open topology. -/
theorem continuous_planar_reverse : Continuous reversePath :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_eval.comp (continuous_fst.prodMk continuous_snd.neg))

private def reversalHomeomorph : Path ≃ₜ Path where
  toEquiv := ⟨reversePath, reversePath, reversePath_reverse, reversePath_reverse⟩
  continuous_toFun := continuous_planar_reverse
  continuous_invFun := continuous_planar_reverse

private theorem reversal_component {R : Set Path} {y : Path} (hy : y ∈ R)
    (reverse : ∀ z ∈ R, reversePath z ∈ R) :
    reversePath '' connectedComponentIn R y = connectedComponentIn R (reversePath y) := by
  have hR : reversalHomeomorph '' R = R := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact reverse a ha
    · intro hz
      exact ⟨reversePath z, reverse z hz, reversePath_reverse z⟩
  have h := reversalHomeomorph.image_connectedComponentIn hy
  rw [hR] at h
  exact h

/-- Reversal-closed ray spaces give the same carrier from any member.
This does not assume that the component is already an orbit. -/
theorem carrier_eq_of_member {v : Fin 4 → Point} {L : ℝ} {x y : Path}
    (hx : x ∈ rays v L) (hy : y ∈ carrierOf v L x)
    (reverse : ∀ z ∈ rays v L, reversePath z ∈ rays v L) :
    carrierOf v L x = carrierOf v L y := by
  let R := rays v L
  have revEq {p q : Path} (hp : p ∈ R) (hq : q ∈ R)
      (h : connectedComponentIn R p = connectedComponentIn R q) :
      connectedComponentIn R (reversePath p) = connectedComponentIn R (reversePath q) := by
    rw [← reversal_component hp reverse, ← reversal_component hq reverse, h]
  rcases hy with hxy | hxy
  · have he := connectedComponentIn_eq hxy
    have hyR := connectedComponentIn_subset R x hxy
    unfold carrierOf
    rw [he, revEq hx hyR he]
  · have he := connectedComponentIn_eq hxy
    have hyR := connectedComponentIn_subset R (reversePath x) hxy
    have hr := revEq (reverse x hx) hyR he
    rw [reversePath_reverse] at hr
    unfold carrierOf
    rw [hr, he, union_comm]

/-- If both directions of a carrier member are locally isolated
phase orbits, the carrier is their union. -/
theorem planar_carrier_eq_of_local_isolation {v : Fin 4 → Point} {L : ℝ} {K : Set Path}
    {y : Path} (hL : 0 < L) (hK : K ∈ carriers v L) (hy : y ∈ K)
    (shift : ∀ z ∈ rays v L, ∀ s, timeShift z s ∈ rays v L)
    (reverse : ∀ z ∈ rays v L, reversePath z ∈ rays v L)
    (forwardLocal : ∀ z ∈ range (timeShift y),
      ∃ U : Set Path, IsOpen U ∧ z ∈ U ∧ U ∩ rays v L ⊆ range (timeShift y))
    (backwardLocal : ∀ z ∈ range (timeShift (reversePath y)),
      ∃ U : Set Path, IsOpen U ∧ z ∈ U ∧ U ∩ rays v L ⊆ range (timeShift (reversePath y))) :
    K = range (timeShift y) ∪ range (timeShift (reversePath y)) := by
  have hyR := carrier_subset hK hy
  obtain ⟨x, hx, rfl⟩ := hK
  rw [carrier_eq_of_member hx hy reverse, carrierOf,
    component_eq_phase_range hL hyR (shift y hyR) forwardLocal,
    component_eq_phase_range hL (reverse y hyR) (shift _ (reverse y hyR)) backwardLocal]

end HearingTetrahedra.Wave.OrbitCover
