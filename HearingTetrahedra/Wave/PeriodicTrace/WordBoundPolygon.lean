import HearingTetrahedra.Wave.PeriodicTrace.ComponentCover
import HearingTetrahedra.Wave.PeriodicTrace.WordBoundBends
import HearingTetrahedra.Wave.PeriodicTrace.WordBoundDegenerate
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Periodic rays are polygons with boundedly many legs

A periodic ray is a unit speed segment between consecutive bend times, and the number of bend
times in an interval `[0,B)` is bounded in terms of `B`.  Hence every ray of period at most `B`
is a closed polygon with boundedly many legs, and the carriers of each period are finite,
compact and pairwise disjoint.
-/

noncomputable section

namespace HearingTetrahedra.Wave.PeriodicTrace

open Filter Set
open TetraGram hiding volume
open FourFacePaths CompressedRays OrbitCover
open scoped Topology RealInnerProductSpace ContDiff BigOperators

variable {v : Tet} {Γ : ℝ → Phase v}

/-- The number of bend times of normalized rays in `[0,B)` is bounded in terms of `B`. -/
theorem exists_bend_bound (v : Tet) (B : ℝ) :
    ∃ N : ℕ, ∀ Γ : ℝ → Phase v, Normalized v Γ → ∀ S : Finset ℝ,
      (∀ t ∈ S, t ∈ Ico 0 B ∧ Bent (fun s => space (Γ s)) t) → S.card ≤ N := by
  classical
  set G := ∑ k, ‖grad v k‖ + 1 with hGdef
  have hG : 0 < G := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => norm_nonneg (grad v k)
    linarith
  set δ := 1 / (8 * G) with hδdef
  have hδ : 0 < δ := by positivity
  let Nm : Face → ℕ := fun m =>
    if h : ∃ q : Point, ∀ k ∈ Finset.univ.erase m, bary v k q = 0 then
      (exists_bend_bound_of_faces v (Finset.univ.erase m) h).choose else 0
  refine ⟨(∑ m, Nm m) * (Nat.floor (B / δ) + 1), fun Γ hΓ S hS => ?_⟩
  let bin : ℝ → ℕ := fun t => Nat.floor (t / δ)
  have hmaps : ∀ t ∈ S, bin t ∈ Finset.range (Nat.floor (B / δ) + 1) := by
    intro t ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor
      (div_le_div_of_nonneg_right (hS t ht).1.2.le hδ.le)))
  have hfiber : ∀ j ∈ Finset.range (Nat.floor (B / δ) + 1),
      (S.filter fun t => bin t = j).card ≤ ∑ m, Nm m := by
    intro j _
    set a : ℝ := j * δ with ha
    obtain ⟨m, hm⟩ : ∃ m : Face, 1 / 4 ≤ bary v m (space (Γ a)) := by
      have h : ∑ _m : Face, (1 / 4 : ℝ) ≤ ∑ m, bary v m (space (Γ a)) := by
        rw [bary_sum]
        simp
      obtain ⟨m, _, hm⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
      exact ⟨m, hm⟩
    have hq : ∃ q : Point, ∀ k ∈ Finset.univ.erase m, bary v k q = 0 := by
      by_cases hv : AffineIndependent ℝ v
      · refine ⟨v m, fun k hk => ?_⟩
        rw [bary_vertex v hv, if_neg (Finset.ne_of_mem_erase hk)]
      · have hm0 : m = 0 := by
          by_contra h
          rw [bary_eq_if_of_not_affineIndependent hv, if_neg h] at hm
          norm_num at hm
        refine ⟨0, fun k hk => ?_⟩
        rw [bary_eq_if_of_not_affineIndependent hv, if_neg]
        rw [← hm0]
        exact Finset.ne_of_mem_erase hk
    have hW : ∀ t ∈ Icc a (a + δ), space (Γ t) ∈ offFaces v (Finset.univ.erase m : Finset Face) := by
      intro t ht k hk
      have hkm : k = m := by
        by_contra h
        exact hk (Finset.mem_erase.mpr ⟨h, Finset.mem_univ k⟩)
      rw [hkm]
      have h1 := bary_sub v m (space (Γ t)) (space (Γ a))
      have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (grad v m) (space (Γ t) - space (Γ a)))
      have h3 : ‖space (Γ t) - space (Γ a)‖ ≤ δ :=
        (OrbitCover.norm_sub_le hΓ ht.1).trans (by linarith [ht.2])
      have h4 : ‖grad v m‖ ≤ G := by
        have := Finset.single_le_sum (fun k _ => norm_nonneg (grad v k)) (Finset.mem_univ m)
        linarith
      have h5 := mul_le_mul h4 h3 (norm_nonneg _) hG.le
      have h6 : G * δ = 1 / 8 := by
        rw [hδdef]
        field_simp
      linarith
    have hb := (exists_bend_bound_of_faces v (Finset.univ.erase m) hq).choose_spec Γ hΓ a (a + δ)
      hW (S.filter fun t => bin t = j) (fun t ht => by
        obtain ⟨htS, htj⟩ := Finset.mem_filter.mp ht
        have ht0 := (hS t htS).1.1
        have h1 := Nat.floor_le (div_nonneg ht0 hδ.le)
        have h2 := Nat.lt_floor_add_one (t / δ)
        have e : Nat.floor (t / δ) = j := htj
        rw [e, le_div_iff₀ hδ] at h1
        rw [e, div_lt_iff₀ hδ, add_mul, one_mul] at h2
        exact ⟨⟨h1, h2.le⟩, (hS t htS).2⟩)
    refine hb.trans (le_trans ?_ (Finset.single_le_sum (f := Nm) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ m)))
    simp only [Nm, dif_pos hq, le_refl]
  have h := Finset.card_le_mul_card_image_of_maps_to hmaps _ hfiber
  rwa [Finset.card_range] at h

/-- Between two times without an interior bend a normalized ray is a straight segment of
unit speed. -/
theorem exists_unit_segment (hΓ : Normalized v Γ) {s r : ℝ} (hsr : s < r)
    (h : ∀ t ∈ Ioo s r, ¬ Bent (fun u => space (Γ u)) t) :
    ∃ p : Point, ‖p‖ = 1 ∧ ∀ t ∈ Icc s r, space (Γ t) = space (Γ s) + (t - s) • p := by
  set y : ℝ → Point := fun u => space (Γ u) with hy
  have hc : Continuous y := continuous_space.comp (continuous_ray hΓ)
  have hloc (t : ℝ) (ht : t ∈ Ioo s r) : ∃ u : Point, ∀ᶠ t' in 𝓝 t, HasDerivAt y u t' := by
    obtain ⟨x, u, hxu⟩ := not_not.mp (h t ht)
    refine ⟨u, ?_⟩
    filter_upwards [eventually_eventually_nhds.mpr hxu] with t' ht'
    have h1 : HasDerivAt (fun a : ℝ => x + a • u) u t' := by
      simpa using ((hasDerivAt_id t').smul_const u).const_add x
    exact h1.congr_of_eventuallyEq ht'
  have hd (t : ℝ) (ht : t ∈ Ioo s r) : HasDerivAt (deriv y) 0 t := by
    obtain ⟨u, hu⟩ := hloc t ht
    have e : deriv y =ᶠ[𝓝 t] fun _ => u := by
      filter_upwards [hu] with t' ht'
      exact ht'.deriv
    exact (hasDerivAt_const t u).congr_of_eventuallyEq e
  have hdy (t : ℝ) (ht : t ∈ Ioo s r) : HasDerivAt y (deriv y t) t := by
    obtain ⟨u, hu⟩ := hloc t ht
    exact hu.self_of_nhds.differentiableAt.hasDerivAt
  set c := (s + r) / 2 with hcdef
  have hcm : c ∈ Ioo s r := by constructor <;> simp only [hcdef] <;> linarith
  set p := deriv y c with hp
  have hconst (t : ℝ) (ht : t ∈ Ioo s r) : deriv y t = p :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht).deriv) ht hcm
  have hg (t : ℝ) (ht : t ∈ Ioo s r) : HasDerivAt (fun a => y a - a • p) 0 t := by
    have h1 := (hdy t ht).fun_sub ((hasDerivAt_id t).smul_const p)
    simpa [hconst t ht] using h1
  have hline : EqOn y (fun t => y c + (t - c) • p) (Ioo s r) := by
    intro t ht
    have h1 : y t - t • p = y c - c • p :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (hg t ht).deriv) ht hcm
    change y t = y c + (t - c) • p
    rw [sub_smul, eq_add_of_sub_eq h1]
    abel
  have hline' : EqOn y (fun t => y c + (t - c) • p) (Icc s r) :=
    hline.of_subset_closure hc.continuousOn (by fun_prop) Ioo_subset_Icc_self
      (closure_Ioo hsr.ne).ge
  have hunit : ‖p‖ = 1 := by
    obtain ⟨t, ht, hg⟩ : ∃ t ∈ Ioo s r, ¬ Hyperbolic (Γ t) := by
      by_contra hcon
      push Not at hcon
      exact (Cardinal.Real.Ioo_countable_iff.mp
        ((countable_hyperbolic hΓ).mono fun t ht => hcon t ht)).not_gt hsr
    have hgl := (glancing_or_hyperbolic (Γ t)).resolve_right hg
    have e : p = momentum Γ t := by
      apply ext_inner_right ℝ
      intro w
      have o : LocalObservable v univ fun z => ⟪z.1.1, w⟫ :=
        { smooth := fun _ _ _ _ =>
            ((contDiff_fst.comp contDiff_fst).inner ℝ contDiff_const).contDiffAt
          invariant := fun z z' _ _ _ _ h => by rw [h.1] }
      have h1 := o.hasDerivAt_of_glancing isOpen_univ hΓ (mem_univ (space (Γ t))) hgl
      have e1 : along (fun z => ⟪z.1.1, w⟫) Γ = fun a => ⟪y a, w⟫ := by
        funext a
        rw [along, lift_space]
      have e2 : fderiv ℝ (fun z : Ambient => ⟪z.1.1, w⟫) (lift (Γ t)).val
          (flow (lift (Γ t)).val) = ⟪momentum Γ t, w⟫ := by
        let ℓ : Ambient →L[ℝ] ℝ := ((innerSL ℝ w).comp (ContinuousLinearMap.fst ℝ Point ℝ)).comp
          (ContinuousLinearMap.fst ℝ (Point × ℝ) (Point × ℝ))
        have e3 : (fun z : Ambient => ⟪z.1.1, w⟫) = ℓ := by
          funext z
          exact real_inner_comm w z.1.1
        rw [e3, ℓ.fderiv]
        exact real_inner_comm _ w
      rw [e1, e2] at h1
      have h2 := (hdy t ht).inner ℝ (hasDerivAt_const t w)
      rw [inner_zero_right, zero_add, hconst t ht] at h2
      exact h2.unique h1
    rw [e]
    exact norm_momentum hΓ t
  refine ⟨p, hunit, fun t ht => ?_⟩
  have h1 := hline' ht
  have h2 := hline' (left_mem_Icc.mpr hsr.le)
  change y t = y s + (t - s) • p
  rw [h1, h2]
  change y c + (t - c) • p = y c + (s - c) • p + (t - s) • p
  module

/-- The rays of period at most `B` are closed polygons with a bounded number of legs. -/
theorem exists_polygonalRays (v : Tet) (B : ℝ) :
    ∃ n : ℕ, ∀ L : ℝ, 0 < L → L ≤ B → PolygonalRays v L n := by
  classical
  obtain ⟨N, hN⟩ := exists_bend_bound v B
  refine ⟨N, fun L hL hLB y hy => ?_⟩
  obtain ⟨Γ, hΓ, _, hs⟩ := hy
  have e : (fun s => space (Γ s)) = y := funext hs
  have hcard (S : Finset ℝ) (hS : ∀ t ∈ S, t ∈ Ico 0 L ∧ Bent y t) : S.card ≤ N :=
    hN Γ hΓ S fun t ht => by
      rw [e]
      exact ⟨⟨(hS t ht).1.1, (hS t ht).1.2.trans_le hLB⟩, (hS t ht).2⟩
  have hfin : {t | t ∈ Ico 0 L ∧ Bent y t}.Finite := by
    by_contra h
    obtain ⟨S, hS, hc⟩ := Set.Infinite.exists_subset_card_eq h (N + 1)
    have := hcard S fun t ht => hS ht
    omega
  set F := hfin.toFinset with hF
  have hmemF (t : ℝ) : t ∈ F ↔ t ∈ Ico 0 L ∧ Bent y t := by
    rw [hF, Set.Finite.mem_toFinset]
    rfl
  have hFN : F.card ≤ N := hcard F fun t ht => (hmemF t).mp ht
  set f := F.orderEmbOfFin rfl with hf
  have hfm (i : Fin F.card) : f i ∈ Ico 0 L ∧ Bent y (f i) :=
    (hmemF _).mp (F.orderEmbOfFin_mem rfl i)
  set τ : ℕ → ℝ := fun k =>
    if k = 0 then 0 else if h : k - 1 < F.card then f ⟨k - 1, h⟩ else L with hτ
  have hτ0 : τ 0 = 0 := if_pos rfl
  have hτs (k : ℕ) : τ (k + 1) = if h : k < F.card then f ⟨k, h⟩ else L := by
    simp only [hτ, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
  have hτmem (k : ℕ) : τ k ∈ Icc 0 L := by
    rcases k with _ | k
    · rw [hτ0]
      exact ⟨le_rfl, hL.le⟩
    · rw [hτs]
      split_ifs with h
      · exact ⟨(hfm _).1.1, (hfm _).1.2.le⟩
      · exact ⟨hL.le, le_rfl⟩
  have hmono : Monotone τ := by
    refine monotone_nat_of_le_succ fun k => ?_
    rcases k with _ | k
    · rw [hτ0]
      exact (hτmem 1).1
    · rw [hτs, hτs]
      by_cases h : k + 1 < F.card
      · rw [dif_pos h, dif_pos (show k < F.card by omega)]
        exact f.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k))
      · rw [dif_neg h]
        split_ifs with h'
        · exact (hfm _).1.2.le
        · exact le_rfl
  refine ⟨τ, hmono, ?_, fun k _ => ?_⟩
  · rw [hτs, dif_neg (not_lt.mpr hFN), hτ0, zero_add]
  rcases (hmono (Nat.le_succ k)).eq_or_lt with heq | hlt
  · refine ⟨y (τ k), 0, fun t ht => ?_⟩
    rw [Nat.succ_eq_add_one] at heq
    rw [← heq] at ht
    rw [le_antisymm ht.2 ht.1, smul_zero, add_zero]
  rw [Nat.succ_eq_add_one] at hlt
  have hgap : ∀ t ∈ Ioo (τ k) (τ (k + 1)), ¬ Bent (fun u => space (Γ u)) t := by
    intro t ht hb
    rw [e] at hb
    have htm : t ∈ Ico 0 L :=
      ⟨(hτmem k).1.trans ht.1.le, ht.2.trans_le (hτmem (k + 1)).2⟩
    have htF : t ∈ range f := by
      rw [hf, Finset.range_orderEmbOfFin]
      exact (hmemF t).mpr ⟨htm, hb⟩
    obtain ⟨j, hj⟩ := htF
    have hj' : τ (j.val + 1) = t := by rw [hτs, dif_pos j.isLt, Fin.eta, hj]
    rw [← hj'] at ht
    have h1 : k < j.val + 1 := hmono.reflect_lt ht.1
    have h2 : j.val + 1 < k + 1 := hmono.reflect_lt ht.2
    omega
  obtain ⟨p, _, hp⟩ := exists_unit_segment hΓ hlt hgap
  refine ⟨y (τ k) - τ k • p, p, fun t ht => ?_⟩
  have h := hp t ht
  rw [hs, hs] at h
  rw [h, sub_smul]
  abel

/-- For a tetrahedron of one of the five wave types and for every length up to the first active one,
the periodic rays of this length form finitely many disjoint compact carriers. -/
theorem finiteCarriers : FiniteCarriers :=
  finiteCarriers_of_polygonalRays fun v _ _ L hL _ =>
    let ⟨n, h⟩ := exists_polygonalRays v L
    ⟨n, h L hL le_rfl⟩

end HearingTetrahedra.Wave.PeriodicTrace
