import HearingTetrahedra.Wave.HalfSeries
import HearingTetrahedra.CompressedRays
import HearingTetrahedra.FirstActive.Length
import HearingTetrahedra.Wave.PeriodicTrace.CyclicTrace
import HearingTetrahedra.Wave.ForbiddenArc.SimplexRefine
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.CompactOpen

/-!
# Carriers of periodic rays, samplings and selectors

A carrier is a connected component of the space of periodic rays of one period, joined with the
component of the reversed path. Finitely many disjoint compact carriers are separated by their
positions at any sufficiently fine list of times, so smooth selectors in all positions and
delays exist. The file also constructs smooth delay densities with arbitrarily small gaps and a
prescribed law of the total delay.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff Manifold
open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- Continuous paths, with locally uniform convergence. -/
abbrev Path := C(ℝ, Point)

/-- The path is the spatial projection of a normalized compressed ray of the
tetrahedron with period `T`; `T` need not be the least period. -/
def PeriodicRay (v : Fin 4 → Point) (T : ℝ) (y : Path) : Prop :=
  ∃ Γ : ℝ → CompressedRays.Phase v, CompressedRays.Normalized v Γ ∧ CompressedRays.Covariant Γ T ∧
    ∀ u, CompressedRays.space (Γ u) = y u

/-- All periodic rays of one period. -/
def rays (v : Fin 4 → Point) (T : ℝ) : Set Path := {y | PeriodicRay v T y}

/-- The same path run backwards. -/
def reversePath (y : Path) : Path := ⟨fun u => y (-u), y.continuous.comp continuous_neg⟩

/-- The carrier of a ray: its component among the rays of the period, together
with the component of the reversed ray. -/
def carrierOf (v : Fin 4 → Point) (T : ℝ) (y : Path) : Set Path :=
  connectedComponentIn (rays v T) y ∪ connectedComponentIn (rays v T) (reversePath y)

/-- The family of all carriers of period `T`. -/
def carriers (v : Fin 4 → Point) (T : ℝ) : Set (Set Path) := carrierOf v T '' rays v T

/-- Carriers consist of periodic rays. -/
theorem carrier_subset {v : Fin 4 → Point} {T : ℝ} {K : Set Path} (h : K ∈ carriers v T) :
    K ⊆ rays v T := by
  obtain ⟨y, _, rfl⟩ := h
  exact union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)

/-- Every periodic ray lies in a carrier. -/
theorem exists_carrier {v : Fin 4 → Point} {T : ℝ} {y : Path} (h : y ∈ rays v T) :
    ∃ K ∈ carriers v T, y ∈ K :=
  ⟨_, ⟨y, h, rfl⟩, Or.inl (mem_connectedComponentIn h)⟩

/-- A periodic ray stays in the closed tetrahedron. -/
theorem PeriodicRay.inside {v : Fin 4 → Point} {T : ℝ} {y : Path} (h : PeriodicRay v T y)
    (u : ℝ) : Inside v (y u) := by
  obtain ⟨Γ, _, _, hs⟩ := h
  rw [← hs u]
  generalize Γ u = p
  induction p using Quotient.inductionOn with
  | _ z => exact z.property.1

/-- A periodic ray returns after its period. -/
theorem PeriodicRay.periodic {v : Fin 4 → Point} {T : ℝ} {y : Path} (h : PeriodicRay v T y) :
    Function.Periodic y T := by
  obtain ⟨Γ, _, hc, hs⟩ := h
  intro u
  rw [← hs, ← hs, hc u]
  generalize Γ u = p
  induction p using Quotient.inductionOn with
  | _ z => rfl

variable {m : ℕ}

/-- The time of a mark: the sum of the preceding delays. -/
def markTime (s : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : ℝ := ∑ i ∈ Finset.Iio j, s i

/-- The path is at the marked positions at the marked times. -/
def Visits (y : Path) (z : MarkedPoint m) : Prop := ∀ j, z.1 j = y (markTime z.2 j)

/-- The marked tuples of total delay `T` visited by a family of paths, with
delays restricted to a given set. -/
def closedTuples (K : Set Path) (T : ℝ) (S : Set (Fin (m + 1) → ℝ)) : Set (MarkedPoint m) :=
  {z | z.2 ∈ S ∧ ∑ j, z.2 j = T ∧ ∃ y ∈ K, Visits y z}

/-- A smooth density on the delays whose gaps lie in `(0, η)` and whose total
delay has density `ρ`. -/
structure Sampling (θ : (Fin (m + 1) → ℝ) → ℝ) (ρ : ℝ → ℝ) (η : ℝ) : Prop where
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ θ
  /-- Compact support. -/
  compact : HasCompactSupport θ
  /-- Every gap is positive and smaller than the mesh. -/
  gap : ∀ s ∈ tsupport θ, ∀ j, 0 < s j ∧ s j < η
  /-- The total delay stays in the support of the window. -/
  total : ∀ s ∈ tsupport θ, ∑ j, s j ∈ tsupport ρ
  /-- The law of the total delay. -/
  law : ∀ F : ℝ → ℂ, Continuous F →
    ∫ s, (θ s : ℂ) * F (∑ j, s j) = ∫ t, (ρ t : ℂ) * F t

/-- A smooth weight equal to one near the tuples of the carrier `K` and to zero
near the tuples of all other periodic rays of the period. -/
structure Selects (v : Fin 4 → Point) (T : ℝ) (K : Set Path) (θ : (Fin (m + 1) → ℝ) → ℝ)
    (A : MarkedPoint m → ℝ) : Prop where
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ A
  /-- Compact support. -/
  compact : HasCompactSupport A
  /-- One near the selected tuples. -/
  one : ∀ z ∈ closedTuples K T (tsupport θ), A =ᶠ[𝓝 z] 1
  /-- Zero near all other tuples. -/
  zero : ∀ z ∈ closedTuples (rays v T \ K) T (tsupport θ), A =ᶠ[𝓝 z] 0

/-- Smooth separation of a compact set from a closed set, with compact support. -/
theorem exists_smooth_selector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C Z : Set E} (hC : IsCompact C) (hZ : IsClosed Z)
    (hd : Disjoint C Z) : ∃ A : E → ℝ, ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      (∀ x ∈ C, A =ᶠ[𝓝 x] 1) ∧ ∀ x ∈ Z, A =ᶠ[𝓝 x] 0 := by
  obtain ⟨r, hr⟩ := hC.isBounded.subset_ball (0 : E)
  have hs : IsClosed (Z ∪ (Metric.ball (0 : E) r)ᶜ) :=
    hZ.union Metric.isOpen_ball.isClosed_compl
  have hdis : Disjoint (Z ∪ (Metric.ball (0 : E) r)ᶜ) C := by
    rw [disjoint_union_left]
    exact ⟨hd.symm, disjoint_left.mpr fun x hx hc => hx (hr hc)⟩
  obtain ⟨A, h0, h1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    (𝓘(ℝ, E)) hs hC.isClosed hdis
  refine ⟨A, A.contMDiff.contDiff, ?_, ?_, ?_⟩
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : E) r)
    intro x hx
    apply h0.self_of_nhdsSet
    exact Or.inr fun hb => hx (Metric.ball_subset_closedBall hb)
  · intro x hx
    exact (eventually_nhdsSet_iff_forall.mp h1) x hx
  · intro x hx
    exact (eventually_nhdsSet_iff_forall.mp h0) x (Or.inl hx)

private theorem markTime_continuous (j : Fin (m + 1)) :
    Continuous (fun s : Fin (m + 1) → ℝ => markTime s j) :=
  continuous_finsetSum _ fun i _ => continuous_apply i

/-- The tuples of a compact carrier with delays in a compact set are compact. -/
theorem isCompact_closedTuples {K : Set Path} (hK : IsCompact K) (T : ℝ)
    {S : Set (Fin (m + 1) → ℝ)} (hS : IsCompact S) : IsCompact (closedTuples K T S) := by
  let G : Path × (Fin (m + 1) → ℝ) → MarkedPoint m := fun p => (fun j => p.1 (markTime p.2 j), p.2)
  have hG : Continuous G := by
    refine Continuous.prodMk (continuous_pi fun j => ?_) continuous_snd
    exact continuous_eval.comp (continuous_fst.prodMk ((markTime_continuous j).comp continuous_snd))
  have hc : IsClosed {s : Fin (m + 1) → ℝ | ∑ j, s j = T} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have he : closedTuples K T S = G '' (K ×ˢ (S ∩ {s | ∑ j, s j = T})) := by
    ext z
    constructor
    · rintro ⟨h1, h2, y, hy, hv⟩
      exact ⟨(y, z.2), ⟨hy, h1, h2⟩, Prod.ext (funext fun j => (hv j).symm) rfl⟩
    · rintro ⟨⟨y, s⟩, ⟨hy, h1, h2⟩, rfl⟩
      exact ⟨h1, h2, y, hy, fun j => rfl⟩
  rw [he]
  exact (hK.prod (hS.inter_right hc)).image hG

/-- A fine list of marks meets every interval longer than the mesh. -/
theorem exists_mark_in {s : Fin (m + 1) → ℝ} {η c : ℝ} (hη : ∀ j, s j < η) (hc : 0 ≤ c)
    (hT : c + η ≤ ∑ j, s j) (hη0 : 0 < η) : ∃ j, markTime s j ∈ Icc c (c + η) := by
  let P : ℕ → ℝ := fun i => ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => (l : ℕ) < i), s l
  have hP0 : P 0 = 0 := by simp [P]
  have hPN : P (m + 1) = ∑ j, s j := by
    simp only [P]
    congr 1
    exact Finset.filter_true_of_mem fun l _ => l.isLt
  have hex : ∃ i, c < P i := ⟨m + 1, by rw [hPN]; linarith⟩
  classical
  let i := Nat.find hex
  have hi : c < P i := Nat.find_spec hex
  have hi0 : i ≠ 0 := by
    intro h
    rw [h, hP0] at hi
    linarith
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hi0
  have hle : P q ≤ c := not_lt.mp (Nat.find_min hex (show q < i by omega))
  have hiN : i ≤ m + 1 := Nat.find_min' hex (by rw [hPN]; linarith)
  have hstep : P i = P q + s ⟨q, by omega⟩ := by
    have hset : Finset.univ.filter (fun l : Fin (m + 1) => (l : ℕ) < i) =
        insert ⟨q, by omega⟩ (Finset.univ.filter (fun l : Fin (m + 1) => (l : ℕ) < q)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    simp only [P]
    rw [hset, Finset.sum_insert (by simp), add_comm]
  have hup : P i < c + η := by
    rw [hstep]
    linarith [hη ⟨q, by omega⟩]
  have hiN' : i < m + 1 := by
    refine lt_of_le_of_ne hiN fun h => ?_
    rw [h, hPN] at hup
    linarith
  refine ⟨⟨i, hiN'⟩, ?_⟩
  have he : markTime s ⟨i, hiN'⟩ = P i := by
    simp only [markTime, P]
    congr 1
    ext l
    simp [Fin.lt_def]
  rw [he]
  exact ⟨hi.le, hup.le⟩

/-- Two different periodic paths have disjoint positions on a short interval
inside the period. -/
private theorem exists_gap_interval {T : ℝ} (hT : 0 < T) {y y' : Path}
    (hy : Function.Periodic y T) (hy' : Function.Periodic y' T) (hne : y ≠ y') :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ c + η < T ∧ ∃ V V' : Set Point, IsOpen V ∧ IsOpen V' ∧
      Disjoint V V' ∧ MapsTo y (Icc c (c + η)) V ∧ MapsTo y' (Icc c (c + η)) V' := by
  have hu : ∃ u, y u ≠ y' u := by
    by_contra! h
    exact hne (ContinuousMap.ext h)
  obtain ⟨u, hu⟩ := hu
  obtain ⟨V, V', hV, hV', h1, h2, hd⟩ := t2_separation hu
  have hO₁ : ∀ᶠ t in 𝓝 u, y t ∈ V :=
    y.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds h1)
  have hO₂ : ∀ᶠ t in 𝓝 u, y' t ∈ V' :=
    y'.continuous.continuousAt.preimage_mem_nhds (hV'.mem_nhds h2)
  have hO := hO₁.and hO₂
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hO
  let b : ℝ := toIcoMod hT 0 u
  have hb0 : 0 ≤ b ∧ b < T := by
    have := toIcoMod_mem_Ico hT 0 u
    rwa [zero_add] at this
  have hper (d : ℝ) : y (b + d) = y (u + d) ∧ y' (b + d) = y' (u + d) := by
    have h : b + d = u + d - (toIcoDiv hT 0 u) • T := by
      simp only [b, toIcoMod]
      ring
    rw [h]
    exact ⟨hy.sub_zsmul_eq _, hy'.sub_zsmul_eq _⟩
  let q : ℝ := min r (T - b)
  have hq : 0 < q := lt_min hr (by linarith [hb0.2])
  have hq1 : q ≤ r := min_le_left _ _
  have hq2 : q ≤ T - b := min_le_right _ _
  have hin (t : ℝ) (ht : t ∈ Icc (b + q / 4) (b + q / 4 + q / 4)) : y t ∈ V ∧ y' t ∈ V' := by
    have h := hper (t - b)
    rw [add_sub_cancel] at h
    rw [h.1, h.2]
    apply hb
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]
  exact ⟨b + q / 4, q / 4, by linarith [hb0.1], by positivity, by linarith, V, V', hV, hV', hd,
    fun t ht => (hin t ht).1, fun t ht => (hin t ht).2⟩

/-- Disjoint compact families of periodic paths share no tuple on fine grids. -/
private theorem exists_separating_mesh {T : ℝ} (hT : 0 < T) {K K' : Set Path}
    (hK : IsCompact K) (hK' : IsCompact K') (hp : ∀ y ∈ K, Function.Periodic y T)
    (hp' : ∀ y ∈ K', Function.Periodic y T) (hd : Disjoint K K') : ∃ η : ℝ, 0 < η ∧
      ∀ (m : ℕ) (s : Fin (m + 1) → ℝ), (∀ j, s j < η) → ∑ j, s j = T →
        ∀ y ∈ K, ∀ y' ∈ K', ∃ j, y (markTime s j) ≠ y' (markTime s j) := by
  have key : ∃ η : ℝ, 0 < η ∧ ∀ p ∈ K ×ˢ K', ∃ c, 0 < c ∧ c + η ≤ T ∧
      ∀ t ∈ Icc c (c + η), p.1 t ≠ p.2 t := by
    apply (hK.prod hK').induction_on
      (p := fun S => ∃ η : ℝ, 0 < η ∧ ∀ p ∈ S, ∃ c, 0 < c ∧ c + η ≤ T ∧
        ∀ t ∈ Icc c (c + η), p.1 t ≠ p.2 t)
    · exact ⟨1, one_pos, fun p hp => hp.elim⟩
    · rintro S S' h ⟨η, h0, h1⟩
      exact ⟨η, h0, fun p hp => h1 p (h hp)⟩
    · rintro S S' ⟨η, h0, h1⟩ ⟨η', h0', h1'⟩
      refine ⟨min η η', lt_min h0 h0', ?_⟩
      rintro p (hp | hp)
      · obtain ⟨c, hc, hcT, h⟩ := h1 p hp
        have hm := min_le_left η η'
        exact ⟨c, hc, by linarith, fun t ht => h t ⟨ht.1, by linarith [ht.2]⟩⟩
      · obtain ⟨c, hc, hcT, h⟩ := h1' p hp
        have hm := min_le_right η η'
        exact ⟨c, hc, by linarith, fun t ht => h t ⟨ht.1, by linarith [ht.2]⟩⟩
    · rintro ⟨y, y'⟩ ⟨hy, hy'⟩
      obtain ⟨c, η, hc, hη, hcT, V, V', hV, hV', hVV, h1, h2⟩ :=
        exists_gap_interval hT (hp y hy) (hp' y' hy') (hd.ne_of_mem hy hy')
      refine ⟨{p | MapsTo p.1 (Icc c (c + η)) V ∧ MapsTo p.2 (Icc c (c + η)) V'},
        mem_nhdsWithin_of_mem_nhds ?_, η, hη, ?_⟩
      · exact (((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hV).preimage
          continuous_fst).inter ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hV').preimage
          continuous_snd)).mem_nhds ⟨h1, h2⟩
      · rintro p ⟨g1, g2⟩
        exact ⟨c, hc, hcT.le, fun t ht => hVV.ne_of_mem (g1 ht) (g2 ht)⟩
  obtain ⟨η, hη, h⟩ := key
  refine ⟨η, hη, fun m s hs hsum y hy y' hy' => ?_⟩
  obtain ⟨c, hc, hcT, hne⟩ := h (y, y') ⟨hy, hy'⟩
  obtain ⟨j, hj⟩ := exists_mark_in hs hc.le (by rw [hsum]; exact hcT) hη
  exact ⟨j, hne _ hj⟩

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le_all {ι : Type*} [Finite ι] {f : ι → ℝ} (h : ∀ i, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ f i := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ε ≤ f i :=
    eventually_all.mpr fun i =>
      (eventually_le_nhds (h i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨ε, h3, h2⟩

/-- On every sufficiently fine sampling each carrier has a selector. -/
theorem exists_selectors {v : Fin 4 → Point} {T : ℝ} (hT : 0 < T) (hf : (carriers v T).Finite)
    (hd : (carriers v T).PairwiseDisjoint id) (hc : ∀ K ∈ carriers v T, IsCompact K) :
    ∃ η : ℝ, 0 < η ∧ ∀ (m : ℕ) (θ : (Fin (m + 1) → ℝ) → ℝ), HasCompactSupport θ →
      (∀ s ∈ tsupport θ, ∀ j, s j < η) → ∀ K ∈ carriers v T, ∃ A, Selects v T K θ A := by
  have hfin : Finite (carriers v T) := hf
  have hp (K : Set Path) (hK : K ∈ carriers v T) (y : Path) (hy : y ∈ K) :
      Function.Periodic y T := PeriodicRay.periodic (carrier_subset hK hy)
  have hpair : ∀ p : carriers v T × carriers v T, ∃ η : ℝ, 0 < η ∧ (p.1 ≠ p.2 →
      ∀ (m : ℕ) (s : Fin (m + 1) → ℝ), (∀ j, s j < η) → ∑ j, s j = T →
        ∀ y ∈ p.1.val, ∀ y' ∈ p.2.val, ∃ j, y (markTime s j) ≠ y' (markTime s j)) := by
    rintro ⟨K, K'⟩
    by_cases h : K = K'
    · exact ⟨1, one_pos, fun hn => absurd h hn⟩
    · obtain ⟨η, h0, h1⟩ := exists_separating_mesh hT (hc _ K.2) (hc _ K'.2) (hp _ K.2) (hp _ K'.2)
        (hd K.2 K'.2 fun he => h (Subtype.ext he))
      exact ⟨η, h0, fun _ => h1⟩
  choose e he0 he1 using hpair
  obtain ⟨η, hη, hle⟩ := exists_pos_le_all he0
  refine ⟨η, hη, fun m θ hθ hgap K hK => ?_⟩
  let Z : Set (MarkedPoint m) :=
    ⋃ K' : {K' : carriers v T // K'.val ≠ K}, closedTuples K'.val.val T (tsupport θ)
  have hZ : IsClosed Z :=
    isClosed_iUnion_of_finite fun K' => (isCompact_closedTuples (hc _ K'.val.2) T hθ).isClosed
  have hdis : Disjoint (closedTuples K T (tsupport θ)) Z := by
    rw [disjoint_left]
    rintro z ⟨h1, h2, y, hy, hv⟩ hz
    obtain ⟨K', _, _, y', hy', hv'⟩ := mem_iUnion.mp hz
    obtain ⟨j, hj⟩ := he1 (⟨K, hK⟩, K'.val) (fun h => K'.2 (congrArg Subtype.val h).symm) m z.2
      (fun j => (hgap _ h1 j).trans_le (hle _)) h2 y hy y' hy'
    exact hj ((hv j).symm.trans (hv' j))
  obtain ⟨A, hA, hAc, hA1, hA0⟩ :=
    exists_smooth_selector (isCompact_closedTuples (hc K hK) T hθ) hZ hdis
  refine ⟨A, hA, hAc, hA1, ?_⟩
  rintro z ⟨h1, h2, y, ⟨hy, hyK⟩, hv⟩
  obtain ⟨K', hK', hyK'⟩ := exists_carrier hy
  apply hA0
  exact mem_iUnion.mpr ⟨⟨⟨K', hK'⟩, fun h => hyK (h ▸ hyK')⟩, h1, h2, y, hyK', hv⟩

end HearingTetrahedra.Wave.PeriodicTrace
