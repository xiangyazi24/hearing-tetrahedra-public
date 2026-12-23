import HearingTetrahedra.Wave.PeriodicTrace.CyclicTrace
import HearingTetrahedra.Wave.ImageEvaluation.MarkRemoval
import HearingTetrahedra.Wave.ImageEvaluation.DelayMerge
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # Refinement of a cyclic word by mark-free samples

The trace of a joint test is a finite sum of traces of longer words: a mark is
inserted inside a gap, its position is split by a partition of unity, and the
delay is split by a smooth law of mass one. Refinements compose. -/

noncomputable section
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology BigOperators ContDiff
open HearingTetrahedra.TetraGram

namespace HearingTetrahedra.Wave.ForbiddenTrace.CutBox
open PeriodicTrace ImageEvaluation

/-- A finite family of longer words whose traces add up to the trace of every
joint test supported in `S`. -/
structure Refinement (f : ℕ → Point → ℂ) (freq : ℕ → ℝ) {m : ℕ} (S : Set (MarkedPoint m)) where
  /-- The words. -/
  G : Type
  /-- There are finitely many. -/
  fin : Fintype G
  /-- The number of gaps, minus one, of each word. -/
  depth : G → ℕ
  /-- The marks and delays of the original word. -/
  map : ∀ g, MarkedPoint (depth g) →L[ℝ] MarkedPoint m
  /-- The weight of each word. -/
  weight : ∀ g, MarkedPoint (depth g) → ℂ
  /-- The weights are joint tests. -/
  test : ∀ g, JointTest (weight g)
  /-- The trace identity. -/
  identity : ∀ u : MarkedPoint m → ℂ, JointTest u → tsupport u ⊆ S → ∀ k : ℝ,
    cyclicTrace f freq u k =
      ∑ g ∈ @Finset.univ G fin, cyclicTrace f freq (fun z => weight g z * u (map g z)) k

theorem jointTest_weight_comp {m n : ℕ} {φ : MarkedPoint n → ℂ} (hφ : JointTest φ)
    (L : MarkedPoint n →L[ℝ] MarkedPoint m) {u : MarkedPoint m → ℂ} (hu : JointTest u) :
    JointTest (fun z => φ z * u (L z)) :=
  ⟨hφ.1.mul (hu.1.comp L.contDiff), hφ.2.mul_right⟩

/-- A smooth compactly supported function equal to one on a compact set. -/
theorem exists_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) :
    ∃ θ : E → ℂ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ ∀ x ∈ S, θ x = 1 := by
  obtain ⟨R, hR, hsub⟩ := hS.isBounded.subset_closedBall_lt 0 (0 : E)
  let b : ContDiffBump (0 : E) := ⟨R, R+1, hR, by linarith⟩
  refine ⟨fun x => (b x : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero, fun x hx => ?_⟩
  change (b x : ℂ) = 1
  rw [b.one_of_mem_closedBall (hsub hx), Complex.ofReal_one]

/-- The word itself. -/
def Refinement.one (f : ℕ → Point → ℂ) (freq : ℕ → ℝ) {m : ℕ} {S : Set (MarkedPoint m)}
    (hS : IsCompact S) : Refinement f freq S where
  G := Unit
  fin := inferInstance
  depth _ := m
  map _ := ContinuousLinearMap.id ℝ _
  weight _ := (exists_cutoff hS).choose
  test _ := ⟨(exists_cutoff hS).choose_spec.1, (exists_cutoff hS).choose_spec.2.1⟩
  identity u _ hsub k := by
    rw [Finset.univ_unique, Finset.sum_singleton]
    congr 1
    funext z
    change u z = (exists_cutoff hS).choose z * u z
    by_cases h : u z = 0
    · rw [h, mul_zero]
    · rw [(exists_cutoff hS).choose_spec.2.2 z (hsub (subset_tsupport u h)), one_mul]

/-- Removal of an inserted sample, as a linear map. -/
def dropMarkCLM {m : ℕ} (i : Fin (m+1)) : MarkedPoint (m+1) →L[ℝ] MarkedPoint m :=
  LinearMap.toContinuousLinearMap
    { toFun := dropMark i
      map_add' := fun a b => by
        refine Prod.ext rfl (funext fun l => ?_)
        change joinDelay i (a.2 + b.2) l = joinDelay i a.2 l + joinDelay i b.2 l
        by_cases h : l = i
        · subst h
          simp only [joinDelay, Fin.removeNth, Pi.add_apply, Pi.single_eq_same]
          ring
        · simp only [joinDelay, Fin.removeNth, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
      map_smul' := fun c a => by
        refine Prod.ext rfl (funext fun l => ?_)
        change joinDelay i (c • a.2) l = c * joinDelay i a.2 l
        by_cases h : l = i
        · subst h
          simp only [joinDelay, Fin.removeNth, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
            smul_eq_mul]
          ring
        · simp only [joinDelay, Fin.removeNth, Pi.add_apply, Pi.smul_apply,
            Pi.single_eq_of_ne h, add_zero, smul_eq_mul] }

/-- One mark-free sample inside the gap `i`: its position is split by the
partition `χ`, and the two delays by the law `ψ` of mass one. -/
def Refinement.sample {U : Set Point} {f : ℕ → Point → ℂ} (hf : OrthonormalModes f)
    (hcar : CarriedBy f U) {freq : ℕ → ℝ} (hg : CubicGrowth freq) {m : ℕ} (i : Fin (m+1))
    {S : Set (MarkedPoint m)} (hS : IsCompact S) {p : Point} (hp : p ∈ U)
    {G : Type} [Fintype G] (χ : G → Point → ℂ) (hχ : ∀ g, ContDiff ℝ ∞ (χ g))
    (hχc : ∀ g, HasCompactSupport (χ g)) (hχ1 : ∀ x ∈ U, ∑ g, χ g x = 1)
    (ψ : ℝ → ℝ → ℂ) (hψ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ψ q.1 q.2)) {I : Set ℝ}
    (hI : IsCompact I) (hψI : ∀ r t, t ∉ I → ψ r t = 0)
    (hψ1 : ∀ z ∈ S, ∫ t, ψ (z.2 i) t = 1) : Refinement f freq S where
  G := G
  fin := inferInstance
  depth _ := m+1
  map _ := dropMarkCLM i
  weight g z := χ g (z.1 i.succ) * ψ ((dropMark i z).2 i) (z.2 i.succ) *
    (exists_cutoff hS).choose (dropMark i z)
  test g := by
    have hθ := (exists_cutoff hS).choose_spec
    set θ := (exists_cutoff hS).choose
    have hd : ContDiff ℝ ∞ (dropMark (m := m) i) := contDiff_dropMark i
    constructor
    · have h1 : ContDiff ℝ ∞ (fun z : MarkedPoint (m+1) => χ g (z.1 i.succ)) :=
        (hχ g).comp ((contDiff_apply ℝ Point i.succ).comp contDiff_fst)
      have h2 : ContDiff ℝ ∞ (fun z : MarkedPoint (m+1) =>
          ψ ((dropMark i z).2 i) (z.2 i.succ)) :=
        hψ.comp (((contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp hd)).prodMk
          ((contDiff_apply ℝ ℝ i.succ).comp contDiff_snd))
      exact (h1.mul h2).mul (hθ.1.comp hd)
    · have hins : Continuous (fun q : (MarkedPoint m × ℝ) × Point =>
          insertMark i q.2 q.1) := by
        refine Continuous.prodMk (Continuous.finInsertNth i.succ continuous_snd
          (continuous_fst.comp (continuous_fst.comp continuous_fst))) ?_
        exact (contDiff_splitDelay i).continuous.comp
          (f := fun q : (MarkedPoint m × ℝ) × Point => (q.1.1.2, q.1.2)) (by fun_prop)
      refine HasCompactSupport.intro
        (((hθ.2.1.isCompact.prod hI).prod (hχc g).isCompact).image hins) (fun z hz => ?_)
      by_contra hne
      have h3 := right_ne_zero_of_mul hne
      have h12 := left_ne_zero_of_mul hne
      have h1 := left_ne_zero_of_mul h12
      have h2 := right_ne_zero_of_mul h12
      have ht : z.2 i.succ ∈ I := by
        by_contra h
        exact h2 (hψI _ _ h)
      refine hz ⟨((dropMark i z, z.2 i.succ), z.1 i.succ),
        ⟨⟨subset_tsupport θ h3, ht⟩, subset_tsupport (χ g) h1⟩, ?_⟩
      refine Prod.ext ?_ (splitDelay_joinDelay i z.2)
      exact Fin.insertNth_self_removeNth i.succ z.1
  identity u hu hsub k := by
    have hθ := (exists_cutoff hS).choose_spec
    set θ := (exists_cutoff hS).choose
    let w : G → MarkedPoint (m+1) → ℂ := fun g z =>
      (χ g (z.1 i.succ) * ψ ((dropMark i z).2 i) (z.2 i.succ) * θ (dropMark i z)) *
        u (dropMarkCLM i z)
    have hw (g : G) : JointTest (w g) := by
      have hd : ContDiff ℝ ∞ (dropMark (m := m) i) := contDiff_dropMark i
      have h1 : ContDiff ℝ ∞ (fun z : MarkedPoint (m+1) => χ g (z.1 i.succ)) :=
        (hχ g).comp ((contDiff_apply ℝ Point i.succ).comp contDiff_fst)
      have h2 : ContDiff ℝ ∞ (fun z : MarkedPoint (m+1) =>
          ψ ((dropMark i z).2 i) (z.2 i.succ)) :=
        hψ.comp (((contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp hd)).prodMk
          ((contDiff_apply ℝ ℝ i.succ).comp contDiff_snd))
      refine ⟨((h1.mul h2).mul (hθ.1.comp hd)).mul (hu.1.comp hd), ?_⟩
      have hins : Continuous (fun q : (MarkedPoint m × ℝ) × Point =>
          insertMark i q.2 q.1) := by
        refine Continuous.prodMk (Continuous.finInsertNth i.succ continuous_snd
          (continuous_fst.comp (continuous_fst.comp continuous_fst))) ?_
        exact (contDiff_splitDelay i).continuous.comp
          (f := fun q : (MarkedPoint m × ℝ) × Point => (q.1.1.2, q.1.2)) (by fun_prop)
      refine HasCompactSupport.intro
        (((hu.2.isCompact.prod hI).prod (hχc g).isCompact).image hins) (fun z hz => ?_)
      by_contra hne
      have h4 := right_ne_zero_of_mul hne
      have h123 := left_ne_zero_of_mul hne
      have h12 := left_ne_zero_of_mul h123
      have h1 := left_ne_zero_of_mul h12
      have h2 := right_ne_zero_of_mul h12
      have ht : z.2 i.succ ∈ I := by
        by_contra h
        exact h2 (hψI _ _ h)
      refine hz ⟨((dropMark i z, z.2 i.succ), z.1 i.succ),
        ⟨⟨subset_tsupport u h4, ht⟩, subset_tsupport (χ g) h1⟩, ?_⟩
      refine Prod.ext ?_ (splitDelay_joinDelay i z.2)
      exact Fin.insertNth_self_removeNth i.succ z.1
    obtain ⟨hW, hsum⟩ := cyclicTrace_sum hf hg Finset.univ w (fun g _ => hw g) k
    change _ = ∑ g, cyclicTrace f freq (w g) k
    rw [← hsum]
    have hfac (z : MarkedPoint (m+1)) : (∑ g, w g z) =
        (∑ g, χ g (z.1 i.succ)) * (ψ ((dropMark i z).2 i) (z.2 i.succ) *
          θ (dropMark i z) * u (dropMark i z)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      change χ g (z.1 i.succ) * ψ ((dropMark i z).2 i) (z.2 i.succ) * θ (dropMark i z) *
        u (dropMark i z) = _
      ring
    have hinv (z : MarkedPoint (m+1)) (hz : ∀ j, z.1 j ∈ U) :
        (∑ g, w g z) = ∑ g, w g (i.succ.insertNth p (i.succ.removeNth z.1), z.2) := by
      have hd : dropMark i ((i.succ.insertNth p (i.succ.removeNth z.1), z.2) :
          MarkedPoint (m+1)) = dropMark i z :=
        Prod.ext (Fin.removeNth_insertNth (α := fun _ => Point) i.succ p _) rfl
      rw [hfac, hfac, hd]
      change (∑ g, χ g (z.1 i.succ)) * _ =
        (∑ g, χ g ((i.succ.insertNth p (i.succ.removeNth z.1) : Fin (m+2) → Point) i.succ)) * _
      rw [Fin.insertNth_apply_same, hχ1 _ (hz _), hχ1 p hp]
    rw [cyclicTrace_removeMark hf hcar hW i hinv]
    congr 1
    funext z
    change u z = ∫ t, ∑ g, w g (insertMark i p (z, t))
    have h (t : ℝ) : (∑ g, w g (insertMark i p (z, t))) = ψ (z.2 i) t * (θ z * u z) := by
      have hd : dropMark i (insertMark i p (z, t)) = z :=
        Prod.ext (Fin.removeNth_insertNth (α := fun _ => Point) i.succ p _)
          (joinDelay_splitDelay i z.2 t)
      have h1 : (insertMark i p (z, t)).1 i.succ = p :=
        Fin.insertNth_apply_same (α := fun _ => Point) _ _ _
      have h2 : (insertMark i p (z, t)).2 i.succ = t :=
        Fin.insertNth_apply_same (α := fun _ => ℝ) _ _ _
      rw [hfac, hd, h1, h2, hχ1 p hp, one_mul, mul_assoc]
    simp only [h]
    rw [integral_mul_const]
    by_cases hz : u z = 0
    · rw [hz, mul_zero, mul_zero]
    · have hzS := hsub (subset_tsupport u hz)
      rw [hψ1 z hzS, hθ.2.2 z hzS, one_mul, one_mul]

/-- A smooth delay law of mass one which splits a delay near its middle. -/
theorem exists_split_law {T : Set ℝ} (hT : IsCompact T) {h : ℝ} (hh : 0 < h) :
    ∃ ψ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (fun q : ℝ × ℝ => ψ q.1 q.2) ∧
      (∃ I : Set ℝ, IsCompact I ∧ ∀ r t, t ∉ I → ψ r t = 0) ∧
      (∀ r ∈ T, ∫ t, ψ r t = 1) ∧ ∀ r t, ψ r t ≠ 0 → |t - r/2| ≤ h := by
  obtain ⟨κ, hκ, hκc, hκ1⟩ := exists_cutoff hT
  let b : ContDiffBump (0 : ℝ) := ⟨h/2, h, by positivity, by linarith⟩
  let d : ℝ → ℝ := b.normed volume
  have hd : ContDiff ℝ ∞ d := b.contDiff_normed
  have hds (x : ℝ) (hx : d x ≠ 0) : |x| < h := by
    have h1 : x ∈ Function.support d := hx
    rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h1
    exact h1
  have hne (r t : ℝ) (hψ : κ r * (d (t - r/2) : ℂ) ≠ 0) : κ r ≠ 0 ∧ |t - r/2| < h :=
    ⟨left_ne_zero_of_mul hψ, hds _ (Complex.ofReal_ne_zero.mp (right_ne_zero_of_mul hψ))⟩
  refine ⟨fun r t => κ r * (d (t - r/2) : ℂ), ?_, ?_, ?_, fun r t hψ => (hne r t hψ).2.le⟩
  · exact (hκ.comp contDiff_fst).mul (Complex.ofRealCLM.contDiff.comp
      (hd.comp (contDiff_snd.sub (contDiff_fst.div_const 2))))
  · refine ⟨(fun q : ℝ × ℝ => q.1/2 + q.2) '' (tsupport κ ×ˢ Icc (-h) h),
      (hκc.isCompact.prod isCompact_Icc).image (by fun_prop), fun r t ht => ?_⟩
    by_contra hψ
    obtain ⟨h1, h2⟩ := hne r t hψ
    exact ht ⟨(r, t - r/2), ⟨subset_tsupport κ h1, (abs_le.mp h2.le)⟩, by ring⟩
  · intro r hr
    change ∫ t, κ r * (d (t - r/2) : ℂ) = 1
    rw [hκ1 r hr]
    simp only [one_mul]
    rw [integral_complex_ofReal, integral_sub_right_eq_self d (r/2), b.integral_normed,
      Complex.ofReal_one]

end HearingTetrahedra.Wave.ForbiddenTrace.CutBox
