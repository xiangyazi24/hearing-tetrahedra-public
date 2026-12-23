import HearingTetrahedra.Rigidity.Statements
import HearingTetrahedra.Wave.FirstArrival.FiniteExpansion
import HearingTetrahedra.Wave.PeriodicTrace.PolynomialSymbol
import HearingTetrahedra.Wave.PeriodicTrace.SamplingLaw
import HearingTetrahedra.Wave.PeriodicTrace.TiedCensus
import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements

/-!
# The wave trace at the first active length from the geometry of the rays and the local traces

The windowed spectral sum equals the marked trace of a fine sampling. Selectors split it into
the traces near the finitely many carriers and a trace that no periodic ray visits. The carrier
evaluations then give one glide multiple, a polynomial, and one circle integral per row, whose
expansion has the Borel transform of the row germ.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Dirichlet
open HearingTetrahedra.Rigidity HearingTetrahedra.FirstActive HearingTetrahedra.FourFacePaths
open HearingTetrahedra.ContactTypes (SupportLabel)

namespace HearingTetrahedra.Wave.PeriodicTrace

variable {v : Fin 4 → Point}

/-- The windowed spectral sum is the marked trace with the full weight. -/
private theorem dirichletTrace_full (B : DirichletEigenbasis (tetrahedronInterior v))
    {χ : Point → ℝ} (hχ : ∀ x ∈ (tetrahedronInterior v : Set Point), χ x = 1) {m : ℕ}
    {θ : (Fin (m + 1) → ℝ) → ℝ} {ρ : ℝ → ℝ} {η : ℝ} (hθ : Sampling θ ρ η) (k : ℝ) :
    dirichletTrace B (fun z : MarkedPoint m => (∏ j, χ (z.1 j)) * θ z.2) k =
      windowed (eigenvalueSequence v) ρ k := by
  have hlaw (l : ℝ) : (∫ s, (θ s : ℂ) *
      Complex.exp (Complex.I * ((l * ∑ j, s j : ℝ) : ℂ))) =
      ∫ t, (ρ t : ℂ) * Complex.exp (Complex.I * ((l * t : ℝ) : ℂ)) :=
    hθ.law (fun t => Complex.exp (Complex.I * ((l * t : ℝ) : ℂ))) (by fun_prop)
  rw [dirichletTrace, cyclicTrace_product (orthonormal_eigenModes B)
    (fun n => physical_ae_zero (B.basis n)) hχ hlaw k, windowed]
  congr 1
  funext n
  rw [windowedTerm, eigenvalueSequence_eq B]
  rfl

private theorem weight_jointTest {m : ℕ} {A : MarkedPoint m → ℝ} {θ : (Fin (m + 1) → ℝ) → ℝ}
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (fun z : MarkedPoint m => A z * θ z.2) ∧
      HasCompactSupport (fun z : MarkedPoint m => A z * θ z.2) :=
  ⟨hA.mul (hθ.comp contDiff_snd), hc.mul_right⟩

private theorem JointTest.of_real {m : ℕ} {w : MarkedPoint m → ℝ}
    (h : ContDiff ℝ ∞ w ∧ HasCompactSupport w) : JointTest (fun z => ((w z : ℝ) : ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp h.1, h.2.comp_left (g := Complex.ofReal) Complex.ofReal_zero⟩

/-- The weight left after removing all selectors is visited by no periodic ray. -/
private theorem remainder_forbidden {L ε η : ℝ} (hf : (carriers v L).Finite)
    (hd : (carriers v L).PairwiseDisjoint id)
    (hiso : ∀ T ∈ Ioo (L - ε) (L + ε), (rays v T).Nonempty → T = L)
    {χ : Point → ℝ} (hχ : ∀ x, Inside v x → χ =ᶠ[𝓝 x] 1) {ρ : ℝ → ℝ} (hρ : WindowCutoff ρ L ε)
    {m : ℕ} {θ : (Fin (m + 1) → ℝ) → ℝ} (hθ : Sampling θ ρ η)
    {A : Set Path → MarkedPoint m → ℝ} (hA : ∀ K ∈ carriers v L, Selects v L K θ (A K)) :
    let w := fun z : MarkedPoint m =>
      (∏ j, χ (z.1 j)) * θ z.2 - ∑ K ∈ hf.toFinset, A K z * θ z.2
    (∀ z ∈ tsupport w, ∀ j, 0 < z.2 j) ∧
      ∀ z ∈ tsupport w, ∀ y : Path, PeriodicRay v (∑ j, z.2 j) y → ¬ Visits y z := by
  intro w
  have hsub : ∀ z ∈ tsupport w, z.2 ∈ tsupport θ := by
    have h : tsupport w ⊆ Prod.snd ⁻¹' tsupport θ := by
      apply closure_minimal _ ((isClosed_tsupport θ).preimage continuous_snd)
      intro z hz
      by_contra hn
      apply hz
      have h0 : θ z.2 = 0 := image_eq_zero_of_notMem_tsupport hn
      simp [w, h0]
    exact h
  refine ⟨fun z hz j => (hθ.gap _ (hsub z hz) j).1, fun z hz y hy hv => ?_⟩
  have hs := hsub z hz
  have hT : ∑ j, z.2 j = L := hiso _ (hρ.support (hθ.total _ hs)) ⟨y, hy⟩
  rw [hT] at hy
  obtain ⟨K, hK, hyK⟩ := exists_carrier (show y ∈ rays v L from hy)
  have h1 : A K =ᶠ[𝓝 z] 1 := (hA K hK).one z ⟨hs, hT, y, hyK, hv⟩
  have h0 : ∀ᶠ u in 𝓝 z, ∀ K' ∈ hf.toFinset, K' ≠ K → A K' u = 0 := by
    rw [Filter.eventually_all_finset]
    intro K' hK'
    by_cases h : K' = K
    · exact .of_forall fun u hn => absurd h hn
    · have hK'' := hf.mem_toFinset.mp hK'
      have hz0 := (hA K' hK'').zero z ⟨hs, hT, y,
        ⟨hy, fun hy' => disjoint_left.mp (hd hK'' hK h) hy' hyK⟩, hv⟩
      filter_upwards [hz0] with u hu _
      exact hu
  have hc : ∀ᶠ u : MarkedPoint m in 𝓝 z, ∀ j, χ (u.1 j) = 1 := by
    rw [Filter.eventually_all]
    intro j
    have hin : Inside v (z.1 j) := by
      rw [hv j]
      exact PeriodicRay.inside hy _
    have hcont : Tendsto (fun u : MarkedPoint m => u.1 j) (𝓝 z) (𝓝 (z.1 j)) :=
      ((continuous_apply j).comp continuous_fst).continuousAt
    exact hcont.eventually (hχ _ hin)
  have hw : w =ᶠ[𝓝 z] 0 := by
    filter_upwards [h1, h0, hc] with u g1 g0 gc
    have hsum : ∑ K' ∈ hf.toFinset, A K' u * θ u.2 = θ u.2 := by
      rw [Finset.sum_eq_single_of_mem K (hf.mem_toFinset.mpr hK) fun K' hK' hn => by
        rw [g0 K' hK' hn, zero_mul], g1]
      simp
    simp only [w, hsum, gc, Finset.prod_const_one, one_mul, sub_self, Pi.zero_apply]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hw) hz

/-- The closed tetrahedron is compact. -/
private theorem isCompact_inside (hv : AffineIndependent ℝ v) :
    IsCompact {x : Point | Inside v x} := by
  rw [show {x : Point | Inside v x} = (tetrahedron hv).closedInterior from
    Set.ext fun _ => inside_iff_mem_simplex hv]
  exact Affine.Simplex.isCompact_closedInterior _

/-- Interior points of the hull lie in the closed tetrahedron. -/
private theorem inside_of_interior (hv : AffineIndependent ℝ v) {x : Point}
    (hx : x ∈ (tetrahedronInterior v : Set Point)) : Inside v x := by
  rw [inside_iff_mem_simplex hv]
  have h : x ∈ convexHull ℝ (range v) := interior_subset hx
  rwa [← Affine.Simplex.convexHull_eq_closedInterior (tetrahedron hv)]

/-- The half-series at a time with evaluated carriers. Every row lies on exactly
one carrier. -/
private theorem halfSeries_of_evaluations (hv : AffineIndependent ℝ v)
    (B : DirichletEigenbasis (tetrahedronInterior v)) {L : ℝ} (hL : 0 < L)
    (hiso : ∃ ε : ℝ, 0 < ε ∧ ∀ T ∈ Ioo (L - ε) (L + ε), (rays v T).Nonempty → T = L)
    (hf : (carriers v L).Finite) (hd : (carriers v L).PairwiseDisjoint id)
    (hcomp : ∀ K ∈ carriers v L, IsCompact K) (forbidden : ForbiddenTrace)
    {n : ℕ} (rows : Fin n → Row) (carried : Set Path → Finset (Fin n))
    (hrow : ∀ i, ∃! K, K ∈ carriers v L ∧ i ∈ carried K)
    (heval : ∀ K ∈ carriers v L, CarrierEvaluation B L K rows (carried K)) :
    ∃ (a : ℂ) (c : Fin n → ℕ → ℂ),
      (∀ i, BorelRowExpansion L (fun _ : Fin 1 => rows i) (c i)) ∧
      HalfSeries (eigenvalueSequence v) L a (fun j => ∑ i, c i j) := by
  classical
  have hfin : Finite (carriers v L) := hf
  obtain ⟨ε₀, hε₀, hiso⟩ := hiso
  choose! a δ ε η hδ hε hη hE using heval
  choose δ' hδ' c hc hcirc using fun i => rowCircle_expansion hL (rows i)
  obtain ⟨δ₁, hδ₁, hle₁⟩ := exists_pos_le_all (f := fun K : carriers v L => δ K) fun K => hδ K K.2
  obtain ⟨δ₂, hδ₂, hle₂⟩ := exists_pos_le_all hδ'
  obtain ⟨ε₁, hε₁, hle₃⟩ := exists_pos_le_all (f := fun K : carriers v L => ε K) fun K => hε K K.2
  obtain ⟨η₁, hη₁, hle₄⟩ := exists_pos_le_all (f := fun K : carriers v L => η K) fun K => hη K K.2
  obtain ⟨η₂, hη₂, hsel⟩ := exists_selectors hL hf hd hcomp
  obtain ⟨χ, hχ⟩ := exists_circleCutoff (lt_min hδ₁ hδ₂)
  obtain ⟨φ, hφ, hφc, hφ1, _⟩ := exists_smooth_selector (isCompact_inside hv)
    (isClosed_empty (X := Point)) (disjoint_empty _)
  refine ⟨∑ K ∈ hf.toFinset, a K, c, hc, min ε₀ (min ε₁ L),
    lt_min hε₀ (lt_min hε₁ hL), fun ρ hρ => ?_⟩
  have hρ₀ : WindowCutoff ρ L ε₀ := hρ.mono (min_le_left _ _)
  have hρ₁ : WindowCutoff ρ L ε₁ := hρ.mono ((min_le_right _ _).trans (min_le_left _ _))
  have hρL : WindowCutoff ρ L L := hρ.mono ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨m, θ, hθ⟩ := exists_sampling hρL le_rfl (lt_min hη₁ hη₂)
  choose! A hA using fun K hK =>
    hsel m θ hθ.compact (fun s hs j => (hθ.gap s hs j).2.trans_le (min_le_right _ _)) K hK
  have hmono {η' : ℝ} (h : min η₁ η₂ ≤ η') : Sampling θ ρ η' :=
    ⟨hθ.smooth, hθ.compact, fun s hs j => ⟨(hθ.gap s hs j).1, (hθ.gap s hs j).2.trans_le h⟩,
      hθ.total, hθ.law⟩
  have hK' (K : Set Path) (hK : K ∈ carriers v L) : ∃ p : Polynomial ℂ, RapidDecay fun k =>
      dirichletTrace B (fun z => A K z * θ z.2) k - a K * glideProfile L k -
        p.eval (k : ℂ) * Complex.exp (Complex.I * ((k * L : ℝ) : ℂ)) -
        ∑ i ∈ carried K, rowCircle χ L (rows i) k :=
    hE K hK χ (hχ.mono ((min_le_left _ _).trans (hle₁ ⟨K, hK⟩))) ρ (hρ₁.mono (hle₃ ⟨K, hK⟩)) m θ
      (hmono ((min_le_left _ _).trans (hle₄ ⟨K, hK⟩))) (A K) (hA K hK)
  choose! p hp using hK'
  let base : MarkedPoint m → ℝ := fun z => (∏ j, φ (z.1 j)) * θ z.2
  let w : MarkedPoint m → ℝ := fun z => base z - ∑ K ∈ hf.toFinset, A K z * θ z.2
  have hprod : ContDiff ℝ ∞ (fun z : MarkedPoint m => ∏ j, φ (z.1 j)) :=
    contDiff_prod fun j _ => hφ.comp ((contDiff_apply ℝ Point j).comp contDiff_fst)
  have hbase : ContDiff ℝ ∞ base ∧ HasCompactSupport base := by
    refine ⟨hprod.mul (hθ.smooth.comp contDiff_snd), ?_⟩
    apply HasCompactSupport.intro
      ((isCompact_univ_pi fun _ : Fin (m + 1) => hφc.isCompact).prod hθ.compact.isCompact)
    intro z hz
    by_cases h2 : z.2 ∈ tsupport θ
    · have h1 : ∃ j, z.1 j ∉ tsupport φ := by
        by_contra! h
        exact hz ⟨fun j _ => h j, h2⟩
      obtain ⟨j, hj⟩ := h1
      have h0 : φ (z.1 j) = 0 := image_eq_zero_of_notMem_tsupport hj
      simp only [base]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]
    · simp only [base, image_eq_zero_of_notMem_tsupport h2, mul_zero]
  have hAw (K : Set Path) (hK : K ∈ hf.toFinset) :
      ContDiff ℝ ∞ (fun z : MarkedPoint m => A K z * θ z.2) ∧
        HasCompactSupport (fun z : MarkedPoint m => A K z * θ z.2) := by
    have h := hA K (hf.mem_toFinset.mp hK)
    exact weight_jointTest h.smooth h.compact hθ.smooth
  have hsum := fun k => cyclicTrace_sum (orthonormal_eigenModes B) (cubicGrowth_eigenFrequency B)
    hf.toFinset (fun K z => ((A K z * θ z.2 : ℝ) : ℂ)) (fun K hK => .of_real (hAw K hK)) k
  have hwT : ContDiff ℝ ∞ w ∧ HasCompactSupport w := by
    refine ⟨hbase.1.sub (ContDiff.sum fun K hK => (hAw K hK).1), ?_⟩
    apply HasCompactSupport.intro (hbase.2.isCompact.union (hsum 0).1.2.isCompact)
    intro z hz
    have h1 : base z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (Or.inl h)
    have h2 := image_eq_zero_of_notMem_tsupport fun h => hz (Or.inr h)
    have h3 : ∑ K ∈ hf.toFinset, A K z * θ z.2 = 0 := by exact_mod_cast h2
    simp only [w, h1, h3, sub_zero]
  have hrem : RapidDecay (dirichletTrace B w) := by
    obtain ⟨g1, g2⟩ := remainder_forbidden hf hd hiso hφ1 hρ₀ hθ hA
    exact forbidden v hv B m w hwT.1 hwT.2 g1 g2
  have hsplit (k : ℝ) : windowed (eigenvalueSequence v) ρ k =
      dirichletTrace B w k +
        ∑ K ∈ hf.toFinset, dirichletTrace B (fun z => A K z * θ z.2) k := by
    rw [← dirichletTrace_full B (fun x hx =>
      (hφ1 x (inside_of_interior hv hx)).self_of_nhds) hθ k]
    unfold dirichletTrace
    rw [← (hsum k).2, ← cyclicTrace_add (orthonormal_eigenModes B)
      (cubicGrowth_eigenFrequency B) (.of_real hwT) (hsum k).1]
    congr 1
    funext z
    simp only [w, base]
    push_cast
    ring
  have hrows (k : ℝ) : ∑ K ∈ hf.toFinset, ∑ i ∈ carried K, rowCircle χ L (rows i) k =
      ∑ i, rowCircle χ L (rows i) k := by
    rw [Finset.sum_comm' (t' := Finset.univ)
      (s' := fun i => hf.toFinset.filter fun K => i ∈ carried K) (by
        intro K i
        simp)]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨K, ⟨hK, hi⟩, hu⟩ := hrow i
    have he : (hf.toFinset.filter fun K => i ∈ carried K) = {K} := by
      ext K'
      simp only [Finset.mem_filter, hf.mem_toFinset, Finset.mem_singleton]
      exact ⟨fun h => hu K' h, fun h => h ▸ ⟨hK, hi⟩⟩
    rw [he, Finset.sum_singleton]
  let err : ℝ → ℂ := fun k => dirichletTrace B w k + ∑ K ∈ hf.toFinset,
    (dirichletTrace B (fun z => A K z * θ z.2) k - a K * glideProfile L k -
      (p K).eval (k : ℂ) * Complex.exp (Complex.I * ((k * L : ℝ) : ℂ)) -
      ∑ i ∈ carried K, rowCircle χ L (rows i) k)
  have herr : RapidDecay err :=
    hrem.add (.sum _ fun K hK => hp K (hf.mem_toFinset.mp hK))
  have hfun : correctedSymbol (eigenvalueSequence v) L (∑ K ∈ hf.toFinset, a K) ρ = fun k =>
      ((∑ i, Complex.exp (-(Complex.I * ((k * L : ℝ) : ℂ))) * rowCircle χ L (rows i) k) +
        (∑ K ∈ hf.toFinset, p K).eval (k : ℂ)) +
        Complex.exp (-(Complex.I * ((k * L : ℝ) : ℂ))) * err k := by
    funext k
    have he : Complex.exp (-(Complex.I * ((k * L : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((k * L : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    simp only [correctedSymbol, err]
    rw [hsplit k, ← Finset.mul_sum, ← hrows k, Polynomial.eval_finsetSum]
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]
    linear_combination (∑ K ∈ hf.toFinset, (p K).eval (k : ℂ)) * he
  have hsel' : SelectedExpansion
      (correctedSymbol (eigenvalueSequence v) L (∑ K ∈ hf.toFinset, a K) ρ)
      (fun j => ∑ i, c i j) := by
    rw [hfun]
    have h1 := selectedExpansion_sum Finset.univ (fun i _ =>
      hcirc i χ (hχ.mono ((min_le_right _ _).trans (hle₂ i))))
    have h2 := (h1.add (selectedExpansion_polynomial (∑ K ∈ hf.toFinset, p K))).add
      (herr.demodulate L).selected
    simpa only [Pi.zero_apply, add_zero] using h2
  exact hsel'

/-- The expansion of the wave trace at the first active length for every tetrahedron of the five wave types. The
hypotheses are the census of the untied strict type and of the nonzero partition type, the
geometry of the periodic rays, the forbidden trace, and the evaluation of the carriers. -/
theorem waveTracePresentations_of_inputs
    (strictUntied : CensusOf (.interior 0)) (partitionNonzero : CensusOf (.pair false))
    (isolation : PeriodIsolation) (finite : FiniteCarriers) (carriedOnce : MinimizersCarried)
    (forbidden : ForbiddenTrace) (image : ImageEvaluation)
    (regular : EvaluationOf RegularTwoMirror) (optical : EvaluationOf OpticalTwoMirror)
    (retraced : EvaluationOf RetracedPerpendicular) (planar : EvaluationOf PlanarRow)
    (altitude : EvaluationOf AltitudeRow) : WaveTracePresentations := by
  classical
  intro v l hv hl hholds hdom
  have hshape : WaveShape v := ⟨l, hl, hholds, hdom⟩
  have hcensus : CensusOf l := by
    cases l with
    | interior i =>
      fin_cases i
      · exact strictUntied
      · exact censusOf_strict_one
      · exact censusOf_strict_two
    | triangle b =>
      cases b
      · exact hl.elim
      · exact censusOf_triangle_true
    | pair b =>
      cases b
      · exact partitionNonzero
      · exact hl.elim
    | single b => exact hl.elim
  obtain ⟨L, hL, hclock, n, rows₀, hn, hrows₀⟩ := hcensus v hv hholds hdom
  obtain ⟨rows, hrows, hproper⟩ := exists_proper_census hrows₀
  obtain ⟨B⟩ := exists_dirichletEigenbasis (isBounded_tetrahedronInterior v) (interior_nonempty hv)
  have silent : ∀ t : ℝ, 0 < t → t < L → ∃ a : ℂ, HalfSeries (eigenvalueSequence v) t a 0 := by
    intro t ht htL
    have hlt : (t : WithTop ℝ) < firstActive v := by
      rw [hclock]
      exact WithTop.coe_lt_coe.mpr htL
    obtain ⟨hf, hd, hc⟩ := finite v hv hshape t ht hlt.le
    obtain ⟨a, c, _, h⟩ := halfSeries_of_evaluations hv B ht (isolation v hv hshape t ht hlt.le)
      hf hd hc forbidden (fun i : Fin 0 => i.elim0) (fun _ => ∅) (fun i => i.elim0)
      fun K hK => image v hv hshape B t ht hlt.le K hK fun S hS =>
        absurd hS (no_minimizer_before hlt S)
    refine ⟨a, ?_⟩
    simpa only [Finset.univ_eq_empty, Finset.sum_empty] using! h
  have hle : (L : WithTop ℝ) ≤ firstActive v := hclock.ge
  obtain ⟨hf, hd, hc⟩ := finite v hv hshape L hL hle
  let carried : Set Path → Finset (Fin n) := fun K =>
    Finset.univ.filter fun i => Carries v L K (rows i).contact
  have hmem (K : Set Path) (i : Fin n) : i ∈ carried K ↔ Carries v L K (rows i).contact := by
    simp [carried]
  have heval : ∀ K ∈ carriers v L,
      CarrierEvaluation B L K (fun i => (rows i).row) (carried K) := by
    intro K hK
    by_cases h : (carried K).Nonempty
    · obtain ⟨i, hi⟩ := h
      rcases row_kind (rows i).row with h | h | h | h | h
      · exact regular v hv hshape B L hL hclock n rows hrows hproper K hK _ (hmem K) ⟨i, hi, h⟩
      · exact optical v hv hshape B L hL hclock n rows hrows hproper K hK _ (hmem K) ⟨i, hi, h⟩
      · exact retraced v hv hshape B L hL hclock n rows hrows hproper K hK _ (hmem K) ⟨i, hi, h⟩
      · exact planar v hv hshape B L hL hclock n rows hrows hproper K hK _ (hmem K) ⟨i, hi, h⟩
      · exact altitude v hv hshape B L hL hclock n rows hrows hproper K hK _ (hmem K) ⟨i, hi, h⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      have hno : ∀ S, MinimizingContactSet v L S → ¬ Carries v L K S := by
        intro S hS hcar
        obtain ⟨i, _, hi⟩ := hrows.surjOn hS
        have : i ∈ carried K := (hmem K i).mpr (by
          change Carries v L K ((fun i => (rows i).contact) i)
          rw [hi]
          exact hcar)
        rw [h] at this
        exact absurd this (Finset.notMem_empty i)
      have h0 := image v hv hshape B L hL hle K hK hno
      rw [h]
      simpa only [CarrierEvaluation, Finset.sum_empty] using h0
  have hrow : ∀ i, ∃! K, K ∈ carriers v L ∧ i ∈ carried K := by
    intro i
    simp only [hmem]
    exact carriedOnce v hv hshape L hL hclock _ (hrows.mapsTo (mem_univ i))
  obtain ⟨a, c, hborel, h⟩ := halfSeries_of_evaluations hv B hL (isolation v hv hshape L hL hle)
    hf hd hc forbidden (fun i => (rows i).row) carried hrow heval
  exact ⟨{
    clock := L
    clock_pos := hL
    clock_spec := hclock
    rowCount := n
    rows := rows
    rowCount_pos := hn
    census := hrows
    silent := silent
    atFirst := ⟨a, fun j => ∑ i, c i j, h, borelRowExpansion_of_singletons _ c hborel⟩ }⟩

end HearingTetrahedra.Wave.PeriodicTrace
