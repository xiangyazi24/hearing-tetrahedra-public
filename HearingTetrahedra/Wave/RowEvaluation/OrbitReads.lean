import HearingTetrahedra.Wave.RowEvaluation.RetracedEvaluation
import HearingTetrahedra.Wave.RowEvaluation.SectionLinkPiece
import HearingTetrahedra.Wave.RowEvaluation.SectionLinkTrace

/-!
# Carriers with finitely many closed rays

A carrier is covered by finitely many directed closed rays. The normal form reduces its trace to
one chain for every directed ray. If the chain of every ray has a known trace, then the trace of
the carrier is the sum, up to rapid decay.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Rigidity HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {r : ℕ}

/-- The places of the marks of a chain on a directed closed ray. The first and the last mark lie at
the base point, and the marks between lie at the times fixed by the later delays. -/
def orbitMarks (O : DirectedOrbit v L) (a : Fin (r + 1) → ℝ) (j : Fin (r + 3)) : Point :=
  O.path (placeTime L a (j + 1))

/-- The places of the marks: the first mark, the marks between, and the last mark. -/
theorem orbitMarks_facts (O : DirectedOrbit v L) (a : Fin (r + 1) → ℝ) :
    orbitMarks O a 0 = O.path 0 ∧
      (∀ j : Fin (r + 1), orbitMarks O a j.castSucc.succ = O.path (lateTime L a j)) ∧
        orbitMarks O a (Fin.last (r + 2)) = O.path 0 := by
  obtain ⟨h1, h2⟩ := next_mark (r := r)
  refine ⟨?_, fun j => ?_, ?_⟩
  · rw [orbitMarks, zero_add]
    rfl
  · rw [orbitMarks, h2]
    rfl
  · rw [orbitMarks, h1]
    rfl

/-- The weight of the orbit is the weight of the chain with the marks moved by one. -/
theorem orbitWeight_link (O : DirectedOrbit v L) (f : ℝ → ℝ) (c : Fin (r + 3) → Point → ℝ)
    (g : ℝ × ℝ → ℝ) (κ : Fin (r + 1) → ℝ → ℝ) (z : MarkedPoint (r + 2)) :
    orbitWeight O f (fun j => c (j - 1)) g κ z =
      linkWeight (O.path 0) O.dir c κ g f (fun j => z.1 (j + 1), fun j => z.2 (j + 1)) := by
  obtain ⟨h1, h2⟩ := next_mark (r := r)
  have h3 : ∑ j : Fin (r + 3), z.2 (j + 1) = ∑ j, z.2 j :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (r + 3))) z.2
  have h4 : ∏ j : Fin (r + 3), c (j - 1) (z.1 j) = ∏ j, c j (z.1 (j + 1)) := by
    rw [← Equiv.prod_comp (Equiv.addRight (1 : Fin (r + 3)))]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [orbitWeight, productLaw, linkWeight, h4]
  simp only [h1, h2, h3, zero_add, DirectedOrbit.coord]

/-- The traces of the two weights agree. -/
theorem dirichletTrace_orbitWeight_link (B : DirichletEigenbasis (tetrahedronInterior v))
    (O : DirectedOrbit v L) (f : ℝ → ℝ) (c : Fin (r + 3) → Point → ℝ) (g : ℝ × ℝ → ℝ)
    (κ : Fin (r + 1) → ℝ → ℝ) (k : ℝ) :
    dirichletTrace B (orbitWeight O f (fun j => c (j - 1)) g κ) k =
      dirichletTrace B (linkWeight (O.path 0) O.dir c κ g f) k := by
  have h1 := cyclicTrace_rotate (f := eigenModes B) (freq := eigenFrequency B)
    (1 : Fin (r + 3)) (fun z => ((linkWeight (O.path 0) O.dir c κ g f z : ℝ) : ℂ)) k
  rw [dirichletTrace, dirichletTrace, ← h1]
  congr 1
  funext z
  rw [orbitWeight_link O]
  rfl

/-- The statement for the Dirichlet trace near one directed closed ray. -/
def OrbitRead (B : DirichletEigenbasis (tetrahedronInterior v)) (O : DirectedOrbit v L)
    (a : Fin (r + 1) → ℝ) (target : (ℝ → ℝ) → ℝ → ℂ) : Prop :=
  LinkRead (orbitMarks O a) O.dir a L
    (fun c κ g f => dirichletTrace B (linkWeight (O.path 0) O.dir c κ g f)) target

/-- The statement for a chain is transferred to a quantity that agrees with a constant multiple of
it up to rapid decay for small symmetric apertures and concentrated laws. A ray in a mirror gives
the constant `1 / 2`. -/
theorem LinkRead.transfer_mul {x : Fin (r + 3) → Point} {d : Point} {a : Fin (r + 1) → ℝ}
    {T T' : (Fin (r + 3) → Point → ℝ) → (Fin (r + 1) → ℝ → ℝ) → (ℝ × ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℂ}
    {target : (ℝ → ℝ) → ℝ → ℂ} (h : LinkRead x d a L T target) (b : ℂ)
    (hT : ∃ R' : ℝ, 0 < R' ∧ ∃ t : ℝ, 0 < t ∧ ∀ c : Fin (r + 3) → Point → ℝ,
      (∀ j, IsAperture (c j) (x j) R') → (∀ j, j = 0 → IsAxial (c j) (x j) d) →
        (∀ j, j ≠ 0 → ∀ w, IsAxial (c j) (x j) w) → ∀ (f : ℝ → ℝ) (r₁ : ℝ), StepFunction r₁ f →
          ∀ δ ε η, δ ≤ t → ε ≤ t → η ≤ t → ∀ κ ρ g, DelayLaws a L δ ε η κ ρ g →
            RapidDecay fun k => T' c κ g f k - b * T c κ g f k) :
    LinkRead x d a L T' fun χ k => b * target χ k := by
  obtain ⟨δ₀, hδ₀, R₀, hR₀, h⟩ := h
  obtain ⟨R', hR', t, ht, hT⟩ := hT
  refine ⟨δ₀, hδ₀, min R₀ R', lt_min hR₀ hR', fun R hR hRR => ?_⟩
  obtain ⟨c, hc, h1, h2, r₀, hr₀, h⟩ := h R hR (hRR.trans (min_le_left _ _))
  refine ⟨c, hc, h1, h2, r₀, hr₀, fun r₁ hr₁ hr₁' f hf => ?_⟩
  obtain ⟨t', ht', h⟩ := h r₁ hr₁ hr₁' f hf
  refine ⟨min t t', lt_min ht ht', fun δ ε η hδ hε hη κ ρ g hl χ hχ => ?_⟩
  have h3 := hT c (fun j => (hc j).mono (hRR.trans (min_le_right _ _))) h1 h2 f r₁ hf δ ε η
    (hδ.trans (min_le_left _ _)) (hε.trans (min_le_left _ _)) (hη.trans (min_le_left _ _)) κ ρ g hl
  have h4 := h δ ε η (hδ.trans (min_le_right _ _)) (hε.trans (min_le_right _ _))
    (hη.trans (min_le_right _ _)) κ ρ g hl χ hχ
  refine (congrArg RapidDecay (funext fun k => ?_)).mpr (h3.add (rapidDecay_const_mul b h4))
  ring

/-- The statement for a chain is transferred to a quantity that agrees with it up to rapid decay
for small apertures and concentrated laws. -/
theorem LinkRead.transfer {x : Fin (r + 3) → Point} {d : Point} {a : Fin (r + 1) → ℝ}
    {T T' : (Fin (r + 3) → Point → ℝ) → (Fin (r + 1) → ℝ → ℝ) → (ℝ × ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℂ}
    {target : (ℝ → ℝ) → ℝ → ℂ} (h : LinkRead x d a L T target)
    (hT : ∃ R' : ℝ, 0 < R' ∧ ∃ t : ℝ, 0 < t ∧ ∀ c : Fin (r + 3) → Point → ℝ,
      (∀ j, IsAperture (c j) (x j) R') → ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ∀ δ ε η,
        δ ≤ t → ε ≤ t → η ≤ t → ∀ κ ρ g, DelayLaws a L δ ε η κ ρ g →
          RapidDecay fun k => T' c κ g f k - T c κ g f k) : LinkRead x d a L T' target := by
  obtain ⟨R', hR', t, ht, hT⟩ := hT
  have h1 := h.transfer_mul (T' := T') 1 ⟨R', hR', t, ht, fun c hc _ _ f _ hf δ ε η hδ hε hη κ ρ g
    hl => by simpa only [one_mul] using hT c hc f hf.smooth δ ε η hδ hε hη κ ρ g hl⟩
  simpa only [one_mul] using h1

/-- The models of all gaps of a chain: the model of the first gap, the later models, and a free
last gap. -/
def linkModels (W₀ : WaveModel) (W : Fin (r + 1) → WaveModel) : Fin (r + 3) → WaveModel :=
  Fin.cons W₀ (Fin.snoc (α := fun _ => WaveModel) W .free)

/-- The placements of all gaps of a chain. -/
def linkPlaces (e₀ : Point ≃ᵃⁱ[ℝ] Point) (e : Fin (r + 1) → Point ≃ᵃⁱ[ℝ] Point) :
    Fin (r + 3) → Point ≃ᵃⁱ[ℝ] Point :=
  Fin.cons e₀ (Fin.snoc (α := fun _ => Point ≃ᵃⁱ[ℝ] Point) e (AffineIsometryEquiv.refl ℝ Point))

/-- **The Dirichlet trace near one closed ray.** The first gap is a gap of a local model `W₀`, and
every gap has its local model in the tetrahedron. -/
theorem SectionLink.Fits.orbitRead {D : SectionLink r} {target : (ℝ → ℝ) → ℝ → ℂ}
    (h : D.Fits L target) (hv : AffineIndependent ℝ v) (comparison : LocalComparison)
    (regular : ModelsRegular) {W₀ : WaveModel} (hW₀ : W₀.Valid) {e₀ : Point ≃ᵃⁱ[ℝ] Point}
    (hfirst : D.first = W₀.modes e₀) (hm : HasLinkModels v D.markCenter
      (linkDelay D.firstDelay D.delay) (linkModels W₀ D.model) (linkPlaces e₀ D.place))
    {O : DirectedOrbit v L} (hbase : O.path 0 = D.base) (hdir : O.dir = D.frame 0)
    (hy : ∀ l, D.center l.castSucc = O.path (lateTime L D.delay l))
    (B : DirichletEigenbasis (tetrahedronInterior v)) : OrbitRead B O D.delay target := by
  obtain ⟨m0, m1, m2⟩ := orbitMarks_facts O D.delay
  have hmarks : orbitMarks O D.delay = D.markCenter := by
    funext j
    refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
    · exact m0.trans hbase
    · rw [Fin.succ_last, m2, hbase, ← h.returns]
      rfl
    · rw [m1, ← hy]
      rfl
  have hvalid (j) : (linkModels W₀ D.model j).Valid := by
    refine Fin.cases hW₀ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
    · simp only [linkModels, Fin.cons_succ, Fin.snoc_last]
      trivial
    · simp only [linkModels, Fin.cons_succ, Fin.snoc_castSucc]
      have h1 := h.byImages j
      cases hj : D.model j with
      | free => trivial
      | image n => trivial
      | wedge β => rw [hj] at h1; exact h1.elim
      | edgeProduct β => rw [hj] at h1; exact h1.elim
  have hmodes : (fun j => (linkModels W₀ D.model j).modes (linkPlaces e₀ D.place j)) =
      D.modes := by
    funext j
    refine Fin.cases hfirst.symm (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
    · simp only [linkModels, linkPlaces, SectionLink.modes, Fin.cons_succ, Fin.snoc_last]
    · simp only [linkModels, linkPlaces, SectionLink.modes, Fin.cons_succ, Fin.snoc_castSucc]
  rw [OrbitRead, hmarks, hbase, hdir]
  refine (h.linkRead regular).transfer ?_
  obtain ⟨R', hR', t, ht, h1⟩ := exists_link_piece h.first_pos h.delay_pos h.total hv comparison
    regular hvalid hm D.base (D.frame 0)
  rw [hmodes] at h1
  exact ⟨R', hR', t, ht, fun c hc f hf δ ε η hδ hε hη κ ρ g hl =>
    h1 c hc f hf δ ε η hδ hε hη κ ρ g hl B⟩

/-- **The trace of a carrier with finitely many closed rays** is the sum of the prescribed functions
of its directed closed rays, up to rapid decay. -/
theorem carrier_of_reads {ι : Type*} [Fintype ι] {K : Set Path} {O : ι → DirectedOrbit v L}
    (cover : OrbitCover K O) (forbidden : ForbiddenTrace) (hv : AffineIndependent ℝ v)
    (B : DirichletEigenbasis (tetrahedronInterior v)) (hL : 0 < L)
    (hiso : ∃ ε : ℝ, 0 < ε ∧ IsolatedPeriod v L ε) {q : ι → ℕ} {a : ∀ i, Fin (q i + 1) → ℝ}
    (ha : ∀ i l, 0 < a i l) (hsum : ∀ i, ∑ l, a i l < L)
    (hplace : ∀ i, ∀ y ∈ rays v L, y 0 = (O i).path 0 →
      (∀ l, y (lateTime L (a i) l) = (O i).path (lateTime L (a i) l)) → y = (O i).path)
    {target : ι → (ℝ → ℝ) → ℝ → ℂ} (hread : ∀ i, OrbitRead B (O i) (a i) (target i)) :
    ∃ δ ε η : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < η ∧ ∀ χ : ℝ → ℝ, CircleCutoff χ δ →
      ∀ ρ : ℝ → ℝ, WindowCutoff ρ L ε → ∀ (m : ℕ) (θ : (Fin (m + 1) → ℝ) → ℝ), Sampling θ ρ η →
        ∀ A : MarkedPoint m → ℝ, Selects v L K θ A → RapidDecay fun k =>
          dirichletTrace B (fun z => A z * θ z.2) k - ∑ i, target i χ k := by
  obtain ⟨R, hR, normal⟩ := orbit_normal_form cover forbidden hv B hL hiso (q := fun i => q i + 1)
    (a := a) ha hsum hplace
  choose δ₀ hδ₀ R₀ hR₀ read using hread
  choose c hc _ _ r₀ hr₀ read using fun i =>
    read i (min R (R₀ i)) (lt_min hR (hR₀ i)) (min_le_right _ _)
  have hcenter (i) (j : Fin (q i + 3)) :
      orbitMarks (O i) (a i) (j - 1) = (O i).path (placeTime L (a i) j) := by
    rw [orbitMarks, sub_add_cancel]
  have hnear (i) (j : Fin (q i + 3)) : ∃ s : ℝ, 0 < s ∧ ∀ u, |u| ≤ s →
      c i (j - 1) =ᶠ[𝓝 ((O i).path (placeTime L (a i) j + u))] 1 := by
    have h1 : {z | c i (j - 1) =ᶠ[𝓝 z] 1} ∈ 𝓝 ((O i).path (placeTime L (a i) j + 0)) := by
      rw [add_zero, ← hcenter]
      exact eventually_eventually_nhds.mpr (hc i (j - 1)).2.2.2
    have h2 : ContinuousAt (fun u => (O i).path (placeTime L (a i) j + u)) 0 := by fun_prop
    obtain ⟨s, hs, h3⟩ := Metric.eventually_nhds_iff.mp (h2.eventually h1)
    refine ⟨s / 2, half_pos hs, fun u hu => h3 ?_⟩
    rw [Real.dist_eq, sub_zero]
    linarith
  choose s hs hnear using hnear
  choose s' hs' hle' using fun i => exists_pos_le_all (hs i)
  obtain ⟨s₀, hs₀, hle⟩ := exists_pos_le_all hs'
  obtain ⟨r', hr', hler⟩ := exists_pos_le_all hr₀
  let r₁ := min (min R r' / 2) s₀
  have hr₁ : 0 < r₁ := lt_min (half_pos (lt_min hR hr')) hs₀
  have hr₁' : r₁ < min R r' := (min_le_left _ _).trans_lt (half_lt_self (lt_min hR hr'))
  obtain ⟨f, hf⟩ := exists_step hr₁
  choose t ht read using fun i =>
    read i r₁ hr₁ ((hr₁'.trans_le (min_le_right _ _)).trans_le (hler i)) f hf
  obtain ⟨t', ht', hlet⟩ := exists_pos_le_all ht
  obtain ⟨δ, hδ, normal⟩ := normal r₁ hr₁ (hr₁'.trans_le (min_le_left _ _)) f hf
    (fun i j => c i (j - 1)) (fun i j => (hc i (j - 1)).1) (fun i j => by
      rw [← hcenter]
      exact (hc i (j - 1)).2.2.1.trans (Metric.ball_subset_ball (min_le_left _ _)))
    (fun i j u hu => hnear i j u
      (((hu.trans (min_le_right _ _)).trans (hle i)).trans (hle' i j)))
  have hδ' : 0 < min δ t' := lt_min hδ ht'
  choose κ k1 k2 k3 using fun i l => exists_law (a i l) hδ'
  obtain ⟨ε₀, hε₀, η₀, hη₀, normal⟩ := normal κ k1
    (fun i l => (k2 i l).trans (Metric.closedBall_subset_closedBall (min_le_left _ _))) k3
  obtain ⟨δ₁, hδ₁, hleδ⟩ := exists_pos_le_all hδ₀
  refine ⟨δ₁, min ε₀ t', min η₀ t', hδ₁, lt_min hε₀ ht', lt_min hη₀ ht',
    fun χ hχ ρ hρ m θ hθ A hA => ?_⟩
  obtain ⟨g, hg, hdecay⟩ := normal _ (lt_min hε₀ ht') (min_le_left _ _) _ (lt_min hη₀ ht')
    (min_le_left _ _) ρ hρ m θ hθ A hA
  have h1 (i : ι) := by
    obtain ⟨g1, g2, g3, g4⟩ := hg i
    exact read i (min δ t') (min ε₀ t') (min η₀ t') ((min_le_right _ _).trans (hlet i))
      ((min_le_right _ _).trans (hlet i)) ((min_le_right _ _).trans (hlet i)) (κ i) ρ (g i)
        ⟨k1 i, k2 i, k3 i, hρ, g1, g2, g3, g4⟩ χ (hχ.mono (hleδ i))
  have h2 := hdecay.add (RapidDecay.sum Finset.univ fun i _ => h1 i)
  refine (congrArg RapidDecay (funext fun k => ?_)).mpr h2
  simp only [dirichletTrace_orbitWeight_link, Finset.sum_sub_distrib]
  ring

end HearingTetrahedra.Wave.RowEvaluation
