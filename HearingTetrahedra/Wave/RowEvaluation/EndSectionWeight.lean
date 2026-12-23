import HearingTetrahedra.Wave.RowEvaluation.EndReadingStatements
import HearingTetrahedra.Wave.RowEvaluation.EndSectionNormalForm

/-!
# The weight of a chain realizes a tight section

A closed ray is determined among the rays of its period by its base point and its places at the
later marks. Hence a ray that nearly visits these places stays close to it. For a flat section
that is tight about the ray, the product of the base weight and of apertures at the places is a
realization of every law with concentrated later delays, and windows around the later marks
separate the rays that pass from the others.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {q : ℕ} {v : Fin 4 → Point} {L ε : ℝ} {y : Path} {a : Fin q → ℝ}

/-- The later marks lie inside the period. -/
theorem lateTime_mem {δ : ℝ} (ha : ∀ l, δ ≤ a l) (hsum : δ ≤ L - ∑ j, a j) (hδ : 0 ≤ δ)
    (l : Fin q) : δ ≤ lateTime L a l ∧ lateTime L a l ≤ L - δ := by
  have h1 : a l ≤ ∑ j ∈ Finset.Ici l, a j :=
    Finset.single_le_sum (fun j _ => hδ.trans (ha j)) (Finset.mem_Ici.mpr le_rfl)
  have h2 : ∑ j ∈ Finset.Ici l, a j ≤ ∑ j, a j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hδ.trans (ha j)
  have h3 := ha l
  unfold lateTime
  constructor <;> linarith

/-- The marks of a tuple lie inside the period. -/
theorem markTime_mem {m : ℕ} {s : Fin (m + 1) → ℝ} (h : ∀ j, 0 < s j) (hT : ∑ j, s j = L)
    (j : Fin (m + 1)) : markTime s j ∈ Icc 0 L := by
  refine ⟨Finset.sum_nonneg fun i _ => (h i).le, ?_⟩
  rw [← hT]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => (h i).le

/-- The times of the later marks are close to the places when the later delays are. -/
theorem markTime_near {δ : ℝ} (hδ : 0 ≤ δ) {s : Fin (q + 2) → ℝ} (hT : ∑ j, s j = L)
    (h : ∀ l : Fin q, |s l.succ.succ - a l| ≤ δ) (l : Fin q) :
    |markTime s l.succ.succ - lateTime L a l| ≤ q * δ := by
  rw [markTime_eq_sub, hT, lateTime, sub_sub_sub_cancel_left, abs_sub_comm,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.Ici l, |s j.succ.succ - a j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.Ici l, δ := Finset.sum_le_sum fun j _ => h j
    _ = (Finset.Ici l).card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ q * δ := by
      refine mul_le_mul_of_nonneg_right ?_ hδ
      have := Finset.card_le_univ (Finset.Ici l)
      rw [Fintype.card_fin] at this
      exact_mod_cast this

/-- **Rays that nearly visit the places.** If the ray `y` is determined by its base point and its
places at the later marks, then a ray that nearly visits these places stays close to `y`. -/
theorem exists_stay_radius (hcomp : IsCompact (rays v L))
    (hplace : ∀ y' ∈ rays v L, y' 0 = y 0 →
      (∀ l, y' (lateTime L a l) = y (lateTime L a l)) → y' = y) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ R : ℝ, 0 < R ∧ ∀ y' ∈ rays v L, ∀ t : Fin q → ℝ, (∀ l, |t l - lateTime L a l| ≤ R) →
      dist (y' 0) (y 0) ≤ R → (∀ l, dist (y' (t l)) (y (lateTime L a l)) ≤ R) →
        ∀ u ∈ Icc 0 L, dist (y' u) (y u) ≤ r₀ := by
  let S : Set (Path × ℝ) := (rays v L ×ˢ Icc 0 L) ∩ {p | r₀ ≤ dist (p.1 p.2) (y p.2)}
  have hS : IsCompact S := by
    refine (hcomp.prod isCompact_Icc).inter_right (isClosed_le continuous_const ?_)
    exact continuous_eval.dist (y.continuous.comp continuous_snd)
  obtain ⟨R, hR, h⟩ := exists_exclusion_radius (hS.image continuous_fst) (y := y)
    (τ := lateTime L a) (by
      rintro _ ⟨p, hp, rfl⟩ h0 h1
      have h2 := hplace p.1 hp.1.1 h0 h1
      have h3 : r₀ ≤ dist (p.1 p.2) (y p.2) := hp.2
      rw [h2, dist_self] at h3
      linarith)
  refine ⟨R, hR, fun y' hy' t ht h0 h1 u hu => ?_⟩
  by_contra hn
  exact h y' ⟨(y', u), ⟨⟨hy', hu⟩, (not_le.mp hn).le⟩, rfl⟩ t ht h0 h1

/-- Near the first two marks of a passing ray the base weight is the weight in flat coordinates. -/
theorem FlatSection.base_eq {η : ℝ} {X : RaySection v L} {P : SectionProfile}
    (h : FlatSection v L η X P) {y' : Path} (hy : y' ∈ X.passing) {s : ℝ} (hs : s ∈ Icc 0 η) :
    X.base =ᶠ[𝓝 (y' 0, y' s)] P.weight := h.germ y' hy s hs

/-- The weight in flat coordinates is smooth. -/
theorem FlatSection.contDiff_weight {η : ℝ} {X : RaySection v L} {P : SectionProfile}
    (h : FlatSection v L η X P) : ContDiff ℝ ∞ P.weight := by
  have h1 : ContDiff ℝ ∞ P.along := (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  have h2 : ContDiff ℝ ∞ P.across := (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  exact (h.smooth_profile.comp (h2.comp contDiff_fst)).mul
    ((h.smooth_step.comp (h1.comp contDiff_snd)).sub (h.smooth_step.comp (h1.comp contDiff_fst)))

/-- Windows about the later marks separate the rays that pass a tight section from the others. -/
theorem TightSection.separates {X : RaySection v L} {P : SectionProfile} {η η₀ r₀ r₁ R d σ : ℝ}
    (h : TightSection X P y η₀ r₀ r₁) (flat : FlatSection v L η₀ X P) (hη : η ≤ η₀)
    (stay : ∀ y' ∈ rays v L, ∀ t : Fin q → ℝ, (∀ l, |t l - lateTime L a l| ≤ R) →
      dist (y' 0) (y 0) ≤ R → (∀ l, dist (y' (t l)) (y (lateTime L a l)) ≤ R) →
        ∀ u ∈ Icc 0 L, dist (y' u) (y u) ≤ r₀)
    (hmod : ∀ j t, |t - placeTime L a j| ≤ σ → dist (y t) (y (placeTime L a j)) ≤ r₁)
    (hr₁ : 0 < r₁) (hr : 2 * r₁ ≤ R) (hdσ : 3 * d ≤ σ) (hdR : 3 * d ≤ R)
    (htime : ∀ l, 3 * d ≤ lateTime L a l ∧ lateTime L a l ≤ L - 3 * d) (hL : 0 ≤ L) :
    X.Separates (fun l => {t | |t - lateTime L a l| ≤ 3 * d}) η := by
  intro y' hy' y'' hy'' s hs h0 h1 hV hb
  have hs' : s ∈ Icc 0 η₀ := ⟨hs.1, hs.2.trans hη⟩
  have hw : (y' 0, y' s) ∈ tsupport P.weight := by
    by_contra hn
    exact notMem_tsupport_iff_eventuallyEq.mpr ((flat.base_eq hy' hs').trans
      (notMem_tsupport_iff_eventuallyEq.mp hn)) hb
  have hnear := h.near y' hy' s hs' hw
  choose t ht he using hV
  have ht' (l) : |t l - lateTime L a l| ≤ 3 * d := ht l
  have hall := stay y'' (X.other_subset hy'') t (fun l => (ht' l).trans hdR) (by
      rw [← h0]
      exact (hnear 0 ⟨le_rfl, hL⟩).trans (by linarith)) fun l => by
    rw [← he l]
    have h2 := abs_le.mp (ht' l)
    have h3 := hnear (t l) ⟨by linarith [(htime l).1], by linarith [(htime l).2]⟩
    have h4 := hmod l.succ.succ (t l) ((ht' l).trans hdσ)
    calc
      _ ≤ dist (y' (t l)) (y (t l)) + dist (y (t l)) (y (lateTime L a l)) := dist_triangle _ _ _
      _ ≤ r₁ + r₁ := add_le_add h3 h4
      _ ≤ R := by linarith
  refine h.full y'' hy'' hall s hs' ?_
  rwa [← h0, ← h1]

/-- The positions part of the weight of a chain: the weight of the section at the first two marks
and the apertures at all marks. -/
def placeWeight (P : SectionProfile) (c : Fin (q + 2) → Point → ℝ) (x : Fin (q + 2) → Point) : ℝ :=
  P.weight (x 0, x 1) * ∏ j, c j (x j)

/-- **The weight of a chain realizes a tight section.** The apertures are supported near the
places and are equal to one closer to them. -/
theorem TightSection.realizes {X : RaySection v L} {P : SectionProfile} {η η₀ r₀ r₁ R δ σ : ℝ}
    (h : TightSection X P y η₀ r₀ r₁) (flat : FlatSection v L η₀ X P) (hη : η ≤ η₀)
    (stay : ∀ y' ∈ rays v L, ∀ t : Fin q → ℝ, (∀ l, |t l - lateTime L a l| ≤ R) →
      dist (y' 0) (y 0) ≤ R → (∀ l, dist (y' (t l)) (y (lateTime L a l)) ≤ R) →
        ∀ u ∈ Icc 0 L, dist (y' u) (y u) ≤ r₀)
    (hmod : ∀ j t, |t - placeTime L a j| ≤ σ → dist (y t) (y (placeTime L a j)) ≤ r₁)
    (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hδσ : q * δ ≤ σ) (hδR : q * δ ≤ R) (hησ : η ≤ σ)
    {c : Fin (q + 2) → Point → ℝ} (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hcs : ∀ j, tsupport (c j) ⊆ Metric.ball (y (placeTime L a j)) R)
    (hc1 : ∀ j x, dist x (y (placeTime L a j)) ≤ 2 * r₁ → c j =ᶠ[𝓝 x] 1)
    {g : ℝ × ℝ → ℝ} {κ : Fin q → ℝ → ℝ} (hΦ : ContDiff ℝ ∞ (productLaw g κ))
    (hΦc : HasCompactSupport (productLaw g κ)) {D : Set (ℝ × ℝ)} (hD : Admissible L η ε D)
    {r : ℕ} {V : Fin r → Set ℝ} (hclear : Clear V D (tsupport (productLaw g κ)))
    (hs : ∀ s ∈ tsupport (productLaw g κ), ∀ l : Fin q, |s l.succ.succ - a l| ≤ δ) :
    X.Realizes ε (productLaw g κ) fun z => productLaw g κ z.2 * placeWeight P c z.1 := by
  have hPw := flat.contDiff_weight
  have hfst : ContDiff ℝ ∞ fun x : Fin (q + 2) → Point => (x 0, x 1) :=
    (contDiff_apply ℝ Point 0).prodMk (contDiff_apply ℝ Point 1)
  have hC : ContDiff ℝ ∞ (placeWeight P c) := (hPw.comp hfst).mul
    (contDiff_prod fun j _ => (hc j).comp (contDiff_apply ℝ Point j))
  have hCt : tsupport (placeWeight P c) ⊆ univ.pi fun j => tsupport (c j) := by
    refine closure_minimal (fun x hx j _ => subset_tsupport _ fun h0 => hx ?_)
      (isClosed_set_pi fun j _ => isClosed_tsupport _)
    rw [placeWeight, Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]
  have hcc (j) : IsCompact (tsupport (c j)) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      (Metric.isBounded_ball.subset (hcs j))
  have hCc : HasCompactSupport (placeWeight P c) :=
    (isCompact_univ_pi hcc).of_isClosed_subset (isClosed_tsupport _) hCt
  have hzero {z : MarkedPoint (q + 1)} (hn : (z.1 0, z.1 1) ∉ tsupport P.weight) :
      placeWeight P c =ᶠ[𝓝 z.1] 0 := by
    filter_upwards [hfst.continuous.continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hn)] with x hx
    rw [placeWeight, hx, Pi.zero_apply, zero_mul, Pi.zero_apply]
  have hmark0 (z : MarkedPoint (q + 1)) : markTime z.2 0 = 0 :=
    Finset.sum_eq_zero fun i hi => absurd (Finset.mem_Iio.mp hi) (Fin.not_lt_zero i)
  refine realizes_of_weight X hD hΦ hΦc hclear hC hCc ?_ ?_
  · intro z y' hy' hvis hz hT
    obtain ⟨hpos, hzD, _⟩ := hclear _ hz
    have hη' : z.2 0 ≤ η := (hD _ hzD).1
    have hs0 : z.2 0 ∈ Icc 0 η₀ := ⟨(hpos 0).le, hη'.trans hη⟩
    have h0 : z.1 0 = y' 0 := by rw [hvis 0, hmark0]
    have h1 : z.1 1 = y' (z.2 0) := by rw [hvis 1, markTime_one]
    have hbase := flat.base_eq hy' hs0
    rw [← h0, ← h1] at hbase
    have hbase' := (hfst.continuous.continuousAt (x := z.1)).eventually hbase
    by_cases hw : (z.1 0, z.1 1) ∈ tsupport P.weight
    · rw [h0, h1] at hw
      have hnear := h.near y' hy' _ hs0 hw
      have htime (j : Fin (q + 2)) : |markTime z.2 j - placeTime L a j| ≤ σ := by
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) j
        · rw [hmark0]
          change |(0 : ℝ) - 0| ≤ σ
          simpa using hσ
        · change |markTime z.2 1 - 0| ≤ σ
          rw [markTime_one, sub_zero, abs_of_pos (hpos 0)]
          exact hη'.trans hησ
        · exact (markTime_near hδ hT (hs _ hz) l).trans hδσ
      have hj (j : Fin (q + 2)) : c j =ᶠ[𝓝 (z.1 j)] 1 := by
        refine hc1 j _ ?_
        rw [hvis j]
        refine (dist_triangle _ (y (markTime z.2 j)) _).trans ?_
        rw [two_mul]
        exact add_le_add (hnear _ (markTime_mem hpos hT j)) (hmod j _ (htime j))
      have hall : ∀ᶠ x : Fin (q + 2) → Point in 𝓝 z.1, ∀ j, c j (x j) = 1 :=
        Filter.eventually_all.mpr fun j => (continuous_apply j).continuousAt.eventually (hj j)
      filter_upwards [hall, hbase'] with x hx hx'
      rw [placeWeight, Finset.prod_eq_one fun j _ => hx j, mul_one, hx']
    · filter_upwards [hzero hw, hbase', hfst.continuous.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hw)] with x hx hx' hx''
      rw [hx, hx', hx'']
      rfl
  · intro z y' hy' hvis hz hT
    obtain ⟨hpos, hzD, _⟩ := hclear _ hz
    have hs0 : z.2 0 ∈ Icc 0 η₀ := ⟨(hpos 0).le, (hD _ hzD).1.trans hη⟩
    by_cases hmem : z.1 ∈ tsupport (placeWeight P c)
    · have h1 (j) := (Metric.mem_ball.mp (hcs j (hCt hmem j (mem_univ j)))).le
      have hall := stay y' (X.other_subset hy') (fun l => markTime z.2 l.succ.succ)
        (fun l => (markTime_near hδ hT (hs _ hz) l).trans hδR) (by
          have h2 := h1 0
          rwa [hvis 0, hmark0] at h2) fun l => by
          have h2 := h1 l.succ.succ
          rwa [hvis] at h2
      refine hzero ?_
      have h2 := h.full y' hy' hall _ hs0
      rwa [hvis 0, hvis 1, hmark0, markTime_one]
    · exact notMem_tsupport_iff_eventuallyEq.mp hmem

end HearingTetrahedra.Wave.RowEvaluation
