import HearingTetrahedra.Wave.ImageEvaluation.DirectedOrbit

/-!
# The normal form for finitely many directed orbits

The trace of a carrier that consists of the shifts of finitely many directed orbits agrees up to
rapid decay with a sum of traces, one for every orbit, with marks in prescribed small balls
around chosen places of the orbit. The first gap passes the base point. The delays after the
marks from the third on have prescribed laws, and the second delay is free.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Dirichlet HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m q : ℕ} {v : Fin 4 → Point} {L : ℝ}

/-- The time of the place `l` when the later delays are `a` and the total delay is `L`. -/
def lateTime (L : ℝ) (a : Fin q → ℝ) (l : Fin q) : ℝ := L - ∑ j ∈ Finset.Ici l, a j

/-- The times of all places: the first two marks are near the base point. -/
def placeTime (L : ℝ) (a : Fin q → ℝ) : Fin (q + 2) → ℝ :=
  Fin.cons 0 (Fin.cons 0 (lateTime L a))

/-- The weight of one directed orbit in the normal form. -/
def orbitWeight (O : DirectedOrbit v L) (f : ℝ → ℝ) (c : Fin (q + 2) → Point → ℝ)
    (g : ℝ × ℝ → ℝ) (κ : Fin q → ℝ → ℝ) (z : MarkedPoint (q + 1)) : ℝ :=
  productLaw g κ z.2 * (f (O.coord (z.1 1)) - f (O.coord (z.1 0))) * ∏ j, c j (z.1 j)

/-- A compact set of paths, none of which agrees with a given path at given times, contains no path
that nearly agrees with it near these times. -/
theorem exists_exclusion_radius {N : Set Path} (hN : IsCompact N) {y : Path} {τ : Fin q → ℝ}
    (h : ∀ y' ∈ N, y' 0 = y 0 → ¬ ∀ l, y' (τ l) = y (τ l)) :
    ∃ R : ℝ, 0 < R ∧ ∀ y' ∈ N, ∀ t : Fin q → ℝ, (∀ l, |t l - τ l| ≤ R) → dist (y' 0) (y 0) ≤ R →
      (∀ l, dist (y' (t l)) (y (τ l)) ≤ R) → False := by
  let C : Set (Path × (Fin q → ℝ)) := N ×ˢ univ.pi fun l => Icc (τ l - 1) (τ l + 1)
  have hC : IsCompact C := hN.prod (isCompact_univ_pi fun l => isCompact_Icc)
  let F : Path × (Fin q → ℝ) → ℝ := fun p => dist (p.1 0) (y 0) +
    ∑ l, (|p.2 l - τ l| + dist (p.1 (p.2 l)) (y (τ l)))
  have hev (l : Fin q) : Continuous fun p : Path × (Fin q → ℝ) => p.1 (p.2 l) :=
    continuous_eval.comp (continuous_fst.prodMk ((continuous_apply l).comp continuous_snd))
  have hev0 : Continuous fun p : Path × (Fin q → ℝ) => p.1 0 :=
    continuous_eval.comp (continuous_fst.prodMk continuous_const)
  have hF : Continuous F := (hev0.dist continuous_const).add
    (continuous_finsetSum _ fun l _ =>
      (((continuous_apply l).comp continuous_snd).sub continuous_const).abs.add
        ((hev l).dist continuous_const))
  have hpos : ∀ p ∈ C, 0 < F p := by
    rintro ⟨y', t⟩ ⟨hy', _⟩
    have h0 : ∀ l ∈ Finset.univ, 0 ≤ |t l - τ l| + dist (y' (t l)) (y (τ l)) :=
      fun l _ => add_nonneg (abs_nonneg _) dist_nonneg
    refine lt_of_le_of_ne (add_nonneg dist_nonneg (Finset.sum_nonneg h0)) fun he => ?_
    have h1 := (add_eq_zero_iff_of_nonneg dist_nonneg (Finset.sum_nonneg h0)).mp he.symm
    refine h y' hy' (dist_eq_zero.mp h1.1) fun l => ?_
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg h0).mp h1.2 l (Finset.mem_univ l)
    have h3 := (add_eq_zero_iff_of_nonneg (abs_nonneg _) dist_nonneg).mp h2
    have h4 : t l = τ l := sub_eq_zero.mp (abs_eq_zero.mp h3.1)
    have h5 := dist_eq_zero.mp h3.2
    rwa [h4] at h5
  obtain ⟨μ, hμ, hle⟩ := hC.exists_forall_le' hF.continuousOn hpos
  have hq : (0 : ℝ) < 2 * (1 + 2 * q) := by positivity
  refine ⟨min 1 (μ / (2 * (1 + 2 * q))), lt_min one_pos (by positivity),
    fun y' hy' t ht h0 h1 => ?_⟩
  let R := min 1 (μ / (2 * (1 + 2 * q)))
  have hR : R * (2 * (1 + 2 * q)) ≤ μ := (le_div_iff₀ hq).mp (min_le_right _ _)
  have hmem : (y', t) ∈ C := by
    refine ⟨hy', fun l _ => ?_⟩
    have := abs_le.mp ((ht l).trans (min_le_left _ _))
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have h2 : F (y', t) ≤ R + ∑ _l : Fin q, (R + R) :=
    add_le_add h0 (Finset.sum_le_sum fun l _ => add_le_add (ht l) (h1 l))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 := hle _ hmem
  nlinarith

/-- A path is uniformly continuous near finitely many times. -/
theorem exists_modulus {ι : Type*} [Finite ι] (y : Path) (p : ι → ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ ∀ i t, |t - p i| ≤ r → dist (y t) (y (p i)) ≤ R := by
  have h (i) : ∃ r : ℝ, 0 < r ∧ ∀ t, |t - p i| ≤ r → dist (y t) (y (p i)) ≤ R := by
    obtain ⟨r, hr, h1⟩ := Metric.continuousAt_iff.mp (y.continuous.continuousAt (x := p i)) R hR
    refine ⟨r / 2, by positivity, fun t ht => (h1 ?_).le⟩
    rw [Real.dist_eq]
    linarith
  choose r hr h1 using h
  obtain ⟨r', hr', h2⟩ := exists_pos_le_all hr
  exact ⟨r', hr', fun i t ht => h1 i t (ht.trans (h2 i))⟩

/-- A cutoff that is one near a compact piece of a path is one near a larger piece. -/
theorem exists_margin (y : Path) (p : ℝ) {c : Point → ℝ} {r₁ : ℝ} (hr : 0 < r₁)
    (h : ∀ u, |u| ≤ r₁ → c =ᶠ[𝓝 (y (p + u))] 1) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ u, |u| ≤ r₁ + σ → c =ᶠ[𝓝 (y (p + u))] 1 := by
  have ho : IsOpen {u : ℝ | c =ᶠ[𝓝 (y (p + u))] 1} := by
    have h1 : IsOpen {a : Point | ∀ᶠ x in 𝓝 a, c x = (1 : Point → ℝ) x} :=
      isOpen_setOfPred_eventually_nhds
    exact h1.preimage (y.continuous.comp (continuous_const.add continuous_id))
  obtain ⟨σ, hσ, h2⟩ := (isCompact_Icc (a := -r₁) (b := r₁)).exists_cthickening_subset_open ho
    fun u hu => h u (abs_le.mpr hu)
  refine ⟨σ, hσ, fun u hu => h2 ?_⟩
  have h3 := abs_le.mp hu
  have h4 : max (-r₁) (min r₁ u) ∈ Icc (-r₁) r₁ :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine Metric.closedBall_subset_cthickening h4 σ ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  rcases le_total r₁ u with h5 | h5
  · rw [min_eq_left h5, max_eq_right (by linarith)]
    constructor <;> linarith
  · rw [min_eq_right h5]
    rcases le_total (-r₁) u with h6 | h6
    · rw [max_eq_right h6]
      constructor <;> linarith
    · rw [max_eq_left h6]
      constructor <;> linarith

/-- A cutoff in the positions alone gives a weight for the law. -/
theorem RaySection.realizes_of_positions (X : RaySection v L) {r : ℕ} {V : Fin r → Set ℝ}
    {η ε : ℝ} {D : Set (ℝ × ℝ)} (hD : Admissible L η ε D) {Φ : (Fin (m + 2) → ℝ) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) (hclear : Clear V D (tsupport Φ))
    {C : (Fin (m + 2) → Point) → ℝ} (hC : ContDiff ℝ ∞ C) (hCc : HasCompactSupport C)
    (h1 : ∀ (z : MarkedPoint (m + 1)) (y : Path), y ∈ X.passing → Visits y z →
      z.2 ∈ tsupport Φ → ∑ j, z.2 j = L → firstTwo z ∈ tsupport X.base → C =ᶠ[𝓝 z.1] 1)
    (h0 : ∀ (z : MarkedPoint (m + 1)) (y : Path), y ∈ X.other → Visits y z →
      z.2 ∈ tsupport Φ → ∑ j, z.2 j = L → firstTwo z ∈ tsupport X.base → C =ᶠ[𝓝 z.1] 0) :
    X.Realizes ε Φ fun z => Φ z.2 * X.base (firstTwo z) * C z.1 := by
  obtain ⟨χ, hχ, hχc, hχ1, _⟩ := exists_smooth_selector hc.isCompact
    (isClosed_empty (X := Fin (m + 2) → ℝ)) (disjoint_empty _)
  have hcut : X.Cutoff (tsupport Φ) fun z => C z.1 * χ z.2 := by
    refine ⟨(hC.comp contDiff_fst).mul (hχ.comp contDiff_snd), ?_, fun z y hy hvis hs hT hb => ?_,
      fun z y hy hvis hs hT hb => ?_⟩
    · refine HasCompactSupport.intro (hCc.isCompact.prod hχc.isCompact) fun z hz => ?_
      rw [mem_prod, not_and_or] at hz
      rcases hz with hz | hz
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    · filter_upwards [continuous_fst.continuousAt.eventually (h1 z y hy hvis hs hT hb),
        continuous_snd.continuousAt.eventually (hχ1 z.2 hs)] with u hu hu'
      rw [hu, hu']
      simp
    · filter_upwards [continuous_fst.continuousAt.eventually (h0 z y hy hvis hs hT hb)] with u hu
      rw [hu]
      simp
  have h2 := hcut.realizes hD hclear hΦ subset_rfl
  convert h2 using 1
  funext z
  by_cases hz : z.2 ∈ tsupport Φ
  · rw [(hχ1 z.2 hz).self_of_nhds]
    simp
  · rw [image_eq_zero_of_notMem_tsupport hz]
    ring

private theorem lateTime_le (L : ℝ) {a : Fin q → ℝ} (ha : ∀ l, 0 < a l) (l : Fin q) :
    lateTime L a l ≤ L ∧ L - ∑ j, a j ≤ lateTime L a l := by
  have h1 : 0 ≤ ∑ j ∈ Finset.Ici l, a j := Finset.sum_nonneg fun j _ => (ha j).le
  have h2 : ∑ j ∈ Finset.Ici l, a j ≤ ∑ j, a j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => (ha j).le
  unfold lateTime
  constructor <;> linarith

private theorem lateTime_gap (L : ℝ) {a : Fin q → ℝ} (ha : ∀ l, 0 < a l) {i j : Fin q}
    (hij : i < j) : lateTime L a i + a i ≤ lateTime L a j := by
  have hmem : i ∈ Finset.Ici i := Finset.mem_Ici.mpr le_rfl
  have h1 : Finset.Ici j ⊆ (Finset.Ici i).erase i := fun k hk => by
    have h2 := Finset.mem_Ici.mp hk
    exact Finset.mem_erase.mpr ⟨(hij.trans_le h2).ne', Finset.mem_Ici.mpr (hij.le.trans h2)⟩
  have h3 : ∑ k ∈ Finset.Ici j, a k ≤ ∑ k ∈ (Finset.Ici i).erase i, a k :=
    Finset.sum_le_sum_of_subset_of_nonneg h1 fun k _ _ => (ha k).le
  rw [lateTime, lateTime, ← Finset.add_sum_erase _ _ hmem]
  linarith

private theorem abs_sum_sub_le {a c : Fin q → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (l : Fin q)
    (h : ∀ j, l ≤ j → |c j - a j| ≤ δ) :
    |∑ j ∈ Finset.Ici l, c j - ∑ j ∈ Finset.Ici l, a j| ≤ q * δ := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.Ici l, |c j - a j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.Ici l, δ := Finset.sum_le_sum fun j hj => h j (Finset.mem_Ici.mp hj)
    _ = (Finset.Ici l).card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ q * δ := by
      refine mul_le_mul_of_nonneg_right ?_ hδ
      have := Finset.card_le_univ (Finset.Ici l)
      rw [Fintype.card_fin] at this
      exact_mod_cast this

/-- The windows of an orbit: old marks lie before the places at a distance between `d` and `3d`, new
marks within `d` of the places. -/
def orbitWindows (a : Fin q → ℝ) (ha : ∀ l, 0 < a l) {d δ η ε : ℝ} (hd : ∀ l, 8 * d ≤ a l)
    (hd0 : 0 < d) (hL : 8 * d ≤ L - ∑ j, a j) (hδ : 0 < δ) (hδd : (q + 1) * δ ≤ d / 4)
    (hη : η ≤ d / 2) (hε : ε ≤ d / 2) {R : Set ℝ} (hR : ∀ T ∈ R, |T - L| < ε) : WindowData q where
  V l := Ioo (lateTime L a l - 3 * d) (lateTime L a l - d)
  U l := {t | |t - lateTime L a l| ≤ 3 * d}
  J l := {t | |t - a l| ≤ δ}
  η := η
  D := Ioo 0 η ×ˢ R
  open_V l := isOpen_Ioo
  V_subset l t ht := by
    change |t - lateTime L a l| ≤ 3 * d
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  ordered i j hij s hs t ht := by
    linarith [hs.2, ht.1, lateTime_gap L ha hij, hd i]
  after l t ht := by linarith [ht.1, (lateTime_le L ha l).2]
  first p hp := hp.1.2.le
  J_pos l t ht := by
    have h1 := (abs_le.mp (show |t - a l| ≤ δ from ht)).1
    have h2 : (0 : ℝ) ≤ q * δ := by positivity
    linarith [hd l]
  room p hp l c hc := by
    have h1 := abs_le.mp (abs_sum_sub_le (a := a) hδ.le l hc)
    have h2 := abs_lt.mp (hR p.2 hp.2)
    refine ⟨?_, fun t ht => ?_⟩
    · change |p.2 - ∑ j ∈ Finset.Ici l, c j - lateTime L a l| ≤ 3 * d
      rw [lateTime, abs_le]
      constructor <;> linarith
    · have h3 := ht.2
      rw [lateTime] at h3
      linarith

variable {ι : Type*} [Fintype ι] {K : Set Path} {O : ι → DirectedOrbit v L}

private theorem placeTime_zero (L : ℝ) (a : Fin q → ℝ) : placeTime L a 0 = 0 := rfl

private theorem placeTime_one (L : ℝ) (a : Fin q → ℝ) : placeTime L a 1 = 0 := rfl

private theorem placeTime_late (L : ℝ) (a : Fin q → ℝ) (l : Fin q) :
    placeTime L a l.succ.succ = lateTime L a l := rfl

/-- No far ray nearly agrees with the orbit near its places. -/
def Excluded (K : Set Path) (O : ι → DirectedOrbit v L) (α : ι) (w : ℝ) (a : Fin q → ℝ)
    (R : ℝ) : Prop :=
  ∀ y' ∈ farRays K O α w, ∀ t : Fin q → ℝ, (∀ l, |t l - lateTime L a l| ≤ R) →
    dist (y' 0) ((O α).path 0) ≤ R →
      (∀ l, dist (y' (t l)) ((O α).path (lateTime L a l)) ≤ R) → False

/-- The windows around the places separate the orbit from the far rays. -/
theorem orbitSection_separates (h : OrbitCover K O) (hL : 0 < L) (α : ι) {w r₁ η d R r : ℝ}
    {f : ℝ → ℝ} (hf : StepFunction r₁ f) {a : Fin q → ℝ} (hN : Excluded K O α w a R)
    (hmod : ∀ j t, |t - placeTime L a j| ≤ r →
      dist ((O α).path t) ((O α).path (placeTime L a j)) ≤ R)
    (hw : w + η < (O α).radius) (hd : 0 < d) (hr : 3 * d + r₁ + η ≤ r) (hdR : 3 * d ≤ R) :
    (orbitSection h hL α w hf.smooth).Separates
      (fun l => {t | |t - lateTime L a l| ≤ 3 * d}) η := by
  rintro _ ⟨u, hu, rfl⟩ y' hy' s hs h0 _ hV hb
  have hc0 : (O α).coord ((O α).path (0 + u)) = u := by
    rw [zero_add]
    exact (O α).coord_path (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hs.1, hs.2])
  have hc1 : (O α).coord ((O α).path (s + u)) = s + u :=
    (O α).coord_path (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hs.1, hs.2])
  have h1 := base_support hf (O α) hb
  simp only [timeShift_apply, hc0, hc1] at h1
  have hu1 : u ≤ r₁ := h1.1.elim id fun h => by linarith [hs.1]
  have hu2 : -(r₁ + η) ≤ u := h1.2.elim (fun h => by linarith [hs.1, hs.2]) fun h => by
    linarith [hs.2]
  choose t ht he using hV
  have ht' (l) : |t l - lateTime L a l| ≤ 3 * d := ht l
  refine hN y' hy' t (fun l => (ht' l).trans hdR) ?_ fun l => ?_
  · rw [← h0, timeShift_apply, zero_add]
    refine hmod 0 u ?_
    rw [placeTime_zero, sub_zero, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  · rw [← he l, timeShift_apply]
    refine hmod l.succ.succ _ ?_
    have h2 := abs_le.mp (ht' l)
    rw [placeTime_late, abs_le]
    constructor <;> linarith [hs.1, hs.2, h2.1, h2.2]

/-- The weight of an orbit realizes the law in the section of the orbit. -/
theorem orbitWeight_realizes (h : OrbitCover K O) (hL : 0 < L) (α : ι) {w r₁ η ε d δ σ R : ℝ}
    {f : ℝ → ℝ} (hf : StepFunction r₁ f) {a : Fin q → ℝ} (hN : Excluded K O α w a R)
    (hw : w + η < (O α).radius) (hδ : 0 ≤ δ) (hδR : q * δ ≤ R) (hδσ : η + q * δ ≤ σ)
    {c : Fin (q + 2) → Point → ℝ} (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hcs : ∀ j, tsupport (c j) ⊆ Metric.ball ((O α).path (placeTime L a j)) R)
    (hc1 : ∀ j u, |u| ≤ r₁ + σ → c j =ᶠ[𝓝 ((O α).path (placeTime L a j + u))] 1)
    {g : ℝ × ℝ → ℝ} {κ : Fin q → ℝ → ℝ} (hΦ : ContDiff ℝ ∞ (productLaw g κ))
    (hΦc : HasCompactSupport (productLaw g κ)) {D : Set (ℝ × ℝ)} (hD : Admissible L η ε D)
    (hclear : Clear (fun l => {t | |t - lateTime L a l| ≤ 3 * d}) D (tsupport (productLaw g κ)))
    (hs : ∀ s ∈ tsupport (productLaw g κ), s 0 < η ∧ ∀ l : Fin q, |s l.succ.succ - a l| ≤ δ) :
    (orbitSection h hL α w hf.smooth).Realizes ε (productLaw g κ) (orbitWeight (O α) f c g κ) := by
  have hC : ContDiff ℝ ∞ fun x : Fin (q + 2) → Point => ∏ j, c j (x j) :=
    contDiff_prod fun j _ => (hc j).comp (contDiff_apply ℝ Point j)
  have hCt : tsupport (fun x : Fin (q + 2) → Point => ∏ j, c j (x j)) ⊆
      univ.pi fun j => tsupport (c j) := by
    refine closure_minimal (fun x hx j _ => subset_tsupport _ fun h0 => hx ?_)
      (isClosed_set_pi fun j _ => isClosed_tsupport _)
    exact Finset.prod_eq_zero (Finset.mem_univ j) h0
  have hcc (j) : IsCompact (tsupport (c j)) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      (Metric.isBounded_ball.subset (hcs j))
  have hCc : HasCompactSupport fun x : Fin (q + 2) → Point => ∏ j, c j (x j) :=
    (isCompact_univ_pi hcc).of_isClosed_subset (isClosed_tsupport _) hCt
  have htime (z : MarkedPoint (q + 1)) (hz : z.2 ∈ tsupport (productLaw g κ))
      (hT : ∑ j, z.2 j = L) (l : Fin q) :
      |markTime z.2 l.succ.succ - lateTime L a l| ≤ q * δ := by
    have h1 := abs_sum_sub_le (a := a) (c := fun j => z.2 j.succ.succ) hδ l
      fun j _ => (hs _ hz).2 j
    rw [markTime_eq_sub, hT, lateTime, sub_sub_sub_cancel_left, abs_sub_comm]
    exact h1
  refine RaySection.realizes_of_positions (orbitSection h hL α w hf.smooth) hD hΦ hΦc hclear hC hCc
    ?_ ?_
  · rintro z _ ⟨u, hu, rfl⟩ hvis hz hT hb
    have hpos := (hclear _ hz).1 0
    have hη := (hs _ hz).1
    have hz0 : z.1 0 = (O α).path u := by
      have h1 : markTime z.2 0 = 0 :=
        Finset.sum_eq_zero fun i hi => absurd (Finset.mem_Iio.mp hi) (Fin.not_lt_zero i)
      have h2 := hvis 0
      rwa [h1, timeShift_apply, zero_add] at h2
    have hz1 : z.1 1 = (O α).path (z.2 0 + u) := by
      have h2 := hvis 1
      rwa [markTime_one, timeShift_apply] at h2
    have hc0 : (O α).coord (z.1 0) = u := by
      rw [hz0]
      exact (O α).coord_path (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2])
    have hc1' : (O α).coord (z.1 1) = z.2 0 + u := by
      rw [hz1]
      exact (O α).coord_path (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2])
    have h1 := base_support hf (O α) hb
    simp only [firstTwo, hc0, hc1'] at h1
    have hu1 : u ≤ r₁ := h1.1.elim id fun h => by linarith
    have hu2 : -(r₁ + η) ≤ u := h1.2.elim (fun h => by linarith) fun h => by linarith
    have hqδ : (0 : ℝ) ≤ q * δ := by positivity
    have hj (j : Fin (q + 2)) : c j =ᶠ[𝓝 (z.1 j)] 1 := by
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) j
      · have h2 := hc1 0 u (by rw [abs_le]; constructor <;> linarith)
        rwa [placeTime_zero, zero_add, ← hz0] at h2
      · have h2 := hc1 1 (z.2 0 + u) (by rw [abs_le]; constructor <;> linarith)
        rwa [placeTime_one, zero_add, ← hz1] at h2
      · have h3 := abs_le.mp (htime z hz hT l)
        have h2 := hc1 l.succ.succ (markTime z.2 l.succ.succ - lateTime L a l + u)
          (by rw [abs_le]; constructor <;> linarith)
        have h4 : placeTime L a l.succ.succ + (markTime z.2 l.succ.succ - lateTime L a l + u) =
            markTime z.2 l.succ.succ + u := by
          rw [placeTime_late]
          ring
        rwa [h4, ← timeShift_apply, ← hvis] at h2
    have hall : ∀ᶠ x : Fin (q + 2) → Point in 𝓝 z.1, ∀ j, c j (x j) = 1 :=
      Filter.eventually_all.mpr fun j => (continuous_apply j).continuousAt.eventually (hj j)
    filter_upwards [hall] with x hx
    exact Finset.prod_eq_one fun j _ => hx j
  · intro z y' hy' hvis hz hT _
    refine notMem_tsupport_iff_eventuallyEq.mp fun hmem => ?_
    have h1 (j) := Metric.mem_ball.mp (hcs j (hCt hmem j (mem_univ j)))
    refine hN y' hy' (fun l => markTime z.2 l.succ.succ)
      (fun l => (htime z hz hT l).trans hδR) ?_ fun l => ?_
    · have h2 := h1 0
      have h3 : markTime z.2 0 = 0 :=
        Finset.sum_eq_zero fun i hi => absurd (Finset.mem_Iio.mp hi) (Fin.not_lt_zero i)
      rw [hvis 0, h3] at h2
      exact h2.le
    · have h2 := h1 l.succ.succ
      rw [hvis] at h2
      exact h2.le

/-- The law with a prescribed joint density and prescribed later delays is smooth. -/
theorem contDiff_productLaw {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {κ : Fin q → ℝ → ℝ}
    (hκ : ∀ l, ContDiff ℝ ∞ (κ l)) : ContDiff ℝ ∞ (productLaw g κ) := by
  unfold productLaw
  exact (hg.comp (f := fun s : Fin (q + 2) → ℝ => (s 0, ∑ j, s j)) (by fun_prop)).mul
    (contDiff_prod fun l _ => (hκ l).comp (contDiff_apply ℝ ℝ l.succ.succ))

private theorem mesh_le {L d η ε T : ℝ} (hd : 0 < d) (hdL : d ≤ L / 8) (hη : η ≤ d / 2)
    (hε : ε ≤ d / 2) (hT : |T - L| < ε) : η ≤ T := by
  linarith [(abs_lt.mp hT).1]

/-- **Normal form of the trace of finitely many directed orbits.** The trace of a selected carrier is
up to rapid decay the sum over its directed orbits of traces with marks in small balls around the
chosen places. The delays after the third and later marks have prescribed laws, and the first
moment of the joint density in the first delay is the total delay times the window density. -/
theorem orbit_normal_form (h : OrbitCover K O) (forbidden : ForbiddenTrace)
    (hv : AffineIndependent ℝ v) (B : DirichletEigenbasis (tetrahedronInterior v)) (hL : 0 < L)
    (hiso : ∃ ε : ℝ, 0 < ε ∧ IsolatedPeriod v L ε) {q : ι → ℕ} {a : ∀ α, Fin (q α) → ℝ}
    (ha : ∀ α l, 0 < a α l) (hsum : ∀ α, ∑ l, a α l < L)
    (hplace : ∀ α, ∀ y ∈ rays v L, y 0 = (O α).path 0 →
      (∀ l, y (lateTime L (a α) l) = (O α).path (lateTime L (a α) l)) → y = (O α).path) :
    ∃ R : ℝ, 0 < R ∧ ∀ r₁, 0 < r₁ → r₁ < R → ∀ f, StepFunction r₁ f →
      ∀ c : ∀ α, Fin (q α + 2) → Point → ℝ, (∀ α j, ContDiff ℝ ∞ (c α j)) →
      (∀ α j, tsupport (c α j) ⊆ Metric.ball ((O α).path (placeTime L (a α) j)) R) →
      (∀ α j u, |u| ≤ r₁ → c α j =ᶠ[𝓝 ((O α).path (placeTime L (a α) j + u))] 1) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ∀ α, Fin (q α) → ℝ → ℝ, (∀ α l, ContDiff ℝ ∞ (κ α l)) →
      (∀ α l, tsupport (κ α l) ⊆ Metric.closedBall (a α l) δ) → (∀ α l, ∫ t, κ α l t = 1) →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ η, 0 < η → η ≤ η₀ →
      ∀ ρ, WindowCutoff ρ L ε → ∀ (m : ℕ) (θ : (Fin (m + 1) → ℝ) → ℝ), Sampling θ ρ η →
      ∀ A : MarkedPoint m → ℝ, Selects v L K θ A →
      ∃ g : ι → ℝ × ℝ → ℝ, (∀ α, ContDiff ℝ ∞ (g α) ∧ HasCompactSupport (g α) ∧
        tsupport (g α) ⊆ Ioo 0 η ×ˢ tsupport ρ ∧ ∀ T, ∫ s, s * g α (s, T) = T * ρ T) ∧
        RapidDecay fun k => dirichletTrace B (fun z => A z * θ z.2) k -
          ∑ α, dirichletTrace B (orbitWeight (O α) f (c α) (g α) (κ α)) k := by
  obtain ⟨ε₁, hε₁, hiso⟩ := hiso
  choose w hw0 hwL hwr using fun α => (⟨min (L / 4) ((O α).radius / 2),
    lt_min (by positivity) (half_pos (O α).radius_pos), min_le_left _ _, min_le_right _ _⟩ :
    ∃ w : ℝ, 0 < w ∧ w ≤ L / 4 ∧ w ≤ (O α).radius / 2)
  have hexc (α) : ∃ R : ℝ, 0 < R ∧ Excluded K O α (w α) (a α) R :=
    exists_exclusion_radius (isCompact_farRays h α (w α)) fun y' hy' h0 h1 =>
      path_notMem_farRays h α (hw0 α)
        (hplace α y' (farRays_subset h α _ hy') h0 h1 ▸ hy')
  choose R₀ hR₀ hN using hexc
  choose r hr hmod using fun α => exists_modulus (O α).path (placeTime L (a α)) (hR₀ α)
  have hdα (α) : ∃ d : ℝ, 0 < d ∧ d ≤ (L - ∑ j, a α j) / 8 ∧ d ≤ r α / 8 ∧ d ≤ R₀ α / 8 ∧
      d ≤ w α / 4 ∧ ∀ l, d ≤ a α l / 8 := by
    obtain ⟨d, hd, h1⟩ := exists_pos_le_all fun l => div_pos (ha α l) (by norm_num : (0 : ℝ) < 8)
    have h2 : 0 < (L - ∑ j, a α j) / 8 := by linarith [hsum α]
    refine ⟨min d (min ((L - ∑ j, a α j) / 8) (min (r α / 8) (min (R₀ α / 8) (w α / 4)))), ?_,
      ?_, ?_, ?_, ?_, fun l => (min_le_left _ _).trans (h1 l)⟩
    · have := hr α
      have := hR₀ α
      have := hw0 α
      positivity
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
  choose d₀ hd₀ hd1 hd2 hd3 hd4 hd5 using hdα
  obtain ⟨d', hd', hdd'⟩ := exists_pos_le_all hd₀
  obtain ⟨d, hd, hdd, hdL⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ d' ∧ d ≤ L / 8 :=
    ⟨min d' (L / 8), lt_min hd' (by positivity), min_le_left _ _, min_le_right _ _⟩
  have hle (α) : d ≤ d₀ α := hdd.trans (hdd' α)
  refine ⟨d, hd, fun r₁ hr₁ hr₁d f hf c hc hcs hc1 => ?_⟩
  choose σ₀ hσ₀ hσ1 using fun α => fun j =>
    exists_margin (O α).path (placeTime L (a α) j) hr₁ (hc1 α j)
  choose σ₁ hσ₁ hσ2 using fun α => exists_pos_le_all (hσ₀ α)
  obtain ⟨σ, hσ, hσ3⟩ := exists_pos_le_all hσ₁
  have hq : (0 : ℝ) < ∑ α, ((q α : ℝ) + 1) + 1 := by positivity
  let μ := min (d / 4) (σ / 2)
  have hμ : 0 < μ := by positivity
  refine ⟨μ / (∑ α, ((q α : ℝ) + 1) + 1), div_pos hμ hq, fun κ hκ hκs hκ1 => ?_⟩
  set δ := μ / (∑ α, ((q α : ℝ) + 1) + 1) with hδdef
  have hδ : 0 < δ := div_pos hμ hq
  have hqδ (α) : ((q α : ℝ) + 1) * δ ≤ μ := by
    have h1 : (q α : ℝ) + 1 ≤ ∑ α, ((q α : ℝ) + 1) + 1 := by
      have h2 := Finset.single_le_sum (f := fun α => (q α : ℝ) + 1) (fun _ _ => by positivity)
        (Finset.mem_univ α)
      change (q α : ℝ) + 1 ≤ _ at h2
      linarith
    calc
      _ ≤ (∑ α, ((q α : ℝ) + 1) + 1) * δ := mul_le_mul_of_nonneg_right h1 hδ.le
      _ = μ := mul_div_cancel₀ _ hq.ne'
  have hμd : μ ≤ d / 4 := min_le_left _ _
  have hμσ : μ ≤ σ / 2 := min_le_right _ _
  have hqδ' (α) : (q α : ℝ) * δ ≤ μ := by linarith [hqδ α]
  refine ⟨min ε₁ (d / 2), by positivity, min (d / 2) (σ / 2), by positivity,
    fun ε _ hε η hη hηle ρ hρ m θ hθ A hA => ?_⟩
  have hηd : η ≤ d / 2 := hηle.trans (min_le_left _ _)
  have hησ : η ≤ σ / 2 := hηle.trans (min_le_right _ _)
  have hεd : ε ≤ d / 2 := hε.trans (min_le_right _ _)
  have hiso' : IsolatedPeriod v L ε := fun T hT => hiso T
    ⟨by linarith [hT.1, hε.trans (min_le_left _ _)], by linarith [hT.2, hε.trans (min_le_left _ _)]⟩
  have hρs : ∀ T ∈ tsupport ρ, |T - L| < ε := fun T hT => by
    have := hρ.support hT
    rw [abs_lt]
    constructor <;> linarith [this.1, this.2]
  let W (α : ι) : WindowData (q α) := orbitWindows (a α) (ha α) (fun l => by
    linarith [hd5 α l, hle α]) hd (by linarith [hd1 α, hle α]) hδ ((hqδ α).trans hμd) hηd hεd hρs
  have hwη (α) : w α + η < (O α).radius := by linarith [hwr α, hd4 α, hle α, hw0 α]
  have hsep (α) : (orbitSection h hL α (w α) hf.smooth).Separates (W α).U (W α).η :=
    orbitSection_separates (η := η) h hL α hf (hN α) (hmod α) (hwη α) hd
      (by linarith [hd2 α, hle α]) (by linarith [hd3 α, hle α, hR₀ α])
  have hD (α) : Admissible L (W α).η ε (W α).D := fun p hp => ⟨hp.1.2.le, hρs _ hp.2⟩
  have hcover := h.sectionCover hL hr₁ hf (w := w) (η := η)
    (fun α => by linarith [hwL α]) hwη fun α => by linarith [hd4 α, hle α]
  have hfine (α) : (W α).Fine η (tsupport ρ) := by
    refine ⟨hη, le_rfl, fun T hT => ?_, fun l => ⟨lateTime L (a α) l - 2 * d, ?_, ?_, ?_⟩, ?_⟩
    · linarith [(abs_lt.mp (hρs T hT)).1]
    · linarith [(lateTime_le L (ha α) l).2, hd1 α, hle α]
    · exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro T hT
      linarith [(abs_lt.mp (hρs T hT)).1, (lateTime_le L (ha α) l).1]
    · exact fun s hs hs' T hT => ⟨⟨hs, hs'⟩, hT⟩
  have hκJ (α l) : tsupport (κ α l) ⊆ (W α).J l := fun t ht => by
    have := Metric.mem_closedBall.mp (hκs α l ht)
    rwa [Real.dist_eq] at this
  have hκc (α l) : HasCompactSupport (κ α l) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hκs α l)
  obtain ⟨g, hg, hmain⟩ := hcover.normal_form forbidden hv B hiso' W hsep hD hκ hκc hκ1 hκJ
    (hρ.smooth 0).continuous hρs (fun T hT => (mesh_le hd hdL hηd hεd (hρs T hT))) hfine hθ hA
  refine ⟨g, fun α => ⟨(hg α).1, (hg α).2.1, (hg α).2.2.1, (hg α).2.2.2.2.2.2⟩,
    hmain _ fun α => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hg α
  refine orbitWeight_realizes h hL α hf (hN α) (d := d) (δ := δ) (σ := σ) (hwη α) hδ.le
    (by linarith [hqδ' α, hd3 α, hle α, hR₀ α]) (by linarith [hqδ' α]) (hc α)
    (fun j => (hcs α j).trans (Metric.ball_subset_ball (by linarith [hd3 α, hle α, hR₀ α])))
    (fun j u hu => hσ1 α j u (hu.trans (by linarith [hσ2 α j, hσ3 α])))
    (contDiff_productLaw g1 (hκ α)) g4 (hD α) (((W α).stage_clear 0).mono g5) fun s hs => ?_
  have h1 := g5 hs
  exact ⟨h1.2.1.1.2, fun l => h1.2.2.2 l (Nat.zero_le _)⟩

end HearingTetrahedra.Wave.ImageEvaluation
