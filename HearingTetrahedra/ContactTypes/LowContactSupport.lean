import HearingTetrahedra.ContactTypes.WinnerCounts

/-!
# Support and diameters on spheres with at most three contacts

A maximizing order with no four-contact sphere has either two or three positive barycentric
weights. Two positive weights are antipodal. Three positive weights are further divided by the
presence of a singleton or a complementary-pair diameter. This is the list of cases at low
contact.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths WithLp
open scoped BigOperators RealInnerProductSpace

/-- Exactly two positive barycentric coordinates. -/
def TwoSupport {p : Face → Point} (g : Row p) : Prop :=
  ∃ i j, i ≠ j ∧ 0 < g.weight i ∧ 0 < g.weight j ∧
    ∀ k, k ≠ i → k ≠ j → g.weight k = 0

/-- Vertices of a canonical row lying on its minimizing sphere, including
zero-weight contacts. -/
def contactSet (v : Face → Point) (k : Fin 3) : Finset Face := by
  classical
  exact Finset.univ.filter (fun i =>
    ‖points v k i - mean (points v k) (certificate v k).weight‖ =
      (certificate v k).radius)

/-- Number of sphere contacts on one canonical order. -/
def contactCount (v : Face → Point) (k : Fin 3) : ℕ := (contactSet v k).card

/-- Complementary partition diameter at two contacts: both complementary
mutual dots are strictly positive. -/
def PairDiameter (v : Face → Point) : Prop :=
  ∃ σ : Equiv.Perm Face,
    0 < ⟪steps v (σ 0), steps v (σ 1)⟫ ∧
      0 < ⟪steps v (σ 2), steps v (σ 3)⟫

/-- Complementary partition diameter at three contacts: exactly one mutual
dot vanishes and the other is positive. -/
def PairOneZero (v : Face → Point) : Prop :=
  ∃ σ : Equiv.Perm Face,
    (⟪steps v (σ 0), steps v (σ 1)⟫ = 0 ∧
        0 < ⟪steps v (σ 2), steps v (σ 3)⟫) ∨
      (0 < ⟪steps v (σ 0), steps v (σ 1)⟫ ∧
        ⟪steps v (σ 2), steps v (σ 3)⟫ = 0)

/-- Singleton diameter at two contacts: all three neighbor midpoint excesses
are strictly negative. -/
def SingletonDiameter (v : Face → Point) : Prop :=
  ∃ σ : Equiv.Perm Face,
    ∀ i : Fin 3, excess (steps v (σ 0)) (steps v (σ i.succ)) < 0

/-- Singleton diameter at three contacts: exactly one neighbor midpoint
excess vanishes and the other two are negative. -/
def SingletonOneContact (v : Face → Point) : Prop :=
  ∃ σ : Equiv.Perm Face,
    (∀ i : Fin 3, excess (steps v (σ 0)) (steps v (σ i.succ)) ≤ 0) ∧
      ∃! i : Fin 3, excess (steps v (σ 0)) (steps v (σ i.succ)) = 0

/-- Proper positive triangle: the three retained points have positive weights
and both companion insertions are strictly inside. A right retained triangle
belongs to one of the two diameter three-contact cases, not to this branch. -/
def ProperTriangle (v : Face → Point) : Prop :=
  ∃ (σ : Equiv.Perm Face) (O : Point) (r : ℝ),
    let X := steps v (σ 0)
    let Z := X + steps v (σ 1)
    let Y := -steps v (σ 2)
    CumulativeOrders.PositiveBall (![0, X, Z] : Fin 3 → Point) O r ∧
      ‖Y - O‖ < r ∧ ‖(Z - Y) - O‖ < r

/-- The five mutually exclusive geometries with at most three contacts. -/
inductive LowContactLabel where
  | pairDiameter
  | singletonDiameter
  | properTriangle
  | singletonOneContact
  | pairOneZero
  deriving DecidableEq

/-- Contact count assigned to a low-contact geometry. -/
def LowContactLabel.support : LowContactLabel → ℕ
  | .pairDiameter => 2
  | .singletonDiameter => 2
  | .properTriangle => 3
  | .singletonOneContact => 3
  | .pairOneZero => 3

/-- The geometric predicate attached to a low-contact label. -/
def LowContactLabel.Holds (v : Face → Point) : LowContactLabel → Prop
  | .pairDiameter => PairDiameter v
  | .singletonDiameter => SingletonDiameter v
  | .properTriangle => ProperTriangle v
  | .singletonOneContact => SingletonOneContact v
  | .pairOneZero => PairOneZero v

/-- A finite maximum among the three attained radii is a maximizing row. -/
theorem winners_nonempty (v : Face → Point) : (winners v).Nonempty := by
  classical
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun j => (certificate v j).radius) Finset.univ_nonempty
  refine ⟨k, ?_⟩
  simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun j => hk j (Finset.mem_univ j)

/-- Positive weights form a subset of the sphere contacts. -/
theorem posCount_le_contactCount (v : Face → Point) (k : Fin 3) :
    posCount (certificate v k) ≤ contactCount v k := by
  apply Finset.card_le_card
  intro i hi
  have hp : 0 < (certificate v k).weight i := by simpa [posSet] using hi
  simp only [contactSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (certificate v k).touches i hp

/-- An affinely independent row has at least two positive weights. -/
theorem two_le_posCount {p : Face → Point} (hp : Function.Injective p) (g : Row p) :
    2 ≤ posCount g := by
  obtain ⟨i, hi⟩ := g.some_positive_index
  obtain ⟨j, hji, hj⟩ := g.another_positive hp i
  have hc : 1 < (posSet g).card := Finset.one_lt_card.mpr
    ⟨i, by simp [posSet, hi], j, by simp [posSet, hj], hji.symm⟩
  exact hc

/-- Contact cardinality is at most four. -/
theorem contactCount_le_four (v : Face → Point) (k : Fin 3) : contactCount v k ≤ 4 := by
  change (contactSet v k).card ≤ 4
  simpa only [Fintype.card_fin] using Finset.card_le_univ (contactSet v k)

/-- Four contacts are exactly all four vertices on the certified sphere. -/
theorem contactCount_eq_four_iff (v : Face → Point) (k : Fin 3) :
    contactCount v k = 4 ↔ ∀ i,
      ‖points v k i - mean (points v k) (certificate v k).weight‖ =
        (certificate v k).radius := by
  constructor
  · intro hc i
    change (contactSet v k).card = 4 at hc
    have he : contactSet v k = Finset.univ := Finset.eq_univ_of_card _ (by
      simpa only [Fintype.card_fin] using hc)
    have hi : i ∈ contactSet v k := by rw [he]; exact Finset.mem_univ i
    simpa only [contactSet, Finset.mem_filter, Finset.mem_univ, true_and] using hi
  · intro h
    have he : contactSet v k = Finset.univ := by
      ext i
      simp only [contactSet, Finset.mem_filter, Finset.mem_univ, true_and, h i]
    rw [contactCount, he]
    simp

/-- On the `¬ FourOn` branch every maximizing order has fewer than four contacts. -/
theorem not_fourOn_iff_winner_contact_lt_four {v : Face → Point} :
    ¬ FourOn v ↔ ∀ k ∈ winners v, contactCount v k < 4 := by
  constructor
  · intro hn k hk
    have hle := contactCount_le_four v k
    have hne : contactCount v k ≠ 4 := by
      intro hc
      exact hn ⟨k, hk, (contactCount_eq_four_iff v k).mp hc⟩
    omega
  · intro hn h
    obtain ⟨k, hk, ha⟩ := h
    have hc := hn k hk
    have he : contactCount v k = 4 := (contactCount_eq_four_iff v k).mpr ha
    omega

/-- A maximizing row on the low-contact branch has two or three sphere contacts. -/
theorem winner_contact_two_or_three {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hn : ¬ FourOn v) {k : Fin 3} (hk : k ∈ winners v) :
    contactCount v k = 2 ∨ contactCount v k = 3 := by
  have h2 := two_le_posCount (points_affineIndependent v hv k).injective (certificate v k)
  have hle := posCount_le_contactCount v k
  have hlt := (not_fourOn_iff_winner_contact_lt_four.mp hn) k hk
  omega

/-- Two positive coordinates are precisely a two-support row. -/
theorem twoSupport_of_posCount_eq_two {p : Face → Point} {g : Row p}
    (hc : posCount g = 2) : TwoSupport g := by
  obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp hc
  have hp (a : Face) : 0 < g.weight a ↔ a ∈ posSet g := by simp [posSet]
  have hz (a : Face) (hai : a ≠ i) (haj : a ≠ j) : g.weight a = 0 := by
    have hn : a ∉ posSet g := by simp [he, hai, haj]
    exact le_antisymm (le_of_not_gt (by simpa [hp] using hn)) (g.simplex.1 a)
  exact ⟨i, j, hij, (hp i).mpr (by simp [he]), (hp j).mpr (by simp [he]), hz⟩

/-- Three positive coordinates leave exactly one zero coordinate. -/
theorem threeSupport_zero_of_posCount_eq_three {p : Face → Point} {g : Row p}
    (hc : posCount g = 3) : ∃ j, g.weight j = 0 ∧ ∀ i, i ≠ j → 0 < g.weight i := by
  let S := posSet g
  let T := (Finset.univ : Finset Face) \ S
  have hT : T.card = 1 := by
    have hs : S ⊆ (Finset.univ : Finset Face) := Finset.subset_univ S
    have hcard := Finset.card_sdiff_of_subset hs
    change T.card = 1
    have hS : S.card = 3 := hc
    have hu : (Finset.univ : Finset Face).card = 4 := by simp
    rw [hu, hS] at hcard
    norm_num at hcard
    exact hcard
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hT
  have hnot : j ∉ S := by
    have hm : j ∈ T := by rw [hj]; exact Finset.mem_singleton_self j
    exact (Finset.mem_sdiff.mp hm).2
  have hz : g.weight j = 0 := by
    have hn : ¬0 < g.weight j := by simpa [S, posSet] using hnot
    exact le_antisymm (le_of_not_gt hn) (g.simplex.1 j)
  refine ⟨j, hz, ?_⟩
  intro i hij
  have hi : i ∈ S := by
    by_contra hn
    have hm : i ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hn⟩
    rw [hj] at hm
    exact hij (Finset.mem_singleton.mp hm)
  simpa [S, posSet] using hi

/-- Three positive weights on a maximizing order give a proper positive triangle
on the low-contact branch. -/
theorem properTriangle_of_threeSupport {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hn : ¬ FourOn v) {k : Fin 3} (hk : k ∈ winners v)
    (hc : posCount (certificate v k) = 3) : ProperTriangle v := by
  obtain ⟨j, hz, hp⟩ := threeSupport_zero_of_posCount_eq_three hc
  obtain ⟨σ, O, B, hY⟩ := triangle_chart_of_omission v k j hz hp
  let g := fun t => Classical.choice (row_exists (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) t))
  have hm := (chart_reading v hv σ g).2 k hk
  have hC := insert_guard B (g 1) (hm 1)
  have hi : AffineIndependent ℝ (![0, steps v (σ 0),
      steps v (σ 0) + steps v (σ 1), -steps v (σ 2)] : Face → Point) :=
    chart_indep_rows v hv σ 0
  have hread := triangle_reading CumulativeOrders.PlanarComparison.triangle_comparison hi B hY hC g
  have hstrictY : ‖-steps v (σ 2) - O‖ < (certificate v k).radius := by
    apply lt_of_le_of_ne hY
    intro he
    apply hn
    apply (chart_reading v hv σ g).1.mpr
    exact hread.mpr (Or.inl he)
  have hstrictC : ‖steps v (σ 0) + steps v (σ 1) - -steps v (σ 2) - O‖ <
      (certificate v k).radius := by
    apply lt_of_le_of_ne hC
    intro he
    apply hn
    apply (chart_reading v hv σ g).1.mpr
    exact hread.mpr (Or.inr he)
  exact ⟨σ, O, (certificate v k).radius, B, hstrictY, hstrictC⟩

/-- Number of sphere contacts on an arbitrary row. -/
def rowContactCount {p : Face → Point} (g : Row p) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => ‖p i - mean p g.weight‖ = g.radius)).card

/-- The canonical contact count is the row-level contact count. -/
theorem contactCount_eq_rowContactCount (v : Face → Point) (k : Fin 3) :
    contactCount v k = rowContactCount (certificate v k) := rfl

/-- A signed reindexing preserves the number of sphere contacts. -/
theorem rowContactCount_reindex {p q : Face → Point} (h : Row p) (τ : Equiv.Perm Face)
    {e : ℝ} (t : Point) (he : |e| = 1) (hq : ∀ j, q j = e • p (τ j) + t) :
    rowContactCount (h.reindex τ t he hq) = rowContactCount h := by
  let S := Finset.univ.filter (fun i => ‖p i - mean p h.weight‖ = h.radius)
  let T := Finset.univ.filter (fun i => ‖q i - mean q (h.weight ∘ τ)‖ = h.radius)
  have heq : T = S.map τ.symm.toEmbedding := by
    ext i
    simp only [T, S, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hi
      refine ⟨τ i, ?_, τ.symm_apply_apply i⟩
      rw [norm_reindex h τ t he hq] at hi
      exact hi
    · rintro ⟨j, hj, rfl⟩
      rw [norm_reindex h τ t he hq, τ.apply_symm_apply]
      exact hj
  change T.card = S.card
  rw [heq, Finset.card_map]

/-- The supported-pair chart with its exact sphere-contact count. -/
theorem diameter_chart_of_pair_contacts (v : Face → Point) (hv : AffineIndependent ℝ v)
    (k : Fin 3) (a b : Face) (hne : a ≠ b)
    (ha : 0 < (certificate v k).weight a) (hb : 0 < (certificate v k).weight b)
    (hz : ∀ i, i ≠ a → i ≠ b → (certificate v k).weight i = 0) :
    ∃ (σ : Equiv.Perm Face) (d : Face) (w : Row (supportChart (steps v) σ)),
      (d = 1 ∨ d = 2) ∧ w.radius = (certificate v k).radius ∧
      w.weight 0 = 1 / 2 ∧ w.weight d = 1 / 2 ∧ (∀ i, i ≠ 0 → i ≠ d → w.weight i = 0) ∧
      mean (supportChart (steps v) σ) w.weight = (1 / 2 : ℝ) • supportChart (steps v) σ d ∧
      w.radius = ‖supportChart (steps v) σ d‖ / 2 ∧
      rowContactCount w = contactCount v k := by
  let h := certificate v k
  let p := points v k
  have bal : steps v 0 + steps v 1 + steps v 2 + steps v 3 = 0 := by
    have H := congrArg (toLp 2) (AreaNormals.outward_balance v (Equiv.refl Face))
    simpa only [steps, Equiv.refl_apply, toLp_add, toLp_zero] using H
  have inc := cycle_increment (steps v) bal k
  obtain ⟨r, d, hd, he⟩ := cyclic_segment a b hne
  let σ := chartFaces (cycleFaces k) r
  let q := supportChart (steps v) σ
  let w := rowAtStart p (steps v) (cycleFaces k) inc r h
  have h0 : 0 < w.weight 0 := by
    change 0 < (certificate v k).weight (r + 0)
    rw [add_zero]
    rcases he with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> assumption
  have ht : 0 < w.weight d := by
    change 0 < (certificate v k).weight (r + d)
    rcases he with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> assumption
  have ez (i : Face) (hi : i ≠ 0) (hi' : i ≠ d) : w.weight i = 0 := by
    have hr : r + i ≠ r := fun H => hi (add_left_cancel (H.trans (add_zero r).symm))
    have hs : r + i ≠ r + d := fun H => hi' (add_left_cancel H)
    change (certificate v k).weight (r + i) = 0
    rcases he with ⟨e, f⟩ | ⟨e, f⟩
    · exact hz _ (e ▸ hr) (f ▸ hs)
    · exact hz _ (f ▸ hs) (e ▸ hr)
  have q0 : q 0 = 0 := rfl
  have dr : d ≠ 0 := by rcases hd with e | e <;> rw [e] <;> decide
  have d0 : q d ≠ 0 := by
    have E := chart_at_start p (steps v) (cycleFaces k) inc r d
    change q d = p (r + d) - p r at E
    rw [E]
    apply sub_ne_zero.mpr
    apply (points_affineIndependent v hv k).injective.ne
    exact fun H => dr (add_left_cancel (H.trans (add_zero r).symm))
  have mass : w.weight 0 + w.weight d = 1 := by
    have m := w.simplex.2
    rw [Fin.sum_univ_four] at m
    rcases hd with e | e <;> subst d
    · rw [ez 2 (by decide) (by decide), ez 3 (by decide) (by decide), add_zero, add_zero] at m
      exact m
    · rw [ez 1 (by decide) (by decide), ez 3 (by decide) (by decide), add_zero, add_zero] at m
      exact m
  have M : mean q w.weight = w.weight d • q d := by
    unfold mean
    rw [Fin.sum_univ_four, q0, smul_zero, zero_add]
    rcases hd with e | e <;> subst d
    · rw [ez 2 (by decide) (by decide), ez 3 (by decide) (by decide), zero_smul, zero_smul,
      add_zero, add_zero]
    · rw [ez 1 (by decide) (by decide), ez 3 (by decide) (by decide), zero_smul, zero_smul,
      zero_add, add_zero]
  have B0 : ‖(0 : Point) - mean q w.weight‖ = w.radius := q0 ▸ w.touches 0 h0
  obtain ⟨ht2, hm, hr⟩ := segment_weights d0 ht.le (by linarith) M B0 (w.touches d ht)
  have hcount : rowContactCount w = rowContactCount h := by
    have hq : ∀ j, supportChart (steps v) (chartFaces (cycleFaces k) r) j =
        (1 : ℝ) • p (cyclicStart r j) + (-p r) := by
      intro j
      simpa only [one_smul, sub_eq_add_neg] using chart_at_start p (steps v) (cycleFaces k) inc r j
    exact rowContactCount_reindex h (cyclicStart r) (-p r) (by norm_num : |(1 : ℝ)| = 1) hq
  exact ⟨σ, d, w, hd, rfl, by linarith, ht2, ez, hm, hr, hcount⟩

/-- The largest of the three canonical attained radii. -/
def topRadius (v : Face → Point) : ℝ :=
  max (certificate v 0).radius (max (certificate v 1).radius (certificate v 2).radius)

/-- Every canonical radius is at most the top radius. -/
theorem le_topRadius (v : Face → Point) (k : Fin 3) :
    (certificate v k).radius ≤ topRadius v := by
  fin_cases k <;> simp [topRadius]

/-- Some maximizing row attains the top radius. -/
theorem topRadius_eq_winner (v : Face → Point) :
    ∃ k ∈ winners v, (certificate v k).radius = topRadius v := by
  obtain ⟨k, hk⟩ := winners_nonempty v
  have hm : ∀ j, (certificate v j).radius ≤ (certificate v k).radius := by
    simpa only [winners, Finset.mem_filter, Finset.mem_univ, true_and] using hk
  have he : (certificate v k).radius = topRadius v := by
    apply le_antisymm
    · exact le_topRadius v k
    · exact max_le (hm 0) (max_le (hm 1) (hm 2))
  exact ⟨k, hk, he⟩

/-- A canonical row with the same radius as a winner is itself a winner. -/
theorem winner_of_radius_eq {v : Face → Point} {k l : Fin 3}
    (hk : k ∈ winners v) (he : (certificate v l).radius = (certificate v k).radius) :
    l ∈ winners v := by
  simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  intro j
  rw [he]
  exact hk j

/-- The top radius is bounded by three chart rows with two attaining rows. -/
theorem topRadius_of_chart_bounds {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (g : ∀ k, Row (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k))
    (R : ℝ) (h0 : (g 0).radius = R) (h1 : (g 1).radius = R) (h2 : (g 2).radius ≤ R) :
    topRadius v = R := by
  obtain ⟨π, H⟩ := chart_fields v hv σ g
  have hr (j : Fin 3) : (g j).radius = (certificate v (π j)).radius := (H j).choose_spec.1
  have hle (j : Fin 3) : (certificate v j).radius ≤ R := by
    have he := hr (π.symm j)
    rw [π.apply_symm_apply] at he
    generalize π.symm j = l at he
    fin_cases l
    · change (g 0).radius = (certificate v j).radius at he
      exact (he.symm.trans h0).le
    · change (g 1).radius = (certificate v j).radius at he
      exact (he.symm.trans h1).le
    · change (g 2).radius = (certificate v j).radius at he
      exact he.symm.le.trans h2
  obtain ⟨k, hk, htop⟩ := topRadius_eq_winner v
  apply le_antisymm
  · rw [← htop]
    exact hle k
  · have hm := (chart_reading v hv σ g).2 k hk 0
    rw [← htop, ← h0]
    exact hm

/-- Reindexing a weight function preserves its number of positive coordinates. -/
theorem posCount_comp (w : Face → ℝ) (τ : Equiv.Perm Face) :
    (Finset.univ.filter (fun i => 0 < w (τ i))).card =
      (Finset.univ.filter (fun i => 0 < w i)).card := by
  let S := Finset.univ.filter (fun i => 0 < w i)
  let T := Finset.univ.filter (fun i => 0 < w (τ i))
  have heq : T = S.map τ.symm.toEmbedding := by
    ext i
    simp only [T, S, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hi
      exact ⟨τ i, hi, τ.symm_apply_apply i⟩
    · rintro ⟨j, hj, rfl⟩
      simpa only [τ.apply_symm_apply] using hj
  change T.card = S.card
  rw [heq, Finset.card_map]

/-- Positive-support cardinality transports from a chart row to its canonical row. -/
theorem posCount_of_chart_fields {v : Face → Point}
    (σ : Equiv.Perm Face) (g : ∀ k, Row (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k))
    (π : Equiv.Perm (Fin 3))
    (H : ∀ k, ∃ τ : Equiv.Perm Face,
      (g k).radius = (certificate v (π k)).radius ∧
      (g k).weight = (certificate v (π k)).weight ∘ τ ∧ ∀ i,
      ‖CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k i -
          mean (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k) (g k).weight‖ =
        ‖points v (π k) (τ i) - mean (points v (π k)) (certificate v (π k)).weight‖)
    (k : Fin 3) : posCount (g k) = posCount (certificate v (π k)) := by
  obtain ⟨τ, -, hw, -⟩ := H k
  change (Finset.univ.filter (fun i => 0 < (g k).weight i)).card =
    (Finset.univ.filter (fun i => 0 < (certificate v (π k)).weight i)).card
  rw [hw]
  exact posCount_comp _ _

/-- A chart row attaining the top radius maps to a canonical winner. -/
theorem winner_of_chart_top {v : Face → Point} {k : Fin 3} (hk : k ∈ winners v)
    (htop : topRadius v = (certificate v k).radius) {R : ℝ}
    (hR : topRadius v = R) (σ : Equiv.Perm Face)
    (g : ∀ j, Row (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) j))
    {π : Equiv.Perm (Fin 3)} {j : Fin 3}
    (hg : (g j).radius = R) (he : (g j).radius = (certificate v (π j)).radius) :
    π j ∈ winners v := by
  apply winner_of_radius_eq hk
  exact he.symm.trans (hg.trans (hR.symm.trans htop))

/-- Two attaining chart rows give two canonical winners with the same support count. -/
theorem canonical_two_of_posCount {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (g : ∀ k, Row (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k))
    (R : ℝ) (h0 : (g 0).radius = R) (h1 : (g 1).radius = R) (h2 : (g 2).radius ≤ R)
    {n : ℕ} (hp : ∀ j, j = 0 ∨ j = 1 → posCount (g j) = n) :
    ∃ π : Equiv.Perm (Fin 3),
      (π 0 ∈ winners v ∧ posCount (certificate v (π 0)) = n) ∧
      (π 1 ∈ winners v ∧ posCount (certificate v (π 1)) = n) := by
  have htop := topRadius_of_chart_bounds hv σ g R h0 h1 h2
  obtain ⟨k, hk, hkR⟩ := topRadius_eq_winner v
  obtain ⟨π, H⟩ := chart_fields v hv σ g
  have hw (j : Fin 3) (hj : j = 0 ∨ j = 1) : π j ∈ winners v := by
    have he := (H j).choose_spec.1
    have hg : (g j).radius = R := by rcases hj with rfl | rfl <;> assumption
    exact winner_of_chart_top hk hkR.symm htop σ g hg he
  refine ⟨π, ⟨hw 0 (Or.inl rfl), ?_⟩, ⟨hw 1 (Or.inr rfl), ?_⟩⟩
  · rw [← posCount_of_chart_fields σ g π H 0, hp 0 (Or.inl rfl)]
  · rw [← posCount_of_chart_fields σ g π H 1, hp 1 (Or.inr rfl)]

/-- Three equal-radius chart rows give three canonical winners with the same support count. -/
theorem canonical_all_of_posCount {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (g : ∀ k, Row (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k))
    (R : ℝ) (hr : ∀ j, (g j).radius = R) {n : ℕ} (hp : ∀ j, posCount (g j) = n) :
    ∃ π : Equiv.Perm (Fin 3), ∀ j, π j ∈ winners v ∧ posCount (certificate v (π j)) = n := by
  have htop := topRadius_of_chart_bounds hv σ g R (hr 0) (hr 1) (hr 2).le
  obtain ⟨k, hk, hkR⟩ := topRadius_eq_winner v
  obtain ⟨π, H⟩ := chart_fields v hv σ g
  have hw (j : Fin 3) : π j ∈ winners v := by
    have he := (H j).choose_spec.1
    exact winner_of_chart_top hk hkR.symm htop σ g (hr j) he
  refine ⟨π, fun j => ⟨hw j, ?_⟩⟩
  rw [← posCount_of_chart_fields σ g π H j, hp j]

/-- A midpoint-enclosed partition row has exactly two positive weights. -/
theorem pair_twoSupport {X Z Y : Point}
    (hi : AffineIndependent ℝ (![0, X, Z, Y] : Face → Point))
    (hx : ‖X - (1 / 2 : ℝ) • Z‖ ≤ ‖Z‖ / 2)
    (hy : ‖Y - (1 / 2 : ℝ) • Z‖ ≤ ‖Z‖ / 2)
    (g : Row (![0, X, Z, Y] : Face → Point)) : TwoSupport g := by
  let M := (1 / 2 : ℝ) • Z
  have n0 : ‖(0 : Point) - M‖ = ‖Z‖ / 2 := by simpa [M] using half_norm Z
  have n2 : ‖Z - M‖ = ‖Z‖ / 2 := by
    rw [show Z - M = M by dsimp [M]; module]
    exact half_norm Z
  have E : CumulativeOrders.Encloses (![0, X, Z, Y] : Face → Point) M (‖Z‖ / 2) := by
    intro i
    fin_cases i
    · exact n0.le
    · exact hx
    · exact n2.le
    · exact hy
  have hw := midpoint_weights_at hi g 0 2 (by decide) rfl (M := M) (R := ‖Z‖ / 2)
    (by rfl) E n0 n2
  refine ⟨0, 2, by decide, by simp [hw], by simp [hw], ?_⟩
  intro i h0 h2
  simp only [hw, h0, h2, or_self, if_false]

/-- A two-support row has exactly two positive coordinates. -/
theorem posCount_of_twoSupport {p : Face → Point} {g : Row p} (h : TwoSupport g) :
    posCount g = 2 := by
  obtain ⟨i, j, hij, hpi, hpj, hz⟩ := h
  apply Finset.card_eq_two.mpr
  refine ⟨i, j, hij, ?_⟩
  ext k
  simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hk
    by_cases hki : k = i
    · subst k; simp
    by_cases hkj : k = j
    · subst k; simp
    · rw [hz k hki hkj] at hk
      exact (lt_irrefl 0 hk).elim
  · intro hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption

/-- A proper positive triangle supplies two canonical three-support winners. -/
theorem properTriangle_canonical {v : Face → Point} (hv : AffineIndependent ℝ v)
    (h : ProperTriangle v) :
    ∃ π : Equiv.Perm (Fin 3),
      (π 0 ∈ winners v ∧ posCount (certificate v (π 0)) = 3) ∧
      (π 1 ∈ winners v ∧ posCount (certificate v (π 1)) = 3) := by
  obtain ⟨σ, O, r, B, hY, hC⟩ := h
  let g := fun k => Classical.choice (row_exists (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k))
  have hi0 : AffineIndependent ℝ (![0, steps v (σ 0),
      steps v (σ 0) + steps v (σ 1), -steps v (σ 2)] : Face → Point) :=
    chart_indep_rows v hv σ 0
  have hi1 : AffineIndependent ℝ (![0, steps v (σ 0),
      steps v (σ 0) + steps v (σ 1), steps v (σ 0) + steps v (σ 1) - -steps v (σ 2)] :
      Face → Point) := chart_indep_rows v hv σ 1
  have gap := triangle_pair_gap CumulativeOrders.PlanarComparison.triangle_comparison hi0 B hY.le hC.le
    (fun k => (g k).radius) (fun k => (g k).minimum)
  apply canonical_two_of_posCount hv σ g r gap.1 gap.2.1 gap.2.2.le
  intro j hj
  rcases hj with rfl | rfl
  · exact triple_weights hi0 (g 0) B hY.le
  · exact triple_weights hi1 (g 1) B hC.le

/-- Complementary midpoint guards supply two canonical two-support winners. -/
theorem pair_canonical_of_guards {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (u : Face → Point) (hu : u = steps v ∘ σ)
    (hx : ‖u 0 - (1 / 2 : ℝ) • (u 0 + u 1)‖ ≤ ‖u 0 + u 1‖ / 2)
    (hy : ‖-u 2 - (1 / 2 : ℝ) • (u 0 + u 1)‖ ≤ ‖u 0 + u 1‖ / 2) :
    ∃ π : Equiv.Perm (Fin 3),
      (π 0 ∈ winners v ∧ posCount (certificate v (π 0)) = 2) ∧
      (π 1 ∈ winners v ∧ posCount (certificate v (π 1)) = 2) := by
  subst u
  let g := fun k => Classical.choice (row_exists (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k))
  have hi0 : AffineIndependent ℝ (![0, steps v (σ 0),
      steps v (σ 0) + steps v (σ 1), -steps v (σ 2)] : Face → Point) :=
    chart_indep_rows v hv σ 0
  have hi1 : AffineIndependent ℝ (![0, steps v (σ 0),
      steps v (σ 0) + steps v (σ 1), steps v (σ 0) + steps v (σ 1) - -steps v (σ 2)] :
      Face → Point) := chart_indep_rows v hv σ 1
  have hy' : ‖steps v (σ 0) + steps v (σ 1) - -steps v (σ 2) -
      (1 / 2 : ℝ) • (steps v (σ 0) + steps v (σ 1))‖ ≤
      ‖steps v (σ 0) + steps v (σ 1)‖ / 2 := by
    rw [show steps v (σ 0) + steps v (σ 1) - -steps v (σ 2) -
      (1 / 2 : ℝ) • (steps v (σ 0) + steps v (σ 1)) =
      -(-steps v (σ 2) - (1 / 2 : ℝ) • (steps v (σ 0) + steps v (σ 1))) by module,
      norm_neg]
    exact hy
  have h0 := midpoint_fields hx hy (g 0)
  have h1 := midpoint_fields hx hy' (g 1)
  have h2 := diameter_gap_physical CumulativeOrders.PlanarComparison.diameter_comparison hi0 hx hy (g 2).minimum
  apply canonical_two_of_posCount hv σ g _ h0.1 h1.1 h2.le
  intro j hj
  rcases hj with rfl | rfl
  · exact posCount_of_twoSupport (pair_twoSupport hi0 hx hy (g 0))
  · exact posCount_of_twoSupport (pair_twoSupport hi1 hx hy' (g 1))

/-- A singleton diameter encloses every cumulative order in its midpoint ball. -/
theorem singleton_midpoint_encloses {u : Face → Point}
    (hu : u 0 + u 1 + u 2 + u 3 = 0) (k : Fin 3)
    (hb : excess (u 0) (u (cycleFaces k 1)) ≤ 0)
    (hc : excess (u 0) (u (cycleFaces k 3)) ≤ 0) :
    CumulativeOrders.Encloses (CumulativeOrders.cumulativeOrdersOfSteps u k) ((1 / 2 : ℝ) • u 0) (‖u 0‖ / 2) := by
  have n0 : ‖(0 : Point) - (1 / 2 : ℝ) • u 0‖ = ‖u 0‖ / 2 := by
    simpa using half_norm (u 0)
  have n1 : ‖u 0 - (1 / 2 : ℝ) • u 0‖ = ‖u 0‖ / 2 := by
    rw [show u 0 - (1 / 2 : ℝ) • u 0 = (1 / 2 : ℝ) • u 0 by module]
    exact half_norm (u 0)
  have h3 : u 0 + u 1 + u 2 = -u 3 := by
    calc
      u 0 + u 1 + u 2 = (u 0 + u 1 + u 2 + u 3) - u 3 := by abel
      _ = -u 3 := by rw [hu]; simp
  have hlast1 : CumulativeOrders.cumulativeOrdersOfSteps u 1 3 = -u 3 := by
    simp [CumulativeOrders.cumulativeOrdersOfSteps, CumulativeOrders.cumulativeOrders, Matrix.cons_val, h3, sub_neg_eq_add]
  have hlast2 : CumulativeOrders.cumulativeOrdersOfSteps u 2 3 = -u 3 := by
    simp [CumulativeOrders.cumulativeOrdersOfSteps, CumulativeOrders.cumulativeOrders, Matrix.cons_val, h3, sub_neg_eq_add]
  have hmid2 : CumulativeOrders.cumulativeOrdersOfSteps u 2 2 = u 0 + u 2 := by
    simp [CumulativeOrders.cumulativeOrdersOfSteps, CumulativeOrders.cumulativeOrders, Matrix.cons_val, sub_neg_eq_add]
  intro i
  fin_cases k
  · fin_cases i
    · exact n0.le
    · exact n1.le
    · exact (neighbor_excess (u 0) (u 1)).1.mpr hb
    · exact (neighbor_excess (u 0) (u 2)).2.1.mpr hc
  · fin_cases i
    · exact n0.le
    · exact n1.le
    · exact (neighbor_excess (u 0) (u 1)).1.mpr hb
    · simp only [Fin.reduceFinMk]
      rw [hlast1]
      exact (neighbor_excess (u 0) (u 3)).2.1.mpr hc
  · fin_cases i
    · exact n0.le
    · exact n1.le
    · simp only [Fin.reduceFinMk]
      rw [hmid2]
      exact (neighbor_excess (u 0) (u 2)).1.mpr hb
    · simp only [Fin.reduceFinMk]
      rw [hlast2]
      exact (neighbor_excess (u 0) (u 3)).2.1.mpr hc

/-- Every cumulative row starts at the origin. -/
private theorem row_zero (u : Face → Point) (k : Fin 3) :
    CumulativeOrders.cumulativeOrdersOfSteps u k 0 = 0 := by
  fin_cases k <;> rfl

/-- The second vertex of every cumulative row is the first step. -/
private theorem row_one (u : Face → Point) (k : Fin 3) :
    CumulativeOrders.cumulativeOrdersOfSteps u k 1 = u 0 := by
  fin_cases k <;> rfl

/-- A midpoint-enclosed cumulative row has exactly the singleton half-length radius. -/
theorem singleton_radius_of_encloses {u : Face → Point} {k : Fin 3}
    (g : Row (CumulativeOrders.cumulativeOrdersOfSteps u k))
    (E : CumulativeOrders.Encloses (CumulativeOrders.cumulativeOrdersOfSteps u k) ((1 / 2 : ℝ) • u 0) (‖u 0‖ / 2)) :
    g.radius = ‖u 0‖ / 2 := by
  have h0 := g.encloses 0
  have h1 := g.encloses 1
  rw [row_zero] at h0
  rw [row_one] at h1
  have hr : g.radius ≤ ‖u 0‖ / 2 := g.minimum.2 _ _ E
  exact (antipodes_pin h0 h1 hr).1

/-- Singleton midpoint guards give a two-support certificate. -/
theorem singleton_twoSupport_of_steps {u : Face → Point}
    (hu : u 0 + u 1 + u 2 + u 3 = 0) (k : Fin 3)
    (hi : AffineIndependent ℝ (CumulativeOrders.cumulativeOrdersOfSteps u k))
    (g : Row (CumulativeOrders.cumulativeOrdersOfSteps u k))
    (hb : excess (u 0) (u (cycleFaces k 1)) ≤ 0)
    (hc : excess (u 0) (u (cycleFaces k 3)) ≤ 0) : TwoSupport g := by
  let M := (1 / 2 : ℝ) • u 0
  have n0 : ‖(0 : Point) - M‖ = ‖u 0‖ / 2 := by simpa [M] using half_norm (u 0)
  have n1 : ‖u 0 - M‖ = ‖u 0‖ / 2 := by
    rw [show u 0 - M = M by dsimp [M]; module]
    exact half_norm (u 0)
  have E := singleton_midpoint_encloses hu k hb hc
  let z : Face → ℝ := fun i => if i = 0 ∨ i = 1 then 1 / 2 else 0
  have hz : ∑ i, z i = 1 := by simp +decide [z, Fin.sum_univ_four]; norm_num
  have hmean : mean (CumulativeOrders.cumulativeOrdersOfSteps u k) z = M := by
    unfold mean
    fin_cases k <;> simp [CumulativeOrders.cumulativeOrdersOfSteps, CumulativeOrders.cumulativeOrders,
      Matrix.cons_val, z, M, Fin.sum_univ_four]
  let b : Row (CumulativeOrders.cumulativeOrdersOfSteps u k) := {
    weight := z
    simplex := ⟨by
      intro i
      fin_cases i <;> simp [z]
    , hz⟩
    radius := ‖u 0‖ / 2
    encloses := by rw [hmean]; exact E
    touches := by
      intro i hi
      rw [hmean]
      by_cases h0 : i = 0
      · rw [h0, row_zero]
        exact n0
      by_cases h1 : i = 1
      · rw [h1, row_one]
        exact n1
      simp [z, h0, h1] at hi }
  have hw := g.weight_eq hi b
  refine ⟨0, 1, by decide, ?_, ?_, ?_⟩
  · rw [hw]
    change 0 < z 0
    norm_num [z]
  · rw [hw]
    change 0 < z 1
    norm_num [z]
  · intro i h0 h1
    rw [hw]
    change z i = 0
    simp [z, h0, h1]

/-- Guards at the three remaining faces give the guards of every cyclic row. -/
private theorem guards_cycle {w : Face → Point}
    (he : ∀ i : Fin 3, excess (w 0) (w i.succ) ≤ 0) (k : Fin 3) :
    excess (w 0) (w (cycleFaces k 1)) ≤ 0 ∧ excess (w 0) (w (cycleFaces k 3)) ≤ 0 := by
  have h : ∀ k : Fin 3, ∃ i j : Fin 3, cycleFaces k 1 = i.succ ∧ cycleFaces k 3 = j.succ := by
    decide
  obtain ⟨i, j, hi, hj⟩ := h k
  rw [hi, hj]
  exact ⟨he i, he j⟩

/-- Under the singleton guards every cumulative row has the half-length radius and exactly
two positive weights. -/
private theorem singleton_rows {u : Face → Point} (hu : u 0 + u 1 + u 2 + u 3 = 0)
    (he : ∀ i : Fin 3, excess (u 0) (u i.succ) ≤ 0)
    (hi : ∀ k, AffineIndependent ℝ (CumulativeOrders.cumulativeOrdersOfSteps u k))
    (g : ∀ k, Row (CumulativeOrders.cumulativeOrdersOfSteps u k)) (k : Fin 3) :
    (g k).radius = ‖u 0‖ / 2 ∧ posCount (g k) = 2 := by
  obtain ⟨hb, hc⟩ := guards_cycle he k
  exact ⟨singleton_radius_of_encloses (g k) (singleton_midpoint_encloses hu k hb hc),
    posCount_of_twoSupport (singleton_twoSupport_of_steps hu k (hi k) (g k) hb hc)⟩

/-- Singleton midpoint guards supply three canonical two-support winners. -/
theorem singleton_canonical_of_guards {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (u : Face → Point) (hu : u = steps v ∘ σ)
    (he : ∀ i : Fin 3, excess (u 0) (u i.succ) ≤ 0) :
    ∃ π : Equiv.Perm (Fin 3), ∀ j, π j ∈ winners v ∧ posCount (certificate v (π j)) = 2 := by
  have hbal : u 0 + u 1 + u 2 + u 3 = 0 := by
    rw [hu]
    exact relabel_balance v σ
  have hi : ∀ k, AffineIndependent ℝ (CumulativeOrders.cumulativeOrdersOfSteps u k) := by
    rw [hu]
    exact chart_indep_rows v hv σ
  obtain ⟨g⟩ : Nonempty (∀ k, Row (CumulativeOrders.cumulativeOrdersOfSteps u k)) :=
    ⟨fun k => Classical.choice (row_exists (CumulativeOrders.cumulativeOrdersOfSteps u k))⟩
  have h := singleton_rows hbal he hi g
  generalize ‖u 0‖ / 2 = R at h
  clear he hbal hi
  subst hu
  exact canonical_all_of_posCount hv σ g R (fun k => (h k).1) (fun k => (h k).2)

end HearingTetrahedra.ContactTypes
