import HearingTetrahedra.ContactTypes.NegativePairings

/-!
# The sign graph of a tied strict four-contact configuration

For four balanced steps, the graph of nonnegative off-diagonal inner products has no vertex of
degree three. A matching gives a complementary diameter, a triangle gives a singleton diameter,
and a two-edge path gives the explicit path-chart exclusion. The remaining single edge is
excluded by the direct Crelle sign on any two tied strict orders.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths WithLp CumulativeOrders.AltitudeOrders
open scoped BigOperators RealInnerProductSpace

/-- Reversing the two nonbase neighbors preserves a positive ball. -/
private theorem positiveBall_reverse_neighbors {a b c O : Point} {r : ℝ}
    (h : CumulativeOrders.PositiveBall (adjacentRow a b c) O r) :
    CumulativeOrders.PositiveBall (![0, a, a + c, -b] : Face → Point) ((-1 : ℝ) • O + a) r := by
  let τ : Equiv.Perm Face := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
  have hQ : ∀ i, (![0, a, a + c, -b] : Face → Point) i =
      (-1 : ℝ) • adjacentRow a b c (τ i) + a := by
    intro i
    fin_cases i <;>
      simp [τ, adjacentRow, Equiv.swap_apply_def, Matrix.cons_val] ; abel
  exact positiveBall_signed h (by norm_num) τ hQ

/-- Reversing the two nonbase neighbors also preserves affine independence. -/
private theorem affineIndependent_reverse_neighbors {a b c : Point}
    (hi : AffineIndependent ℝ (adjacentRow a b c)) :
    AffineIndependent ℝ (![0, a, a + c, -b] : Face → Point) := by
  let e := AffineEquiv.constVSub ℝ a
  let τ : Equiv.Perm Face := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
  have hp : AffineIndependent ℝ (adjacentRow a b c ∘ τ) :=
    (affineIndependent_equiv τ).mpr hi
  have he := e.affineIndependent_iff.mpr hp
  have heq : (![0, a, a + c, -b] : Face → Point) = e ∘ (adjacentRow a b c ∘ τ) := by
    funext i
    fin_cases i <;>
      simp [e, τ, adjacentRow, Function.comp_apply, Equiv.swap_apply_def, Matrix.cons_val]
  rw [heq]
  exact he

/-- The three nonzero vertices of an affinely independent cumulative row are
linearly independent. -/
private theorem linearIndependent_cumulative {a b c : Point}
    (hi : AffineIndependent ℝ (![0, a, a + b, -c] : Face → Point)) :
    LinearIndependent ℝ (![a, a + b, -c] : Fin 3 → Point) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have he : g 0 • a + g 1 • (a + b) + g 2 • (-c) = 0 := by
    simpa +decide [Fin.sum_univ_three, Matrix.cons_val] using hg
  have hh := CumulativeOrders.PlanarComparison.independent_coeff hi (g 0) (g 1) (g 2) he
  fin_cases i <;> simp_all

/-- The Crelle numerator is twice the alternating sum of the three
complementary-pair dot products. -/
private theorem numerator_steps {a b c d : Point} (hbal : a + b + c + d = 0) :
    numerator (![0, a, a + b, -c] : Face → Point) =
      2 * (⟪a, d⟫ * ⟪b, c⟫ - ⟪a, b⟫ * ⟪c, d⟫ - ⟪a, c⟫ * ⟪b, d⟫) := by
  have hd : d = -(a + b + c) := eq_neg_of_add_eq_zero_right hbal
  rw [hd]
  simp [numerator, norm_add_sq_real, inner_add_left, inner_add_right,
    inner_neg_left, inner_neg_right, neg_add_rev, norm_neg, real_inner_comm]
  ring

/-- Two tied strict rows make their shared complementary product positive and
equate the other two complementary products. -/
private theorem tied_first_pair_products {u : Face → Point}
    (hi : ∀ k, AffineIndependent ℝ (CumulativeOrders.cumulativeOrdersOfSteps u k))
    (hbal : u 0 + u 1 + u 2 + u 3 = 0) {O U : Point} {r : ℝ}
    (h0 : CumulativeOrders.PositiveBall (CumulativeOrders.cumulativeOrdersOfSteps u 0) O r)
    (h1 : CumulativeOrders.PositiveBall (CumulativeOrders.cumulativeOrdersOfSteps u 1) U r) :
    0 < ⟪u 0, u 1⟫ * ⟪u 2, u 3⟫ ∧
      ⟪u 0, u 2⟫ * ⟪u 1, u 3⟫ = ⟪u 0, u 3⟫ * ⟪u 1, u 2⟫ := by
  have h13 : u 0 + u 1 + u 3 + u 2 = 0 := by calc
    u 0 + u 1 + u 3 + u 2 = u 0 + u 1 + u 2 + u 3 := by abel
    _ = 0 := hbal
  rw [cumulative_incident u hbal] at h0 h1
  change CumulativeOrders.PositiveBall (![0, u 0, u 0 + u 1, -u 2] : Face → Point) O r at h0
  change CumulativeOrders.PositiveBall (![0, u 0, u 0 + u 1, -u 3] : Face → Point) U r at h1
  have hl : LinearIndependent ℝ (![u 0, u 0 + u 1, -u 2] : Fin 3 → Point) := by
    have hh := hi 0
    rw [cumulative_incident u hbal] at hh
    exact linearIndependent_cumulative hh
  have h3 : u 0 + u 1 + u 2 = -u 3 := by calc
    u 0 + u 1 + u 2 = (u 0 + u 1 + u 2 + u 3) - u 3 := by abel
    _ = -u 3 := by rw [hbal]; simp
  have h1' : CumulativeOrders.PositiveBall (![0, u 0, u 0 + u 1, (u 0 + u 1) - (-u 2)] : Face → Point) U r := by
    simpa +decide [sub_neg_eq_add, h3] using h1
  have ht := StrictTie.Outward.swapped_numerator_eq_neg (u 0) (u 0 + u 1) (-u 2) O U r h0 h1' hl
  have ht' : numerator (![0, u 0, u 0 + u 1, -u 2] : Face → Point) =
      numerator (![0, u 0, u 0 + u 1, -u 3] : Face → Point) ∧
      numerator (![0, u 0, u 0 + u 1, -u 2] : Face → Point) < 0 := by
    simpa +decide [sub_neg_eq_add, h3] using ht
  have hn0 := numerator_steps (a := u 0) (b := u 1) (c := u 2) (d := u 3) hbal
  have hn1 := numerator_steps (a := u 0) (b := u 1) (c := u 3) (d := u 2) h13
  have hsum : numerator (![0, u 0, u 0 + u 1, -u 2] : Face → Point) +
      numerator (![0, u 0, u 0 + u 1, -u 3] : Face → Point) =
      -4 * (⟪u 0, u 1⟫ * ⟪u 2, u 3⟫) := by
    rw [hn0, hn1]
    simp only [real_inner_comm]
    ring
  have hneg : numerator (![0, u 0, u 0 + u 1, -u 2] : Face → Point) +
      numerator (![0, u 0, u 0 + u 1, -u 3] : Face → Point) < 0 := by
    have hn : numerator (![0, u 0, u 0 + u 1, -u 3] : Face → Point) < 0 := ht'.1 ▸ ht'.2
    exact add_neg ht'.2 hn
  have hpos : 0 < ⟪u 0, u 1⟫ * ⟪u 2, u 3⟫ := by
    nlinarith only [hsum, hneg]
  refine ⟨hpos, ?_⟩
  have heq := ht'.1
  rw [hn0, hn1] at heq
  have hc : ⟪u 3, u 2⟫ = ⟪u 2, u 3⟫ := real_inner_comm _ _
  rw [hc] at heq
  nlinarith only [heq]

/-- A nonnegative complementary matching cannot occur with two strict winners. -/
private theorem not_strictMaxCount_complementary01 {u : Face → Point}
    (hi : ∀ k, AffineIndependent ℝ (CumulativeOrders.cumulativeOrdersOfSteps u k))
    (hbal : u 0 + u 1 + u 2 + u 3 = 0) {m : ℕ} (hm : 2 ≤ m)
    (h : StrictMaxCount (CumulativeOrders.cumulativeOrdersOfSteps u) m)
    (h01 : 0 ≤ ⟪u 0, u 1⟫) (h23 : 0 ≤ ⟪u 2, u 3⟫) : False := by
  obtain ⟨r, I, hr, hc, hI, hP⟩ := h
  have hcard : 2 ≤ I.card := by omega
  have hex : ∃ k ∈ I, k ≠ 2 := by
    by_contra! hn
    have hs : I ⊆ {2} := by
      intro k hk
      exact Finset.mem_singleton.mpr (hn k hk)
    have hh := Finset.card_le_card hs
    simp only [Finset.card_singleton] at hh
    omega
  obtain ⟨k, hk, hk2⟩ := hex
  obtain ⟨O, hO⟩ := hP k hk
  have h32 : 0 ≤ ⟪u 3, u 2⟫ := by simpa +decide [real_inner_comm] using h23
  fin_cases k
  · rw [cumulative_incident u hbal] at hO
    have hi0 := hi 0
    rw [cumulative_incident u hbal] at hi0
    exact not_positiveBall_complementary hi0 hbal h01 h23 hO
  · rw [cumulative_incident u hbal] at hO
    have h32bal : u 0 + u 1 + u 3 + u 2 = 0 := by calc
      u 0 + u 1 + u 3 + u 2 = u 0 + u 1 + u 2 + u 3 := by abel
      _ = 0 := hbal
    have hi1 := hi 1
    rw [cumulative_incident u hbal] at hi1
    exact not_positiveBall_complementary hi1 h32bal h01 h32 hO
  · exact hk2 rfl

/-- A nonnegative triangle among the nonbase steps excludes every strict winner. -/
private theorem not_strictMaxCount_singleton012 {u : Face → Point}
    (hi : ∀ k, AffineIndependent ℝ (CumulativeOrders.cumulativeOrdersOfSteps u k))
    (hbal : u 0 + u 1 + u 2 + u 3 = 0) {m : ℕ} (hm : 2 ≤ m)
    (h : StrictMaxCount (CumulativeOrders.cumulativeOrdersOfSteps u) m)
    (h12 : 0 ≤ ⟪u 1, u 2⟫) (h13 : 0 ≤ ⟪u 1, u 3⟫) (h23 : 0 ≤ ⟪u 2, u 3⟫) : False := by
  obtain ⟨r, I, hr, hc, hI, hP⟩ := h
  have hcard : 2 ≤ I.card := by omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  obtain ⟨O, hO⟩ := hP k hk
  exact not_positiveBall_singleton (u := u) (O := O) (r := r k) hi hbal h12 h13 h23 k hO

/-- The two strict orders adjacent to a two-edge path are excluded by their
reversed path charts. -/
private theorem not_strictMaxCount_path {u : Face → Point}
    (hi : ∀ k, AffineIndependent ℝ (CumulativeOrders.cumulativeOrdersOfSteps u k))
    (hbal : u 0 + u 1 + u 2 + u 3 = 0) {m : ℕ} (hm : 2 ≤ m)
    (h : StrictMaxCount (CumulativeOrders.cumulativeOrdersOfSteps u) m)
    (h01 : ⟪u 0, u 1⟫ < 0) (h02 : ⟪u 0, u 2⟫ < 0) (h03 : ⟪u 0, u 3⟫ < 0)
    (h12 : 0 ≤ ⟪u 1, u 2⟫) (h13 : 0 ≤ ⟪u 1, u 3⟫) : False := by
  obtain ⟨r, I, hr, hc, hI, hP⟩ := h
  have hcard : 2 ≤ I.card := by omega
  have hex : ∃ k ∈ I, k ≠ 2 := by
    by_contra! hn
    have hs : I ⊆ {2} := by
      intro k hk
      exact Finset.mem_singleton.mpr (hn k hk)
    have hh := Finset.card_le_card hs
    simp only [Finset.card_singleton] at hh
    omega
  obtain ⟨k, hk, hk2⟩ := hex
  obtain ⟨O, hO⟩ := hP k hk
  have h13' : u 0 + u 1 + u 3 + u 2 = 0 := by calc
    u 0 + u 1 + u 3 + u 2 = u 0 + u 1 + u 2 + u 3 := by abel
    _ = 0 := hbal
  fin_cases k
  · rw [cumulative_incident u hbal] at hO
    have hr := positiveBall_reverse_neighbors hO
    have hi0 := hi 0
    rw [cumulative_incident u hbal] at hi0
    have hi0r := affineIndependent_reverse_neighbors hi0
    have h13bal : u 0 + u 1 + u 2 + u 3 = 0 := hbal
    exact not_positiveBall_path_chart (a := u 0) (x := u 1) (y := u 2) (z := u 3)
      hi0r h13bal h01 h02 h03 h12 h13 hr
  · rw [cumulative_incident u hbal] at hO
    have hr := positiveBall_reverse_neighbors hO
    have hi1 := hi 1
    rw [cumulative_incident u hbal] at hi1
    have hi1r := affineIndependent_reverse_neighbors hi1
    have hbal' : u 0 + u 1 + u 3 + u 2 = 0 := h13'
    have h23 : 0 ≤ ⟪u 1, u 3⟫ := h13
    have h22 : 0 ≤ ⟪u 1, u 2⟫ := h12
    exact not_positiveBall_path_chart (a := u 0) (x := u 1) (y := u 3) (z := u 2)
      hi1r hbal' h01 h03 h02 h23 h22 hr
  · exact hk2 rfl
/-- Balance is invariant under relabeling the four steps. -/
private theorem balance_comp {u : Face → Point}
    (hbal : u 0 + u 1 + u 2 + u 3 = 0) (σ : Equiv.Perm Face) :
    (u ∘ σ) 0 + (u ∘ σ) 1 + (u ∘ σ) 2 + (u ∘ σ) 3 = 0 := by
  have he := (Equiv.sum_comp σ u).trans (by
    simpa +decide [Fin.sum_univ_four] using hbal)
  simpa +decide [Fin.sum_univ_four, Function.comp_apply] using he

/-- No vertex of the nonnegative sign graph has degree three. -/
private theorem not_three_nonnegative_at_zero {u : Face → Point}
    (hi : AffineIndependent ℝ (CumulativeOrders.cumulativeOrdersOfSteps u 0))
    (hbal : u 0 + u 1 + u 2 + u 3 = 0)
    (h01 : 0 ≤ ⟪u 0, u 1⟫) (h02 : 0 ≤ ⟪u 0, u 2⟫) (h03 : 0 ≤ ⟪u 0, u 3⟫) : False := by
  have hu : u 0 ≠ 0 := by
    intro he
    have hh := CumulativeOrders.PlanarComparison.independent_coeff hi 1 0 0 (by simp [he])
    linarith [hh.1]
  have he := congrArg (fun v : Point => ⟪u 0, v⟫) hbal
  simp only [inner_add_right, inner_zero_right, real_inner_self_eq_norm_sq] at he
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hu)]

/-- Two strict winners force the first complementary dot to be negative. -/
private theorem strictMaxCount_zero_one_neg {u : Face → Point}
    (hi : ∀ (σ : Equiv.Perm Face) (k : Fin 3),
    AffineIndependent ℝ (CumulativeOrders.cumulativeOrdersOfSteps (u ∘ σ) k))
    (hbal : u 0 + u 1 + u 2 + u 3 = 0) {m : ℕ} (hm : 2 ≤ m)
    (h : StrictMaxCount (CumulativeOrders.cumulativeOrdersOfSteps u) m) : ⟪u 0, u 1⟫ < 0 := by
  by_contra! hn
  have hrel (σ : Equiv.Perm Face) := strictMaxCount_cumulative_relabel u hbal h σ
  have hbal' (σ : Equiv.Perm Face) := balance_comp hbal σ
  by_cases h23 : 0 ≤ ⟪u 2, u 3⟫
  · exact not_strictMaxCount_complementary01 (fun k => hi (Equiv.refl Face) k)
      hbal hm h hn h23
  have h23n : ⟪u 2, u 3⟫ < 0 := lt_of_not_ge h23
  by_cases h02 : 0 ≤ ⟪u 0, u 2⟫
  · by_cases h03 : 0 ≤ ⟪u 0, u 3⟫
    · exact not_three_nonnegative_at_zero (hi (Equiv.refl Face) 0) hbal hn h02 h03
    by_cases h12 : 0 ≤ ⟪u 1, u 2⟫
    · let σ : Equiv.Perm Face := Equiv.ofBijective ![3, 0, 1, 2]
        (Finite.injective_iff_bijective.mp (by decide))
      have e1 : 0 ≤ ⟪(u ∘ σ) 1, (u ∘ σ) 2⟫ := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply] using hn
      have e2 : 0 ≤ ⟪(u ∘ σ) 1, (u ∘ σ) 3⟫ := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply] using h02
      have e3 : 0 ≤ ⟪(u ∘ σ) 2, (u ∘ σ) 3⟫ := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply] using h12
      exact not_strictMaxCount_singleton012 (fun k => hi σ k) (hbal' σ) hm (hrel σ) e1 e2 e3
    by_cases h13 : 0 ≤ ⟪u 1, u 3⟫
    · let σ := Equiv.swap (1 : Face) 2
      have e1 : 0 ≤ ⟪(u ∘ σ) 0, (u ∘ σ) 1⟫ := by
        simpa +decide [σ, Function.comp_apply, Equiv.swap_apply_def, Matrix.cons_val] using h02
      have e2 : 0 ≤ ⟪(u ∘ σ) 2, (u ∘ σ) 3⟫ := by
        simpa +decide [σ, Function.comp_apply, Equiv.swap_apply_def, Matrix.cons_val] using h13
      exact not_strictMaxCount_complementary01 (fun k => hi σ k) (hbal' σ) hm (hrel σ) e1 e2
    · let σ : Equiv.Perm Face := Equiv.ofBijective ![3, 0, 1, 2]
        (Finite.injective_iff_bijective.mp (by decide))
      have e1 : ⟪(u ∘ σ) 0, (u ∘ σ) 1⟫ < 0 := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply,
          real_inner_comm] using lt_of_not_ge h03
      have e2 : ⟪(u ∘ σ) 0, (u ∘ σ) 2⟫ < 0 := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply,
          real_inner_comm] using lt_of_not_ge h13
      have e3 : ⟪(u ∘ σ) 0, (u ∘ σ) 3⟫ < 0 := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply,
          real_inner_comm] using h23n
      have e4 : 0 ≤ ⟪(u ∘ σ) 1, (u ∘ σ) 2⟫ := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply] using hn
      have e5 : 0 ≤ ⟪(u ∘ σ) 1, (u ∘ σ) 3⟫ := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply] using h02
      exact not_strictMaxCount_path (fun k => hi σ k) (hbal' σ) hm (hrel σ) e1 e2 e3 e4 e5
  by_cases h03 : 0 ≤ ⟪u 0, u 3⟫
  · by_cases h13 : 0 ≤ ⟪u 1, u 3⟫
    · let σ : Equiv.Perm Face := Equiv.ofBijective ![2, 0, 1, 3]
        (Finite.injective_iff_bijective.mp (by decide))
      have e1 : 0 ≤ ⟪(u ∘ σ) 1, (u ∘ σ) 2⟫ := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply] using hn
      have e2 : 0 ≤ ⟪(u ∘ σ) 1, (u ∘ σ) 3⟫ := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply] using h03
      have e3 : 0 ≤ ⟪(u ∘ σ) 2, (u ∘ σ) 3⟫ := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply] using h13
      exact not_strictMaxCount_singleton012 (fun k => hi σ k) (hbal' σ) hm (hrel σ) e1 e2 e3
    by_cases h12 : 0 ≤ ⟪u 1, u 2⟫
    · let σ := Equiv.swap (1 : Face) 3
      have e1 : 0 ≤ ⟪(u ∘ σ) 0, (u ∘ σ) 1⟫ := by
        simpa +decide [σ, Function.comp_apply, Equiv.swap_apply_def, Matrix.cons_val] using h03
      have e2 : 0 ≤ ⟪(u ∘ σ) 2, (u ∘ σ) 3⟫ := by
        simpa +decide [σ, Function.comp_apply, Equiv.swap_apply_def, Matrix.cons_val,
          real_inner_comm] using h12
      exact not_strictMaxCount_complementary01 (fun k => hi σ k) (hbal' σ) hm (hrel σ) e1 e2
    · let σ : Equiv.Perm Face := Equiv.ofBijective ![2, 0, 1, 3]
        (Finite.injective_iff_bijective.mp (by decide))
      have e1 : ⟪(u ∘ σ) 0, (u ∘ σ) 1⟫ < 0 := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply,
          real_inner_comm] using lt_of_not_ge h02
      have e2 : ⟪(u ∘ σ) 0, (u ∘ σ) 2⟫ < 0 := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply,
          real_inner_comm] using lt_of_not_ge h12
      have e3 : ⟪(u ∘ σ) 0, (u ∘ σ) 3⟫ < 0 := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply,
          real_inner_comm] using h23n
      have e4 : 0 ≤ ⟪(u ∘ σ) 1, (u ∘ σ) 2⟫ := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply] using hn
      have e5 : 0 ≤ ⟪(u ∘ σ) 1, (u ∘ σ) 3⟫ := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply] using h03
      exact not_strictMaxCount_path (fun k => hi σ k) (hbal' σ) hm (hrel σ) e1 e2 e3 e4 e5
  by_cases h12 : 0 ≤ ⟪u 1, u 2⟫
  · by_cases h13 : 0 ≤ ⟪u 1, u 3⟫
    · let σ := Equiv.swap (0 : Face) 1
      have e1 : 0 ≤ ⟪(u ∘ σ) 0, (u ∘ σ) 1⟫ := by
        simpa +decide [σ, Function.comp_apply, Equiv.swap_apply_def, Matrix.cons_val,
          real_inner_comm] using hn
      have e2 : 0 ≤ ⟪(u ∘ σ) 0, (u ∘ σ) 2⟫ := by
        simpa +decide [σ, Function.comp_apply, Equiv.swap_apply_def, Matrix.cons_val] using h12
      have e3 : 0 ≤ ⟪(u ∘ σ) 0, (u ∘ σ) 3⟫ := by
        simpa +decide [σ, Function.comp_apply, Equiv.swap_apply_def, Matrix.cons_val] using h13
      exact not_three_nonnegative_at_zero (hi σ 0) (hbal' σ) e1 e2 e3
    · let σ : Equiv.Perm Face := Equiv.ofBijective ![3, 1, 0, 2]
        (Finite.injective_iff_bijective.mp (by decide))
      have e1 : ⟪(u ∘ σ) 0, (u ∘ σ) 1⟫ < 0 := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply,
          real_inner_comm] using lt_of_not_ge h13
      have e2 : ⟪(u ∘ σ) 0, (u ∘ σ) 2⟫ < 0 := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply,
          real_inner_comm] using lt_of_not_ge h03
      have e3 : ⟪(u ∘ σ) 0, (u ∘ σ) 3⟫ < 0 := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply,
          real_inner_comm] using h23n
      have e4 : 0 ≤ ⟪(u ∘ σ) 1, (u ∘ σ) 2⟫ := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply,
          real_inner_comm] using hn
      have e5 : 0 ≤ ⟪(u ∘ σ) 1, (u ∘ σ) 3⟫ := by
        simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply,
          real_inner_comm] using h12
      exact not_strictMaxCount_path (fun k => hi σ k) (hbal' σ) hm (hrel σ) e1 e2 e3 e4 e5
  by_cases h13 : 0 ≤ ⟪u 1, u 3⟫
  · let σ : Equiv.Perm Face := Equiv.ofBijective ![2, 1, 0, 3]
      (Finite.injective_iff_bijective.mp (by decide))
    have e1 : ⟪(u ∘ σ) 0, (u ∘ σ) 1⟫ < 0 := by
      simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply,
        real_inner_comm] using lt_of_not_ge h12
    have e2 : ⟪(u ∘ σ) 0, (u ∘ σ) 2⟫ < 0 := by
      simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply,
        real_inner_comm] using lt_of_not_ge h02
    have e3 : ⟪(u ∘ σ) 0, (u ∘ σ) 3⟫ < 0 := by
      simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply,
        real_inner_comm] using h23n
    have e4 : 0 ≤ ⟪(u ∘ σ) 1, (u ∘ σ) 2⟫ := by
      simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply,
        real_inner_comm] using hn
    have e5 : 0 ≤ ⟪(u ∘ σ) 1, (u ∘ σ) 3⟫ := by
      simpa +decide [σ, Equiv.ofBijective_apply, Matrix.cons_val, Function.comp_apply,
        real_inner_comm] using h13
    exact not_strictMaxCount_path (fun k => hi σ k) (hbal' σ) hm (hrel σ) e1 e2 e3 e4 e5
  obtain ⟨r, I, hr, hc, hI, hP⟩ := h
  have hcard : 2 ≤ I.card := by omega
  have hp : (0 ∈ I ∧ 1 ∈ I) ∨ (0 ∈ I ∧ 2 ∈ I) ∨ (1 ∈ I ∧ 2 ∈ I) := by
    by_cases h0 : 0 ∈ I
    · by_cases h1 : 1 ∈ I
      · exact Or.inl ⟨h0, h1⟩
      · by_cases h2 : 2 ∈ I
        · exact Or.inr (Or.inl ⟨h0, h2⟩)
        · have he : I = {0} := by ext k; fin_cases k <;> simp_all
          rw [he] at hcard
          simp only [Finset.card_singleton] at hcard
          omega
    · by_cases h1 : 1 ∈ I
      · by_cases h2 : 2 ∈ I
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
        · have he : I = {1} := by ext k; fin_cases k <;> simp_all
          rw [he] at hcard
          simp only [Finset.card_singleton] at hcard
          omega
      · by_cases h2 : 2 ∈ I
        · have he : I = {2} := by ext k; fin_cases k <;> simp_all
          rw [he] at hcard
          simp only [Finset.card_singleton] at hcard
          omega
        · have he : I = ∅ := by ext k; fin_cases k <;> simp_all
          rw [he] at hcard
          simp only [Finset.card_empty] at hcard
          omega
  have h02n : ⟪u 0, u 2⟫ < 0 := lt_of_not_ge h02
  have h03n : ⟪u 0, u 3⟫ < 0 := lt_of_not_ge h03
  have h12n : ⟪u 1, u 2⟫ < 0 := lt_of_not_ge h12
  have h13n : ⟪u 1, u 3⟫ < 0 := lt_of_not_ge h13
  rcases hp with hp | hp | hp
  · obtain ⟨O, hO⟩ := hP 0 hp.1
    obtain ⟨U, hU⟩ := hP 1 hp.2
    have heq : r 0 = r 1 := le_antisymm ((hI 1).mp hp.2 0) ((hI 0).mp hp.1 1)
    rw [← heq] at hU
    have ht := tied_first_pair_products (fun k => hi (Equiv.refl Face) k) hbal hO hU
    have hle : ⟪u 0, u 1⟫ * ⟪u 2, u 3⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hn h23n.le
    exact (not_lt_of_ge hle) ht.1
  · obtain ⟨O, hO⟩ := hP 0 hp.1
    obtain ⟨U, hU⟩ := hP 2 hp.2
    have heq : r 0 = r 2 := le_antisymm ((hI 2).mp hp.2 0) ((hI 0).mp hp.1 2)
    rw [← heq] at hU
    let σ : Equiv.Perm Face := Equiv.swap 1 2
    let w := u ∘ σ
    have hO0 := hO
    have hU2 := hU
    rw [cumulative_incident u hbal] at hO0 hU2
    have hOr := positiveBall_reverse_neighbors hO0
    have h0w : CumulativeOrders.PositiveBall (CumulativeOrders.cumulativeOrdersOfSteps w 0) ((-1 : ℝ) • O + u 0) (r 0) := by
      rw [cumulative_incident w (hbal' σ)]
      simpa +decide [w, σ, Function.comp_apply, Equiv.swap_apply_def, Matrix.cons_val,
        incidentRows, adjacentRow] using hOr
    have h2w : CumulativeOrders.PositiveBall (CumulativeOrders.cumulativeOrdersOfSteps w 1) U (r 0) := by
      rw [cumulative_incident w (hbal' σ)]
      simpa +decide [w, σ, Function.comp_apply, Equiv.swap_apply_def, Matrix.cons_val,
        incidentRows, adjacentRow] using hU2
    have ht := tied_first_pair_products (fun k => hi σ k) (hbal' σ) h0w h2w
    have he : ⟪u 0, u 1⟫ * ⟪u 2, u 3⟫ = ⟪u 0, u 3⟫ * ⟪u 1, u 2⟫ := by
      simp +decide [σ, Function.comp_apply, Equiv.swap_apply_def, real_inner_comm] at ht
      exact ht.2
    have hle : ⟪u 0, u 1⟫ * ⟪u 2, u 3⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hn h23n.le
    have hgt : 0 < ⟪u 0, u 3⟫ * ⟪u 1, u 2⟫ := mul_pos_of_neg_of_neg h03n h12n
    nlinarith only [he, hle, hgt]
  · obtain ⟨O, hO⟩ := hP 1 hp.1
    obtain ⟨U, hU⟩ := hP 2 hp.2
    have heq : r 1 = r 2 := le_antisymm ((hI 2).mp hp.2 1) ((hI 1).mp hp.1 2)
    rw [← heq] at hU
    let σ : Equiv.Perm Face := Equiv.ofBijective ![0, 3, 1, 2]
      (Finite.injective_iff_bijective.mp (by decide))
    let w := u ∘ σ
    have hO1 := hO
    have hU2 := hU
    rw [cumulative_incident u hbal] at hO1 hU2
    have hOr := positiveBall_reverse_neighbors hO1
    have hUr := positiveBall_reverse_neighbors hU2
    have h1w : CumulativeOrders.PositiveBall (CumulativeOrders.cumulativeOrdersOfSteps w 0) ((-1 : ℝ) • O + u 0) (r 1) := by
      rw [cumulative_incident w (hbal' σ)]
      simpa +decide [w, σ, Function.comp_apply, Equiv.ofBijective_apply, Matrix.cons_val,
        incidentRows, adjacentRow] using hOr
    have h2w : CumulativeOrders.PositiveBall (CumulativeOrders.cumulativeOrdersOfSteps w 1) ((-1 : ℝ) • U + u 0) (r 1) := by
      rw [cumulative_incident w (hbal' σ)]
      simpa +decide [w, σ, Function.comp_apply, Equiv.ofBijective_apply, Matrix.cons_val,
        incidentRows, adjacentRow] using hUr
    have ht := tied_first_pair_products (fun k => hi σ k) (hbal' σ) h1w h2w
    have he : ⟪u 0, u 1⟫ * ⟪u 2, u 3⟫ = ⟪u 0, u 2⟫ * ⟪u 1, u 3⟫ := by
      simp +decide [σ, Function.comp_apply, Matrix.cons_val, real_inner_comm] at ht
      exact ht.2
    have hle : ⟪u 0, u 1⟫ * ⟪u 2, u 3⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hn h23n.le
    have hgt : 0 < ⟪u 0, u 2⟫ * ⟪u 1, u 3⟫ := mul_pos_of_neg_of_neg h02n h13n
    nlinarith only [he, hle, hgt]

/-- Every distinct pair of steps has negative inner product when at least two
unoriented orders are strict winners. -/
theorem strictMaxCount_inner_neg {u : Face → Point}
    (hi : ∀ (σ : Equiv.Perm Face) (k : Fin 3),
    AffineIndependent ℝ (CumulativeOrders.cumulativeOrdersOfSteps (u ∘ σ) k))
    (hbal : u 0 + u 1 + u 2 + u 3 = 0) {m : ℕ} (hm : 2 ≤ m)
    (h : StrictMaxCount (CumulativeOrders.cumulativeOrdersOfSteps u) m) (i j : Face) (hij : i ≠ j) :
    ⟪u i, u j⟫ < 0 := by
  let σ : Equiv.Perm Face := (Equiv.swap (0 : Face) i).trans (Equiv.swap ((Equiv.swap 0 i) 1) j)
  have hσ0 : σ 0 = i := by
    fin_cases i <;> fin_cases j <;> simp_all [σ, Equiv.swap_apply_def]
  have hσ1 : σ 1 = j := by
    fin_cases i <;> fin_cases j <;> simp_all [σ, Equiv.swap_apply_def]
  have hrel := strictMaxCount_cumulative_relabel u hbal h σ
  have hb := strictMaxCount_zero_one_neg (u := u ∘ σ) (fun τ k => by
    simpa only [Function.comp_def, Equiv.trans_apply] using hi (τ.trans σ) k)
    (balance_comp hbal σ) hm hrel
  simpa +decide [Function.comp_apply, hσ0, hσ1] using hb

/-- If at least two orders are strict maximizers, then any two different outward area vectors have a
negative inner product. -/
theorem strict_outward_inner_neg {v : Face → Point} (hv : AffineIndependent ℝ v)
    {m : ℕ} (hm : 2 ≤ m) (h : Interior v m) (i j : Face) (hij : i ≠ j) :
    ⟪steps v i, steps v j⟫ < 0 := by
  have hs : StrictMaxCount (CumulativeOrders.cumulativeOrdersOfSteps (steps v)) m :=
    (strict_iff_shapeStrictMaxCount hv m).mp h
  have hb : steps v 0 + steps v 1 + steps v 2 + steps v 3 = 0 := by
    simpa +decide [Equiv.refl_apply] using relabel_balance v (Equiv.refl Face)
  exact strictMaxCount_inner_neg (fun σ k => chart_indep_rows v hv σ k) hb hm hs i j hij

end HearingTetrahedra.ContactTypes
