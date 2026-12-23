import HearingTetrahedra.FourContactData.Core
import HearingTetrahedra.FourContactData.Multiplicity
import HearingTetrahedra.FourContactZero.RowCones

/-!
# Gaussian multiplicities of the diameter types

The minimum ball of a winning row of a diameter type has a diameter between two of the four points.  The cone
of the row is a wedge around this diameter.  The wedges of the two rows of a partition are complementary,
the three wedges of an orthogonal singleton come from a closed triangle, and the wedge of an acute singleton is
acute.

Gaussian multiplicities.
-/

noncomputable section

open Finset MeasureTheory
open HearingTetrahedra.TetraGram HearingTetrahedra.BridgeLaw HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.ContactTypes
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.FourContactZero

open BridgeGerm

/-- Space has dimension three. -/
theorem finrank_point : Module.finrank ℝ Point = 3 := finrank_euclideanSpace_fin

/-- The mass of a row is the Gaussian measure of the cone of its four points. -/
theorem coneMass_rowBall {v : Face → Point} (hv : AffineIndependent ℝ v) (k : Fin 3) :
    coneMass (rowBall v hv k) = gaussMeasure Point (rowCone (points v k) (certificate v k).weight) /
      gaussMeasure Point Set.univ := by
  have hV := volume_pos v hv
  rw [coneMass_eq_rowCone (sum_faceStep v hv) finrank_point (linearIndependent_faceStep v hv)]
  congr 1
  exact gaussMeasure_rowCone_transport (certificate v k).weight (finRotate 4)
    (inv_ne_zero (by positivity : (3 * TetraGram.volume v) ≠ 0)) 0 (orderPoint_rowOrder v hv k)

/-- The Gaussian measure of space is finite. -/
theorem gaussMeasure_point_ne_top {v : Face → Point} (hv : AffineIndependent ℝ v) :
    gaussMeasure Point Set.univ ≠ ⊤ :=
  gaussMeasure_univ_ne_top finrank_point (linearIndependent_faceStep v hv) (by
    rw [lintegral_directionWeight_faceStep v hv]
    exact ENNReal.ofReal_ne_top)

/-- The Gaussian measure of space is positive. -/
theorem gaussMeasure_point_ne_zero : gaussMeasure Point Set.univ ≠ 0 :=
  gaussMeasure_pos isOpen_univ Set.univ_nonempty

/-- **The multiplicity in relabeled coordinates.** -/
theorem coneMultiplicity_eq_chart {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ σ) k)) :
    coneMultiplicity v hv = ∑ k ∈ fullRows (cumulativeOrdersOfSteps (steps v ∘ σ)) g,
      gaussMeasure Point (rowCone (cumulativeOrdersOfSteps (steps v ∘ σ) k) (g k).weight) /
        gaussMeasure Point Set.univ := by
  classical
  obtain ⟨π, H⟩ := orderRel_perm (steps v) (relabel_balance v (Equiv.refl Face)) σ
  choose e t τ he hq using H
  have F (k) := (certificate v (π k)).reindexed_fields (g k) (points_affineIndependent v hv (π k))
    (τ k) (t k) (he k) (hq k)
  have hwin (k) : π k ∈ winners v ↔ k ∈ winSet (cumulativeOrdersOfSteps (steps v ∘ σ)) g := by
    rw [mem_winSet, winners, mem_filter]
    simp only [mem_univ, true_and, (F _).1]
    exact ⟨fun h j => h (π j), fun h j => by
      obtain ⟨i, rfl⟩ := π.surjective j
      exact h i⟩
  have hfull (k) : ContributingRow v (π k) ↔
      k ∈ fullRows (cumulativeOrdersOfSteps (steps v ∘ σ)) g := by
    rw [mem_fullRows, ← hwin, ContributingRow, (F k).1]
    refine and_congr_right fun _ => ⟨fun h i => ?_, fun h i => ?_⟩
    · exact ((F k).2.2 i).trans (h (τ k i))
    · have h1 := h ((τ k).symm i)
      rw [(F k).2.2, Equiv.apply_symm_apply] at h1
      exact h1
  have hmass (k) : gaussMeasure Point (rowCone (cumulativeOrdersOfSteps (steps v ∘ σ) k)
      (g k).weight) = gaussMeasure Point (rowCone (points v (π k)) (certificate v (π k)).weight) := by
    have he0 : e k ≠ 0 := fun h => by simpa [h] using he k
    rw [(F k).2.1]
    exact gaussMeasure_rowCone_transport _ (τ k) he0 (t k) (hq k)
  rw [coneMultiplicity, ← Equiv.sum_comp π]
  simp only [hfull, hmass, coneMass_rowBall hv]
  rw [sum_ite_mem, univ_inter]

/-- Four affinely independent points starting at the origin have independent directions. -/
theorem linearIndependent_of_row {p : Face → Point} (hp : AffineIndependent ℝ p) {D U W : Point}
    (h : ∀ x y z : ℝ, x • D + y • U + z • W = 0 → ∃ w : Face → ℝ, ∑ k, w k = 0 ∧
      ∑ k, w k • p k = 0 ∧ ((∀ k, w k = 0) → x = 0 ∧ y = 0 ∧ z = 0)) :
    LinearIndependent ℝ ![D, U, W] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  obtain ⟨w, h1, h2, h3⟩ := h (g 0) (g 1) (g 2) hg
  obtain ⟨h4, h5, h6⟩ := h3 fun k => affineIndependent_iff.mp hp univ w h1 h2 k (mem_univ k)
  intro i
  fin_cases i
  · exact h4
  · exact h5
  · exact h6

/-- The cone of a row with diameter between the first and the third point. -/
theorem rowCone_diameter {X Z Y : Point} {w : Face → ℝ} (hw : ∀ k, w k = 0 ↔ k = 1 ∨ k = 3) :
    rowCone (![0, X, Z, Y] : Face → Point) w = wedge Z X Y := by
  ext y
  constructor
  · rintro ⟨g, -, hg, rfl⟩
    refine ⟨g 2, g 1, g 3, hg 1 ((hw 1).mpr (Or.inl rfl)), hg 3 ((hw 3).mpr (Or.inr rfl)), ?_⟩
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  · rintro ⟨r, s, t, hs, ht, rfl⟩
    refine ⟨![-(r + s + t), s, r, t], ?_, fun k hk => ?_, ?_⟩
    · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · rcases (hw k).mp hk with rfl | rfl
      · exact hs
      · exact ht
    · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      module

/-- The cone of a row with diameter between the first and the second point. -/
theorem rowCone_adjacent {a b c : Point} {w : Face → ℝ} (hw : ∀ k, w k = 0 ↔ k = 2 ∨ k = 3) :
    rowCone (adjacentRow a b c) w = wedge a b (-c) := by
  ext y
  constructor
  · rintro ⟨g, -, hg, rfl⟩
    refine ⟨g 1 + g 2, g 2, g 3, hg 2 ((hw 2).mpr (Or.inl rfl)), hg 3 ((hw 3).mpr (Or.inr rfl)), ?_⟩
    simp only [adjacentRow, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    module
  · rintro ⟨r, s, t, hs, ht, rfl⟩
    refine ⟨![-(r + t), r - s, s, t], ?_, fun k hk => ?_, ?_⟩
    · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · rcases (hw k).mp hk with rfl | rfl
      · exact hs
      · exact ht
    · simp only [adjacentRow, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      module

/-- The weights of a row with diameter between the first and the third point. -/
theorem weight_diameter {X Z Y : Point} (hi : AffineIndependent ℝ (![0, X, Z, Y] : Face → Point))
    (g : Row (![0, X, Z, Y] : Face → Point)) (hx : ‖X - (1 / 2 : ℝ) • Z‖ ≤ ‖Z‖ / 2)
    (hy : ‖Y - (1 / 2 : ℝ) • Z‖ ≤ ‖Z‖ / 2) (k : Face) : g.weight k = 0 ↔ k = 1 ∨ k = 3 := by
  obtain ⟨hr, hc⟩ := midpoint_fields hx hy g
  have hen : Encloses (![0, X, Z, Y] : Face → Point) ((1 / 2 : ℝ) • Z) (‖Z‖ / 2) := by
    rw [← hc, ← hr]
    exact g.encloses
  have h0 : ‖(0 : Point) - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2 := by simpa using half_norm Z
  have h2 : ‖Z - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2 := by
    rw [show Z - (1 / 2 : ℝ) • Z = (1 / 2 : ℝ) • Z by module]
    exact half_norm Z
  rw [midpoint_weights_at hi g 0 2 (by decide) rfl rfl hen h0 h2]
  fin_cases k <;> simp

/-- The weights of a row with diameter between the first and the second point. -/
theorem weight_adjacent {a b c : Point} (hi : AffineIndependent ℝ (adjacentRow a b c))
    (g : Row (adjacentRow a b c)) (hb : excess a b ≤ 0) (hc : excess a c ≤ 0) (k : Face) :
    g.weight k = 0 ↔ k = 2 ∨ k = 3 := by
  have h0 : ‖(0 : Point) - (1 / 2 : ℝ) • a‖ = ‖a‖ / 2 := by simpa using half_norm a
  have h1 : ‖a - (1 / 2 : ℝ) • a‖ = ‖a‖ / 2 := by
    rw [show a - (1 / 2 : ℝ) • a = (1 / 2 : ℝ) • a by module]
    exact half_norm a
  have hen : Encloses (adjacentRow a b c) ((1 / 2 : ℝ) • a) (‖a‖ / 2) := by
    intro i
    fin_cases i
    · exact h0.le
    · exact h1.le
    · exact (neighbor_excess a b).1.mpr hb
    · exact (neighbor_excess a c).2.1.mpr hc
  rw [midpoint_weights_at hi g 0 1 (by decide) rfl rfl hen h0 h1]
  fin_cases k <;> simp

/-- Both rows with the diameter of a partition have four contacts. -/
theorem fullRows_partition {X Z Y : Point} (hi : ∀ k, AffineIndependent ℝ (cumulativeOrders Z X Y k))
    (hx : ‖X - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2) (hy : ‖Y - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2)
    (g : ∀ k, Row (cumulativeOrders Z X Y k)) : fullRows (cumulativeOrders Z X Y) g = {0, 1} := by
  classical
  have hy' : ‖Z - Y - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2 := by
    rw [show Z - Y - (1 / 2 : ℝ) • Z = -(Y - (1 / 2 : ℝ) • Z) by module, norm_neg, hy]
  obtain ⟨r0, c0⟩ := midpoint_fields hx.le hy.le (g 0)
  obtain ⟨r1, c1⟩ := midpoint_fields hx.le hy'.le (g 1)
  have r2 := diameter_gap_physical PlanarComparison.diameter_comparison (hi 0) hx.le hy.le
    (g 2).minimum
  have hW : winSet (cumulativeOrders Z X Y) g = {0, 1} := two_winners _ g (‖Z‖ / 2) r0 r1 r2
  have touch {U : Point} (f : Row (![0, X, Z, U] : Face → Point)) (hr : f.radius = ‖Z‖ / 2)
      (hc : mean (![0, X, Z, U] : Face → Point) f.weight = (1 / 2 : ℝ) • Z)
      (hU : ‖U - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2) (i : Face) :
      ‖(![0, X, Z, U] : Face → Point) i - mean (![0, X, Z, U] : Face → Point) f.weight‖ =
        f.radius := by
    rw [hr, hc]
    fin_cases i
    · simpa using half_norm Z
    · exact hx
    · change ‖Z - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2
      rw [show Z - (1 / 2 : ℝ) • Z = (1 / 2 : ℝ) • Z by module]
      exact half_norm Z
    · exact hU
  ext k
  rw [mem_fullRows, hW]
  refine ⟨And.left, fun hk => ⟨hk, ?_⟩⟩
  have hk' : k = 0 ∨ k = 1 := by simpa using hk
  rcases hk' with rfl | rfl
  · exact touch (g 0) r0 c0 hy
  · exact touch (g 1) r1 c1 hy'

/-- The cones of the two rows of a partition fill half of space. -/
theorem sum_rowCone_partition {X Z Y : Point}
    (hi : ∀ k, AffineIndependent ℝ (cumulativeOrders Z X Y k))
    (hx : ‖X - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2) (hy : ‖Y - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2)
    (g : ∀ k, Row (cumulativeOrders Z X Y k)) :
    2 * ∑ k ∈ fullRows (cumulativeOrders Z X Y) g,
      gaussMeasure Point (rowCone (cumulativeOrders Z X Y k) (g k).weight) =
        gaussMeasure Point Set.univ := by
  have hy' : ‖Z - Y - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2 := by
    rw [show Z - Y - (1 / 2 : ℝ) • Z = -(Y - (1 / 2 : ℝ) • Z) by module, norm_neg, hy]
  have h0 : rowCone (cumulativeOrders Z X Y 0) (g 0).weight = wedge Z X Y :=
    rowCone_diameter (weight_diameter (hi 0) (g 0) hx.le hy.le)
  have h1 : rowCone (cumulativeOrders Z X Y 1) (g 1).weight = wedge Z X (Z - Y) :=
    rowCone_diameter (weight_diameter (hi 1) (g 1) hx.le hy'.le)
  have h2 : wedge Z X (Z - Y) = wedge Z X (-Y) := by
    ext y
    constructor
    · rintro ⟨r, s, t, hs, ht, rfl⟩
      exact ⟨r + t, s, t, hs, ht, by module⟩
    · rintro ⟨r, s, t, hs, ht, rfl⟩
      exact ⟨r - t, s, t, hs, ht, by module⟩
  have hind : LinearIndependent ℝ ![Z, X, Y] := by
    refine linearIndependent_of_row (hi 0) fun x y z h =>
      ⟨![-(x + y + z), y, x, z], ?_, ?_, fun hw => ⟨hw 2, hw 1, hw 3⟩⟩
    · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · rw [← h]
      simp only [cumulativeOrders, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      module
  rw [fullRows_partition hi hx hy g, sum_pair (by decide), h0, h1, h2]
  exact two_mul_gaussMeasure_supplementary finrank_point hind

/-- **The multiplicity of the partition types.** -/
theorem multiplicitySpec_pair {v : Face → Point} (hv : AffineIndependent ℝ v) {b : Bool}
    (h : Pair v b) :
    Rigidity.MultiplicitySpec (.pair b) (coneMultiplicity v hv).toReal := by
  classical
  obtain ⟨σ, hx, hy, -⟩ := h
  let g := fun k => Classical.choice (row_exists (cumulativeOrdersOfSteps (steps v ∘ σ) k))
  have h1 : 2 * coneMultiplicity v hv = 1 := by
    rw [coneMultiplicity_eq_chart hv σ g]
    simp only [div_eq_mul_inv]
    rw [← sum_mul, ← mul_assoc]
    have h2 := sum_rowCone_partition (chart_indep_rows v hv σ) hx hy g
    refine (congrArg (· * (gaussMeasure Point Set.univ)⁻¹) h2).trans ?_
    exact ENNReal.mul_inv_cancel gaussMeasure_point_ne_zero (gaussMeasure_point_ne_top hv)
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one] at h2
  change (coneMultiplicity v hv).toReal = 1 / 2
  linarith

/-- The first three directions of a singleton diameter are independent. -/
theorem linearIndependent_adjacentRow {a b c : Point} (hi : AffineIndependent ℝ (adjacentRow a b c)) :
    LinearIndependent ℝ ![a, b, c] := by
  refine linearIndependent_of_row hi fun x y z h =>
    ⟨![z - x, x - y, y, -z], ?_, ?_, fun hw => ?_⟩
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · rw [← h]
    simp only [adjacentRow, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    module
  · have h1 : x - y = 0 := hw 1
    have h2 : y = 0 := hw 2
    have h3 : -z = 0 := hw 3
    exact ⟨by linarith, h2, by linarith⟩

/-- The cones of the three rows of an orthogonal singleton fill half of space. -/
theorem sum_rowCone_orthogonal (u : Face → Point) (hu : u 0 + u 1 + u 2 + u 3 = 0)
    {P : Fin 3 → Face → Point} (hP : P = incidentRows u) (hi : ∀ k, AffineIndependent ℝ (P k))
    (h1 : excess (u 0) (u 1) = 0) (h2 : excess (u 0) (u 2) = 0) (h3 : excess (u 0) (u 3) = 0)
    (g : ∀ k, Row (P k)) :
    2 * ∑ k ∈ fullRows P g, gaussMeasure Point (rowCone (P k) (g k).weight) =
      gaussMeasure Point Set.univ := by
  classical
  subst hP
  obtain ⟨r0, k0⟩ := adjacent_fields (g 0) h1.le h2.le
  obtain ⟨r1, k1⟩ := adjacent_fields (g 1) h1.le h3.le
  obtain ⟨r2, k2⟩ := adjacent_fields (g 2) h2.le h3.le
  have hW : winSet (incidentRows u) g = univ :=
    all_winners _ g (‖u 0‖ / 2) fun k => by fin_cases k <;> assumption
  have hF : fullRows (incidentRows u) g = univ := by
    refine eq_univ_of_forall fun k => mem_fullRows.mpr ⟨hW ▸ mem_univ k, ?_⟩
    fin_cases k
    · exact k0.mpr ⟨h1, h2⟩
    · exact k1.mpr ⟨h1, h3⟩
    · exact k2.mpr ⟨h2, h3⟩
  have c0 : rowCone (incidentRows u 0) (g 0).weight = wedge (u 0) (u 1) (-u 2) :=
    rowCone_adjacent (weight_adjacent (hi 0) (g 0) h1.le h2.le)
  have c1 : rowCone (incidentRows u 1) (g 1).weight = wedge (u 0) (u 1) (-u 3) :=
    rowCone_adjacent (weight_adjacent (hi 1) (g 1) h1.le h3.le)
  have c2 : rowCone (incidentRows u 2) (g 2).weight = wedge (u 0) (u 2) (-u 3) :=
    rowCone_adjacent (weight_adjacent (hi 2) (g 2) h2.le h3.le)
  rw [hF, Fin.sum_univ_three, c0, c1, c2]
  exact two_mul_gaussMeasure_triangle finrank_point (linearIndependent_adjacentRow (hi 0)) hu

/-- The cone of the full row of an acute singleton has less than a quarter of the measure. -/
theorem sum_rowCone_acute (u : Face → Point) (hu : u 0 + u 1 + u 2 + u 3 = 0)
    {P : Fin 3 → Face → Point} (hP : P = incidentRows u) (hi : ∀ k, AffineIndependent ℝ (P k))
    (h1 : excess (u 0) (u 1) = 0) (h2 : excess (u 0) (u 2) = 0) (h3 : excess (u 0) (u 3) < 0)
    (g : ∀ k, Row (P k)) (hfin : gaussMeasure Point Set.univ ≠ ⊤) :
    4 * ∑ k ∈ fullRows P g, gaussMeasure Point (rowCone (P k) (g k).weight) <
      gaussMeasure Point Set.univ := by
  classical
  subst hP
  obtain ⟨r0, k0⟩ := adjacent_fields (g 0) h1.le h2.le
  obtain ⟨r1, k1⟩ := adjacent_fields (g 1) h1.le h3.le
  obtain ⟨r2, k2⟩ := adjacent_fields (g 2) h2.le h3.le
  have hW : winSet (incidentRows u) g = univ :=
    all_winners _ g (‖u 0‖ / 2) fun k => by fin_cases k <;> assumption
  have hF : fullRows (incidentRows u) g = {0} := by
    ext k
    rw [mem_fullRows, hW, mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      fin_cases k
      · rfl
      · exact absurd (k1.mp h).2 h3.ne
      · exact absurd (k2.mp h).2 h3.ne
    · rintro rfl
      exact ⟨mem_univ _, k0.mpr ⟨h1, h2⟩⟩
  have c0 : rowCone (incidentRows u 0) (g 0).weight = wedge (u 0) (u 1) (-u 2) :=
    rowCone_adjacent (weight_adjacent (hi 0) (g 0) h1.le h2.le)
  have hind := linearIndependent_adjacentRow (hi 0)
  have hind' : LinearIndependent ℝ ![u 0, u 1, -u 2] := by
    rw [Fintype.linearIndependent_iff] at hind ⊢
    intro c hc
    have h4 := hind ![c 0, c 1, -c 2] (by
      rw [← hc, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_smul, smul_neg])
    intro i
    fin_cases i
    · exact h4 0
    · exact h4 1
    · exact neg_eq_zero.mp (h4 2)
  have ha : 0 < ‖u 0‖ ^ 2 := by
    have h4 : u 0 ≠ 0 := hind.ne_zero 0
    positivity
  have hu3 : u 3 = -(u 0 + u 1 + u 2) := eq_neg_of_add_eq_zero_right hu
  rw [excess] at h1 h2 h3
  have hdot : ⟪u 1, u 2⟫ < 0 := by
    have h4 : ‖u 3‖ ^ 2 + ⟪u 0, u 3⟫ = (‖u 1‖ ^ 2 + ⟪u 0, u 1⟫) + (‖u 2‖ ^ 2 + ⟪u 0, u 2⟫) +
        2 * ⟪u 1, u 2⟫ := by
      rw [hu3, norm_neg, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_neg_right]
      rw [real_inner_comm (u 0) (u 1), real_inner_comm (u 0) (u 2), real_inner_comm (u 1) (u 2)]
      ring
    linarith
  rw [hF, sum_singleton, c0]
  refine four_mul_gaussMeasure_wedge_lt hind' hfin ?_
  have h5 : ⟪u 1, u 0⟫ = -‖u 1‖ ^ 2 := by
    rw [real_inner_comm]
    linarith
  have h6 : ⟪-u 2, u 0⟫ = ‖u 2‖ ^ 2 := by
    rw [inner_neg_left, real_inner_comm]
    linarith
  rw [h5, h6, inner_neg_right]
  have h7 := mul_nonneg (sq_nonneg ‖u 1‖) (sq_nonneg ‖u 2‖)
  have h8 := mul_pos (neg_pos.mpr hdot) ha
  linarith

/-- **The multiplicity of the singleton types.** -/
theorem multiplicitySpec_singleton {v : Face → Point} (hv : AffineIndependent ℝ v) {b : Bool}
    (h : Single v b) :
    Rigidity.MultiplicitySpec (.single b) (coneMultiplicity v hv).toReal := by
  classical
  have hpos := coneMultiplicity_pos v hv (FourContactData.fourOn_of_holds hv (l := .single b) h)
  have htop := coneMultiplicity_ne_top v hv
  obtain ⟨σ, hs, h1, h2, h3⟩ := h
  let u : Face → Point := steps v ∘ σ
  let g := fun k => Classical.choice (row_exists (cumulativeOrdersOfSteps u k))
  have hu : u 0 + u 1 + u 2 + u 3 = 0 := relabel_balance v σ
  have hP := cumulative_incident u hu
  have hi := chart_indep_rows v hv σ
  have hfin := gaussMeasure_point_ne_top hv
  have hsum : coneMultiplicity v hv = (∑ k ∈ fullRows (cumulativeOrdersOfSteps u) g,
      gaussMeasure Point (rowCone (cumulativeOrdersOfSteps u k) (g k).weight)) *
        (gaussMeasure Point Set.univ)⁻¹ := by
    rw [coneMultiplicity_eq_chart hv σ g, sum_mul]
    rfl
  have hinv := ENNReal.mul_inv_cancel gaussMeasure_point_ne_zero hfin
  cases b
  · have h4 : excess (u 0) (u 3) < 0 :=
      lt_of_le_of_ne (hs 2) fun h => by simpa using h3.mp h
    have h5 := sum_rowCone_acute u hu hP hi h1 h2 h4 g hfin
    have h6 : 4 * coneMultiplicity v hv < 1 := by
      rw [hsum, ← mul_assoc, ← hinv]
      exact ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr hfin)
        (ENNReal.inv_ne_top.mpr gaussMeasure_point_ne_zero) h5
    have h7 := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (by norm_num) htop)
      ENNReal.one_ne_top).mpr h6
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one] at h7
    exact ⟨ENNReal.toReal_pos hpos.ne' htop, by linarith⟩
  · have h5 := sum_rowCone_orthogonal u hu hP hi h1 h2 (h3.mpr rfl) g
    have h6 : 2 * coneMultiplicity v hv = 1 := by
      rw [hsum, ← mul_assoc, h5, hinv]
    have h7 := congrArg ENNReal.toReal h6
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one] at h7
    change (coneMultiplicity v hv).toReal = 1 / 2
    linarith

end HearingTetrahedra.FourContactZero
