import HearingTetrahedra.ContactTypes.LowContactCases
import HearingTetrahedra.ContactRate.Scale

/-!
# The contact count of the five low-contact geometries

The largest number of sphere contacts among the maximizing orders, which
governs the growth of the bridge moments, is two for a strict diameter and
three for the other three geometries.
-/

noncomputable section

namespace HearingTetrahedra.LowContactGerm

open TetraGram CumulativeOrders ContactTypes FourFacePaths WithLp ContactRate
open scoped RealInnerProductSpace

/-- The growth count is the largest contact count of a maximizing order. -/
theorem winningContactCount_eq {v : Face → Point} (hv : AffineIndependent ℝ v) :
    winningContactCount v = (winners v).sup (contactCount v) := by
  unfold winningContactCount
  apply Finset.sup_congr rfl
  intro k _
  unfold rowContacts contactCount contactSet
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_filter, radialSlack_eq_zero_iff v hv]

/-- The rows of a relabelled chart have the radii and contact counts of the canonical rows. -/
private theorem chart_counts {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (g : ∀ k, Row (cumulativeOrdersOfSteps (steps v ∘ σ) k)) :
    ∃ π : Equiv.Perm (Fin 3), ∀ k, (g k).radius = (certificate v (π k)).radius ∧
      rowContactCount (g k) = contactCount v (π k) := by
  classical
  obtain ⟨π, H⟩ := chart_fields v hv σ g
  refine ⟨π, fun k => ?_⟩
  obtain ⟨τ, hr, -, hn⟩ := H k
  refine ⟨hr, ?_⟩
  rw [contactCount_eq_rowContactCount]
  unfold rowContactCount
  refine Finset.card_equiv τ fun i => ?_
  rw [Finset.mem_filter, Finset.mem_filter, hn i, hr]
  simp only [Finset.mem_univ, true_and]

/-- Contacts of a row with a diameter between its first and third point. -/
private theorem pair_count {X Z Y : Point} (hx : ‖X - (1 / 2 : ℝ) • Z‖ ≤ ‖Z‖ / 2)
    (hy : ‖Y - (1 / 2 : ℝ) • Z‖ ≤ ‖Z‖ / 2) (g : Row (![0, X, Z, Y] : Face → Point)) :
    (‖X - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2 ∨ ‖Y - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2 →
      3 ≤ rowContactCount g) ∧
    (‖X - (1 / 2 : ℝ) • Z‖ ≠ ‖Z‖ / 2 → ‖Y - (1 / 2 : ℝ) • Z‖ ≠ ‖Z‖ / 2 →
      rowContactCount g = 2) := by
  classical
  obtain ⟨hr, hm⟩ := midpoint_fields hx hy g
  have n0 : ‖(0 : Point) - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2 := by simpa using half_norm Z
  have n2 : ‖Z - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2 := by
    rw [show Z - (1 / 2 : ℝ) • Z = (1 / 2 : ℝ) • Z by module]
    exact half_norm Z
  have h : rowContactCount g = 2 + (if ‖X - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2 then 1 else 0) +
      if ‖Y - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2 then 1 else 0 := by
    unfold rowContactCount
    rw [hm, hr, Finset.card_filter, Fin.sum_univ_four]
    change (if ‖(0 : Point) - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2 then 1 else 0) +
      (if ‖X - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2 then 1 else 0) +
      (if ‖Z - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2 then 1 else 0) +
      (if ‖Y - (1 / 2 : ℝ) • Z‖ = ‖Z‖ / 2 then 1 else 0) = _
    rw [if_pos n0, if_pos n2]
    ring
  rw [h]
  constructor
  · rintro (h | h)
    · rw [if_pos h]
      omega
    · rw [if_pos h]
      omega
  · intro h1 h2
    rw [if_neg h1, if_neg h2]

/-- The last two points of a cumulative row, in terms of its cyclic order. -/
private theorem row_tail {u : Face → Point} (hu : u 0 + u 1 + u 2 + u 3 = 0) (k : Fin 3) :
    cumulativeOrdersOfSteps u k 0 = 0 ∧ cumulativeOrdersOfSteps u k 1 = u 0 ∧
      cumulativeOrdersOfSteps u k 2 = u 0 + u (cycleFaces k 1) ∧
      cumulativeOrdersOfSteps u k 3 = -u (cycleFaces k 3) := by
  have h3 : u 0 + u 1 + u 2 = -u 3 := eq_neg_of_add_eq_zero_left hu
  fin_cases k
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [Fin.reduceFinMk]
    simp [cumulativeOrdersOfSteps, cumulativeOrders, Matrix.cons_val, h3, sub_neg_eq_add,
      cycleFaces]
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [Fin.reduceFinMk]
      simp [cumulativeOrdersOfSteps, cumulativeOrders, Matrix.cons_val, sub_neg_eq_add]
      rfl
    · simp only [Fin.reduceFinMk]
      simp [cumulativeOrdersOfSteps, cumulativeOrders, Matrix.cons_val, h3, sub_neg_eq_add]
      rfl

/-- Contacts of a row with a diameter between its first two points. -/
private theorem singleton_count {u : Face → Point} (hu : u 0 + u 1 + u 2 + u 3 = 0) (k : Fin 3)
    (hb : excess (u 0) (u (cycleFaces k 1)) ≤ 0) (hc : excess (u 0) (u (cycleFaces k 3)) ≤ 0)
    (g : Row (cumulativeOrdersOfSteps u k)) :
    g.radius = ‖u 0‖ / 2 ∧
    (excess (u 0) (u (cycleFaces k 1)) = 0 ∨ excess (u 0) (u (cycleFaces k 3)) = 0 →
      3 ≤ rowContactCount g) ∧
    (excess (u 0) (u (cycleFaces k 1)) ≠ 0 → excess (u 0) (u (cycleFaces k 3)) ≠ 0 →
      rowContactCount g = 2) := by
  classical
  have E := singleton_midpoint_encloses hu k hb hc
  have hr := singleton_radius_of_encloses g E
  have hm := g.center_eq (hr.symm ▸ E)
  obtain ⟨r0, r1, r2, r3⟩ := row_tail hu k
  have n0 : ‖(0 : Point) - (1 / 2 : ℝ) • u 0‖ = ‖u 0‖ / 2 := by simpa using half_norm (u 0)
  have n1 : ‖u 0 - (1 / 2 : ℝ) • u 0‖ = ‖u 0‖ / 2 := by
    rw [show u 0 - (1 / 2 : ℝ) • u 0 = (1 / 2 : ℝ) • u 0 by module]
    exact half_norm (u 0)
  have e2 := (neighbor_excess (u 0) (u (cycleFaces k 1))).2.2.1
  have e3 := (neighbor_excess (u 0) (u (cycleFaces k 3))).2.2.2
  have h : rowContactCount g = 2 + (if excess (u 0) (u (cycleFaces k 1)) = 0 then 1 else 0) +
      if excess (u 0) (u (cycleFaces k 3)) = 0 then 1 else 0 := by
    unfold rowContactCount
    rw [hm, hr, Finset.card_filter, Fin.sum_univ_four, r0, r1, r2, r3, if_pos n0, if_pos n1,
      if_congr e2 rfl rfl, if_congr e3 rfl rfl]
  refine ⟨hr, ?_, ?_⟩
  · rw [h]
    rintro (h | h)
    · rw [if_pos h]
      omega
    · rw [if_pos h]
      omega
  · intro h1 h2
    rw [h, if_neg h1, if_neg h2]

private theorem mem_winners {v : Face → Point} {k : Fin 3} :
    k ∈ winners v ↔ ∀ j, (certificate v j).radius ≤ (certificate v k).radius := by
  classical
  simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The two orders which contain the diameter of two complementary pairs are the maximizing
ones, and their extra contacts are the vanishing dots. -/
private theorem pair_winners {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (h1 : 0 ≤ ⟪steps v (σ 0), steps v (σ 1)⟫)
    (h2 : 0 ≤ ⟪steps v (σ 2), steps v (σ 3)⟫) :
    (⟪steps v (σ 0), steps v (σ 1)⟫ = 0 ∨ ⟪steps v (σ 2), steps v (σ 3)⟫ = 0 →
      ∃ k ∈ winners v, 3 ≤ contactCount v k) ∧
    (⟪steps v (σ 0), steps v (σ 1)⟫ ≠ 0 → ⟪steps v (σ 2), steps v (σ 3)⟫ ≠ 0 →
      ∀ k ∈ winners v, contactCount v k = 2) := by
  obtain ⟨X, hX⟩ : ∃ X, X = steps v (σ 0) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = steps v (σ 0) + steps v (σ 1) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = -steps v (σ 2) := ⟨_, rfl⟩
  have eZX : Z - X = steps v (σ 1) := by rw [hZ, hX]; abel
  have eZY : Z - Y = -steps v (σ 3) := by
    rw [hZ, hY, eq_neg_iff_add_eq_zero, ← relabel_balance v σ]
    abel
  have dX : ⟪X, Z - X⟫ = ⟪steps v (σ 0), steps v (σ 1)⟫ := by rw [eZX, hX]
  have dY : ⟪Y, Z - Y⟫ = ⟪steps v (σ 2), steps v (σ 3)⟫ := by rw [eZY, hY, inner_neg_neg]
  have hx := (midpoint_inner_le_iff X Z).mpr (dX ▸ h1)
  have hy := (midpoint_inner_le_iff Y Z).mpr (dY ▸ h2)
  have ex := midpoint_inner_eq_iff X Z
  have ey := midpoint_inner_eq_iff Y Z
  rw [dX] at ex
  rw [dY] at ey
  have flip : ‖Z - Y - (1 / 2 : ℝ) • Z‖ = ‖Y - (1 / 2 : ℝ) • Z‖ := by
    rw [show Z - Y - (1 / 2 : ℝ) • Z = -(Y - (1 / 2 : ℝ) • Z) by module, norm_neg]
  let g := fun k => Classical.choice (row_exists (cumulativeOrdersOfSteps (steps v ∘ σ) k))
  have row0 : cumulativeOrdersOfSteps (steps v ∘ σ) 0 = (![0, X, Z, Y] : Face → Point) := by
    rw [hX, hZ, hY]
    rfl
  have row1 : cumulativeOrdersOfSteps (steps v ∘ σ) 1 = (![0, X, Z, Z - Y] : Face → Point) := by
    rw [hX, hZ, hY]
    rfl
  have hi0 : AffineIndependent ℝ (![0, X, Z, Y] : Face → Point) :=
    row0 ▸ chart_indep_rows v hv σ 0
  have key (P : Face → Point) (W : Point) (hP : P = (![0, X, Z, W] : Face → Point))
      (hW : ‖W - (1 / 2 : ℝ) • Z‖ = ‖Y - (1 / 2 : ℝ) • Z‖) (r : Row P) :
      r.radius = ‖Z‖ / 2 ∧
      (⟪steps v (σ 0), steps v (σ 1)⟫ = 0 ∨ ⟪steps v (σ 2), steps v (σ 3)⟫ = 0 →
        3 ≤ rowContactCount r) ∧
      (⟪steps v (σ 0), steps v (σ 1)⟫ ≠ 0 → ⟪steps v (σ 2), steps v (σ 3)⟫ ≠ 0 →
        rowContactCount r = 2) := by
    subst hP
    have hw : ‖W - (1 / 2 : ℝ) • Z‖ ≤ ‖Z‖ / 2 := hW ▸ hy
    obtain ⟨c1, c2⟩ := pair_count hx hw r
    rw [hW] at c1 c2
    refine ⟨(midpoint_fields hx hw r).1, fun h => c1 (h.imp ex.mpr ey.mpr), fun h h' => ?_⟩
    exact c2 (fun e => h (ex.mp e)) fun e => h' (ey.mp e)
  obtain ⟨r0, t0, s0⟩ := key _ Y row0 rfl (g 0)
  obtain ⟨r1, t1, s1⟩ := key _ (Z - Y) row1 flip (g 1)
  have r2 : (g 2).radius < ‖Z‖ / 2 := by
    refine diameter_gap_physical PlanarComparison.diameter_comparison hi0 hx hy ?_
    have : cumulativeOrdersOfSteps (steps v ∘ σ) 2 = cumulativeOrders Z X Y 2 := by
      rw [hX, hZ, hY]
      rfl
    rw [← this]
    exact (g 2).minimum
  obtain ⟨π, H⟩ := chart_counts hv σ g
  constructor
  · intro h
    refine ⟨π 0, mem_winners.mpr fun j => ?_, (H 0).2 ▸ t0 h⟩
    rw [← (H 0).1, r0]
    have hj := (H (π.symm j)).1
    rw [π.apply_symm_apply] at hj
    rw [← hj]
    generalize π.symm j = l
    fin_cases l
    · exact r0.le
    · exact r1.le
    · exact r2.le
  · intro h h' k hk
    have hj := H (π.symm k)
    rw [π.apply_symm_apply] at hj
    have hm := mem_winners.mp hk (π 0)
    rw [← (H 0).1, r0, ← hj.1] at hm
    rw [← hj.2]
    generalize π.symm k = l at hm
    fin_cases l
    · exact s0 h h'
    · exact s1 h h'
    · exact absurd hm (not_le.mpr r2)

/-- All orders contain the diameter of a singleton, and their extra contacts are the vanishing
excesses. -/
private theorem singleton_winners {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (h : ∀ i : Fin 3, excess (steps v (σ 0)) (steps v (σ i.succ)) ≤ 0) :
    ((∃ i : Fin 3, excess (steps v (σ 0)) (steps v (σ i.succ)) = 0) →
      ∃ k ∈ winners v, 3 ≤ contactCount v k) ∧
    ((∀ i : Fin 3, excess (steps v (σ 0)) (steps v (σ i.succ)) ≠ 0) →
      ∀ k ∈ winners v, contactCount v k = 2) := by
  have hbal : (steps v ∘ σ) 0 + (steps v ∘ σ) 1 + (steps v ∘ σ) 2 + (steps v ∘ σ) 3 = 0 :=
    relabel_balance v σ
  have hcyc : ∀ k : Fin 3, ∃ i j : Fin 3, cycleFaces k 1 = i.succ ∧ cycleFaces k 3 = j.succ := by
    decide
  have hcyc' : ∀ i : Fin 3, ∃ k : Fin 3, cycleFaces k 1 = i.succ ∨ cycleFaces k 3 = i.succ := by
    decide
  let g := fun k => Classical.choice (row_exists (cumulativeOrdersOfSteps (steps v ∘ σ) k))
  have hle (k : Fin 3) : excess ((steps v ∘ σ) 0) ((steps v ∘ σ) (cycleFaces k 1)) ≤ 0 ∧
      excess ((steps v ∘ σ) 0) ((steps v ∘ σ) (cycleFaces k 3)) ≤ 0 := by
    obtain ⟨i, j, hi, hj⟩ := hcyc k
    rw [hi, hj]
    exact ⟨h i, h j⟩
  have hrow (k : Fin 3) := singleton_count hbal k (hle k).1 (hle k).2 (g k)
  obtain ⟨π, H⟩ := chart_counts hv σ g
  have hall (j : Fin 3) : (certificate v j).radius = ‖(steps v ∘ σ) 0‖ / 2 := by
    have hj := (H (π.symm j)).1
    rw [π.apply_symm_apply] at hj
    rw [← hj, (hrow _).1]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨k, hk⟩ := hcyc' i
    refine ⟨π k, mem_winners.mpr fun j => by rw [hall, hall], (H k).2 ▸ (hrow k).2.1 ?_⟩
    rcases hk with hk | hk <;> rw [hk]
    · exact Or.inl hi
    · exact Or.inr hi
  · intro hne k _
    have hj := (H (π.symm k)).2
    rw [π.apply_symm_apply] at hj
    rw [← hj]
    obtain ⟨i, j, hi, hj⟩ := hcyc (π.symm k)
    apply (hrow _).2.2
    · rw [hi]
      exact hne i
    · rw [hj]
      exact hne j

/-- **The contact count of a low-contact geometry.** -/
theorem winningContactCount_of_label {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hn : ¬ FourOn v) {l : LowContactLabel} (hl : l.Holds v) :
    winningContactCount v = l.support := by
  rw [winningContactCount_eq hv]
  have two (h : ∀ k ∈ winners v, contactCount v k = 2) :
      (winners v).sup (contactCount v) = 2 := by
    obtain ⟨k, hk⟩ := winners_nonempty v
    exact le_antisymm (Finset.sup_le fun k hk => (h k hk).le)
      ((h k hk).ge.trans (Finset.le_sup (f := contactCount v) hk))
  have three (h : ∃ k ∈ winners v, 3 ≤ contactCount v k) :
      (winners v).sup (contactCount v) = 3 := by
    obtain ⟨k, hk, h3⟩ := h
    refine le_antisymm (Finset.sup_le fun k hk => ?_)
      (h3.trans (Finset.le_sup (f := contactCount v) hk))
    rcases winner_contact_two_or_three hv hn hk with h | h <;> omega
  cases l with
  | pairDiameter =>
    obtain ⟨σ, h1, h2⟩ := hl
    exact two ((pair_winners hv σ h1.le h2.le).2 h1.ne' h2.ne')
  | singletonDiameter =>
    obtain ⟨σ, h⟩ := hl
    exact two ((singleton_winners hv σ fun i => (h i).le).2 fun i => (h i).ne)
  | properTriangle =>
    obtain ⟨π, ⟨hw, hp⟩, -⟩ := properTriangle_canonical hv hl
    exact three ⟨π 0, hw, hp.ge.trans (posCount_le_contactCount v (π 0))⟩
  | singletonOneContact =>
    obtain ⟨σ, h, i, hi, -⟩ := hl
    exact three ((singleton_winners hv σ h).1 ⟨i, hi⟩)
  | pairOneZero =>
    obtain ⟨σ, h | h⟩ := hl
    · exact three ((pair_winners hv σ h.1.ge h.2.le).1 (Or.inl h.1))
    · exact three ((pair_winners hv σ h.1.le h.2.ge).1 (Or.inr h.2))

end HearingTetrahedra.LowContactGerm
