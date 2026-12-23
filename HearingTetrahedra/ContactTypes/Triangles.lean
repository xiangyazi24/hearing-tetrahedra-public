import HearingTetrahedra.ContactTypes.WeakSupportCharts
import HearingTetrahedra.ContactTypes.TwoInsertionSlack

/-!
# Reading a positive triangle on the physical winner

The two inserted points are tested independently. A fourth contact with weight zero is counted.

The chart with three positive weights and the two triangle types.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths WithLp
open scoped BigOperators RealInnerProductSpace

/-- Four contacts on one maximum amongst the three independently attained radii. -/
def FullAtMax (p : Fin 3 → Face → Point) (g : ∀ k, Row (p k)) : Prop :=
  ∃ k, (∀ j, (g j).radius≤(g k).radius) ∧
    ∀ i, ‖p k i-mean (p k) (g k).weight‖=(g k).radius

/-- FourOn and upper bounds for all three attained radii transport without
any assumptions about positivity at a losing vertex. -/
theorem chart_reading (v : Face → Point) (hv : AffineIndependent ℝ v) (σ : Equiv.Perm Face)
    (g : ∀ k, Row (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k)) :
    (FourOn v ↔ FullAtMax (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ)) g) ∧
    (∀ k ∈ winners v, ∀ j, (g j).radius ≤ (certificate v k).radius) := by
  classical
  obtain ⟨π,H⟩ := chart_fields v hv σ g
  have hr (j) : (g j).radius = (certificate v (π j)).radius := (H j).choose_spec.1
  have win (k) : k∈winners v ↔ ∀ j, (certificate v j).radius ≤ (certificate v k).radius := by
    simp [winners]
  refine ⟨⟨?_,?_⟩,fun k hk j => (hr j).trans_le ((win k).mp hk (π j))⟩
  · rintro ⟨k,hk,hp⟩
    refine ⟨π.symm k,?_,?_⟩
    · intro j
      rw [hr,hr,π.apply_symm_apply]
      exact (win k).mp hk (π j)
    · obtain ⟨τ,_,_,hd⟩ := H (π.symm k)
      intro i
      rw [hd,hr,π.apply_symm_apply]
      exact hp (τ i)
  · rintro ⟨j,hm,hp⟩
    refine ⟨π j,(win _).mpr ?_,?_⟩
    · intro k
      have e := hm (π.symm k)
      rw [hr,hr,π.apply_symm_apply] at e
      exact e
    · obtain ⟨τ,_,_,hd⟩ := H j
      intro t
      have e := hp (τ.symm t)
      rwa [hd,hr,τ.apply_symm_apply] at e

/-- A positive triangle in a closed disk of its own radius forces the
enclosing center. The auxiliary fourth vertex repeats zero with zero mass. -/
theorem triangle_pin {X Z O C : Point} {R : ℝ}
    (B : CumulativeOrders.PositiveBall (![0,X,Z] : Fin 3 → Point) O R)
    (hC : CumulativeOrders.Encloses (![0,X,Z] : Fin 3 → Point) C R) : O=C := by
  obtain ⟨hs,w,hw,hm,hO⟩ := B
  let q : Face → Point := ![0,X,Z,0]
  let u : Face → ℝ := ![w 0,w 1,w 2,0]
  have hc : mean q u=O := by
    simpa [mean,q,u,Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val] using hO
  let g : Row q := {
    weight := u
    simplex := ⟨by intro i; fin_cases i
                   · exact (hw 0).le
                   · exact (hw 1).le
                   · exact (hw 2).le
                   · exact le_rfl,
      by simpa [u,Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val] using hm⟩
    radius := R
    encloses := by
      intro i
      rw [hc]
      fin_cases i
      · exact (hs 0).le
      · exact (hs 1).le
      · exact (hs 2).le
      · exact (hs 0).le
    touches := by
      intro i _
      rw [hc]
      fin_cases i
      · exact hs 0
      · exact hs 1
      · exact hs 2
      · exact hs 0 }
  have hc' : CumulativeOrders.Encloses q C g.radius := by
    intro i
    fin_cases i
    · exact hC 0
    · exact hC 1
    · exact hC 2
    · exact hC 0
  exact hc.symm.trans (g.center_eq hc')

/-- If the radius of the chart is at most the radius of the supporting triangle, then the inserted
point lies in the ball of the triangle. -/
theorem insert_guard {X Z Y O : Point} {R : ℝ}
    (B : CumulativeOrders.PositiveBall (![0,X,Z] : Fin 3 → Point) O R)
    (g : Row (![0,X,Z,Y] : Face → Point)) (h : g.radius ≤ R) : ‖Y-O‖ ≤ R := by
  have he : CumulativeOrders.Encloses (![0,X,Z] : Fin 3 → Point)
      (mean (![0,X,Z,Y] : Face → Point) g.weight) R := by
    intro i
    fin_cases i
    · exact (g.encloses 0).trans h
    · exact (g.encloses 1).trans h
    · exact (g.encloses 2).trans h
  rw [triangle_pin B he]
  exact (g.encloses 3).trans h

/-- Full four-contact maximum iff one of the two inserted points touches; pinning and strict exclusion of the third are separate steps. -/
theorem triangle_reading (T : CumulativeOrders.FourTriangleComparison) {X Z Y O : Point} {R : ℝ}
    (hi : AffineIndependent ℝ (![0,X,Z,Y] : Face → Point))
    (B : CumulativeOrders.PositiveBall (![0,X,Z] : Fin 3 → Point) O R)
    (hY : ‖Y-O‖ ≤ R) (hC : ‖Z-Y-O‖ ≤ R)
    (g : ∀ k, Row (CumulativeOrders.cumulativeOrders Z X Y k)) :
    FullAtMax (CumulativeOrders.cumulativeOrders Z X Y) g ↔ ‖Y-O‖=R ∨ ‖Z-Y-O‖=R := by
  obtain ⟨r0,r1,r2⟩ := triangle_pair_gap T hi B hY hC _ (fun k => (g k).minimum)
  have cent {W : Point} (f : Row (![0,X,Z,W] : Face → Point))
      (hr : f.radius=R) (hW : ‖W-O‖≤R) :
      mean (![0,X,Z,W] : Face → Point) f.weight=O := by
    apply f.center_eq
    intro i
    rw [hr]
    fin_cases i
    · exact (B.1 0).le
    · exact (B.1 1).le
    · exact (B.1 2).le
    · exact hW
  have c0 := cent (g 0) r0 hY
  have c1 := cent (g 1) r1 hC
  have h₀ : (∀ i, ‖CumulativeOrders.cumulativeOrders Z X Y 0 i -
        mean (CumulativeOrders.cumulativeOrders Z X Y 0) (g 0).weight‖=(g 0).radius) ↔ ‖Y-O‖=R := by
    change (∀ j, ‖(![0,X,Z,Y] : Face → Point) j -
      mean (![0,X,Z,Y] : Face → Point) (g 0).weight‖=(g 0).radius) ↔ ‖Y-O‖=R
    rw [c0,r0]
    exact triangle_extra_iff B
  have h₁ : (∀ i, ‖CumulativeOrders.cumulativeOrders Z X Y 1 i -
        mean (CumulativeOrders.cumulativeOrders Z X Y 1) (g 1).weight‖=(g 1).radius) ↔ ‖Z-Y-O‖=R := by
    change (∀ j, ‖(![0,X,Z,Z-Y] : Face → Point) j -
      mean (![0,X,Z,Z-Y] : Face → Point) (g 1).weight‖=(g 1).radius) ↔ ‖Z-Y-O‖=R
    rw [c1,r1]
    exact triangle_extra_iff B
  constructor
  · rintro ⟨k,hw,hp⟩
    fin_cases k
    · exact Or.inl (h₀.mp hp)
    · exact Or.inr (h₁.mp hp)
    · have hh := hw 0
      change (g 0).radius ≤ (g 2).radius at hh
      linarith
  · rintro (h|h)
    · refine ⟨0,?_,h₀.mpr h⟩
      intro j
      fin_cases j <;> simp_all
      all_goals exact r2.le
    · refine ⟨1,?_,h₁.mpr h⟩
      intro j
      fin_cases j <;> simp_all
      all_goals exact r2.le

/-- If some maximizing order has exactly three positive weights and some maximizing order has four
contacts, then the type is `triangle false` or `triangle true`. -/
theorem weak_triangle_cases {v : Face → Point} (hv : AffineIndependent ℝ v)
    (T : CumulativeOrders.FourTriangleComparison) (h : FourOn v) (k : Fin 3) (hk : k∈winners v)
    (j : Face) (hz : (certificate v k).weight j=0)
    (hp : ∀ i, i≠j → 0<(certificate v k).weight i) :
    Triangle v false ∨ Triangle v true := by
  classical
  obtain ⟨σ,O,B,hY⟩ := triangle_chart_of_omission v k j hz hp
  let g := fun i => Classical.choice (row_exists (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) i))
  obtain ⟨he,hm⟩ := chart_reading v hv σ g
  have hC := insert_guard B (g 1) (hm k hk 1)
  have ht := (triangle_reading T (areaChart_independent v hv σ) B hY hC g).mp (he.mp h)
  by_cases both : ‖-steps v (σ 2)-O‖ = (certificate v k).radius ∧
      ‖(steps v (σ 0)+steps v (σ 1))- -steps v (σ 2)-O‖ = (certificate v k).radius
  · exact Or.inr ⟨σ,O,_,B,hY,hC,ht,iff_of_true both rfl⟩
  · exact Or.inl ⟨σ,O,_,B,hY,hC,ht,iff_of_false both (by decide)⟩

/-- Both triangle types have four contacts. -/
theorem Triangle.four_on {v : Face → Point} (hv : AffineIndependent ℝ v)
    (T : CumulativeOrders.FourTriangleComparison) {both : Bool} (h : Triangle v both) : FourOn v := by
  classical
  obtain ⟨σ,O,R,B,hY,hC,ht,_⟩ := h
  let g := fun i => Classical.choice (row_exists (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) i))
  apply (chart_reading v hv σ g).1.mpr
  exact (triangle_reading T (areaChart_independent v hv σ) B hY hC g).mpr ht

end HearingTetrahedra.ContactTypes
