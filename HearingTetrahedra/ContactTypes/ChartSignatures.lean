import HearingTetrahedra.ContactTypes.WinnerCounts

/-!
# Chart-local signature calculations for the weak support cases

The alternating-row radius is its attained minimum. Exact weight
counts come from the affine-unique barycentric vectors, not contact counts.
No physical face relabeling is made here: `ContactTypes.WinnerCounts` transfers the resulting
signature to the original three rows.

Chart-local signature counts.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths WithLp
open scoped BigOperators RealInnerProductSpace

/-- Exactly the two grouped rows win; the number of full rows is the
number of their independently touching insertions. -/
theorem triangle_chart_sig (T : CumulativeOrders.FourTriangleComparison)
    {X Z Y O : Point} {R : ℝ} {both : Bool}
    (hi : ∀ k, AffineIndependent ℝ (CumulativeOrders.cumulativeOrders Z X Y k))
    (B : CumulativeOrders.PositiveBall (![0,X,Z] : Fin 3 → Point) O R)
    (hY : ‖Y-O‖ ≤ R) (hC : ‖Z-Y-O‖ ≤ R)
    (ht : ‖Y-O‖=R ∨ ‖Z-Y-O‖=R)
    (hb : (‖Y-O‖=R ∧ ‖Z-Y-O‖=R) ↔ both=true)
    (g : ∀ k, Row (CumulativeOrders.cumulativeOrders Z X Y k)) :
    Sig (CumulativeOrders.cumulativeOrders Z X Y) g 3 2 (if both then 2 else 1) := by
  classical
  let P := CumulativeOrders.cumulativeOrders Z X Y
  obtain ⟨r0,r1,r2⟩ := triangle_pair_gap T (hi 0) B hY hC _ (fun k => (g k).minimum)
  have W : winSet P g = {0,1} := two_winners P g R r0 r1 r2
  have cent {U : Point} (f : Row (![0,X,Z,U] : Face → Point))
      (hr : f.radius=R) (hU : ‖U-O‖≤R) :
      mean (![0,X,Z,U] : Face → Point) f.weight=O := by
    apply f.center_eq
    intro i
    rw [hr]
    fin_cases i
    · exact (B.1 0).le
    · exact (B.1 1).le
    · exact (B.1 2).le
    · exact hU
  have c0 := cent (g 0) r0 hY
  have c1 := cent (g 1) r1 hC
  have touch0 : (0 : Fin 3) ∈ fullRows P g ↔ ‖Y-O‖=R := by
    rw [mem_fullRows,W]
    change ((0 : Fin 3) ∈ {0,1} ∧ ∀ j, ‖(![0,X,Z,Y] : Face → Point) j -
      mean (![0,X,Z,Y] : Face → Point) (g 0).weight‖=(g 0).radius) ↔ _
    rw [c0,r0]
    simpa [P,CumulativeOrders.cumulativeOrders] using (triangle_extra_iff (Y := Y) B)
  have touch1 : (1 : Fin 3) ∈ fullRows P g ↔ ‖Z-Y-O‖=R := by
    rw [mem_fullRows,W]
    change ((1 : Fin 3) ∈ {0,1} ∧ ∀ j, ‖(![0,X,Z,Z-Y] : Face → Point) j -
      mean (![0,X,Z,Z-Y] : Face → Point) (g 1).weight‖=(g 1).radius) ↔ _
    rw [c1,r1]
    simpa [P,CumulativeOrders.cumulativeOrders] using (triangle_extra_iff (Y := Z-Y) B)
  have not2 : (2 : Fin 3) ∉ fullRows P g := by
    intro h
    have hm := (mem_fullRows.mp h).1
    rw [W] at hm
    simp at hm
  refine ⟨?_,?_,?_⟩
  · intro k hk
    rw [W] at hk
    have hk' : k=0 ∨ k=1 := by simpa using hk
    rcases hk' with rfl|rfl
    · exact triple_weights (hi 0) (g 0) B hY
    · exact triple_weights (hi 1) (g 1) B hC
  · rw [W]
    simp
  · cases both
    · have hnot : ¬ (‖Y-O‖=R ∧ ‖Z-Y-O‖=R) :=
        fun H => by simpa using hb.mp H
      rcases ht with H|H
      · have K : ¬ ‖Z-Y-O‖=R := fun h => hnot ⟨H,h⟩
        have eq : fullRows P g = {0} := by
          ext k
          fin_cases k <;> simp [touch0,touch1,not2,H,K]
        rw [eq]
        simp
      · have K : ¬ ‖Y-O‖=R := fun h => hnot ⟨h,H⟩
        have eq : fullRows P g = {1} := by
          ext k
          fin_cases k <;> simp [touch0,touch1,not2,H,K]
        rw [eq]
        simp
    · have H := hb.mpr rfl
      have eq : fullRows P g = {0,1} := by
        ext k
        fin_cases k <;> simp [touch0,touch1,not2,H.1,H.2]
      rw [eq]
      simp

/-- Saturated complementary diameter chart. Both winning rows have exactly
the two half weights, and both are full even though the other weights vanish. -/
theorem pair_chart_sig (D : CumulativeOrders.FourDiameterComparison) {X Z Y : Point}
    (hi : ∀ k, AffineIndependent ℝ (CumulativeOrders.cumulativeOrders Z X Y k))
    (hx : ‖X-(1/2:ℝ) • Z‖=‖Z‖/2) (hy : ‖Y-(1/2:ℝ) • Z‖=‖Z‖/2)
    (g : ∀ k, Row (CumulativeOrders.cumulativeOrders Z X Y k)) :
    Sig (CumulativeOrders.cumulativeOrders Z X Y) g 2 2 2 := by
  classical
  let P := CumulativeOrders.cumulativeOrders Z X Y
  let M := (1/2:ℝ) • Z
  have sy : ‖(Z-Y)-M‖=‖Y-M‖ := by
    rw [show (Z-Y)-M=-(Y-M) by dsimp [M]; module,norm_neg]
  have hy' : ‖Z-Y-M‖=‖Z‖/2 := sy.trans hy
  obtain ⟨r0,c0⟩ := midpoint_fields hx.le hy.le (g 0)
  obtain ⟨r1,c1⟩ := midpoint_fields hx.le hy'.le (g 1)
  have r2 := diameter_gap_physical D (hi 0) hx.le hy.le (g 2).minimum
  have W : winSet P g = {0,1} := two_winners P g (‖Z‖/2) r0 r1 r2
  have touch {U : Point} (f : Row (![0,X,Z,U] : Face → Point))
      (hr : f.radius=‖Z‖/2) (hc : mean (![0,X,Z,U] : Face → Point) f.weight=M) (hU : ‖U-M‖=‖Z‖/2) :
      ∀ i, ‖(![0,X,Z,U] : Face → Point) i -
        mean (![0,X,Z,U] : Face → Point) f.weight‖=f.radius := by
    intro i
    rw [hr,hc]
    fin_cases i
    · simpa [M] using half_norm Z
    · exact hx
    · change ‖Z-M‖=‖Z‖/2
      rw [show Z-M=M by dsimp [M]; module]
      exact half_norm Z
    · exact hU
  have F : fullRows P g = {0,1} := by
    ext k
    rw [mem_fullRows,W]
    constructor
    · exact And.left
    · intro hk
      refine ⟨hk,?_⟩
      have H : k=0 ∨ k=1 := by simpa using hk
      rcases H with rfl|rfl
      · exact touch (g 0) r0 c0 hy
      · exact touch (g 1) r1 c1 hy'
  refine ⟨?_,?_,?_⟩
  · intro k hk
    rw [W] at hk
    have H : k=0 ∨ k=1 := by simpa using hk
    rcases H with rfl|rfl
    · exact segment02_weights (hi 0) (g 0) hx.le hy.le
    · exact segment02_weights (hi 1) (g 1) hx.le hy'.le
  · rw [W]
    simp
  · rw [F]
    simp

/-- Singleton diameter chart. All three rows win. Two zero excesses
force a full row; the third excess is precisely the distinction C versus O. -/
theorem singleton_chart_sig (u : Face → Point)
    (g : ∀ k, Row (incidentRows u k))
    (hi : ∀ k, AffineIndependent ℝ (incidentRows u k))
    {all : Bool}
    (h1 : excess (u 0) (u 1)=0) (h2 : excess (u 0) (u 2)=0)
    (h3 : excess (u 0) (u 3)≤0)
    (hAll : (excess (u 0) (u 3)=0) ↔ all=true) :
    Sig (incidentRows u) g 2 3 (if all then 3 else 1) := by
  classical
  let P := incidentRows u
  obtain ⟨r0,k0⟩ := adjacent_fields (g 0) h1.le h2.le
  obtain ⟨r1,k1⟩ := adjacent_fields (g 1) h1.le h3
  obtain ⟨r2,k2⟩ := adjacent_fields (g 2) h2.le h3
  have rad (k : Fin 3) : (g k).radius=‖u 0‖/2 := by fin_cases k <;> assumption
  have W : winSet P g = Finset.univ := all_winners P g (‖u 0‖/2) rad
  have touch0 : (0 : Fin 3) ∈ fullRows P g := by
    rw [mem_fullRows,W]
    exact ⟨Finset.mem_univ _,k0.mpr ⟨h1,h2⟩⟩
  have touch1 : (1 : Fin 3) ∈ fullRows P g ↔ excess (u 0) (u 3)=0 := by
    rw [mem_fullRows,W]
    simpa [P,incidentRows,adjacentRow,h1] using k1
  have touch2 : (2 : Fin 3) ∈ fullRows P g ↔ excess (u 0) (u 3)=0 := by
    rw [mem_fullRows,W]
    simpa [P,incidentRows,adjacentRow,h2] using k2
  refine ⟨?_,?_,?_⟩
  · intro k _
    fin_cases k
    · exact segment12_weights (hi 0) (g 0) h1.le h2.le
    · exact segment12_weights (hi 1) (g 1) h1.le h3
    · exact segment12_weights (hi 2) (g 2) h2.le h3
  · rw [W]
    simp
  · cases all
    · have H : ¬ excess (u 0) (u 3)=0 := fun h => by simpa using hAll.mp h
      have F : fullRows P g={0} := by
        ext k
        fin_cases k <;> simp [touch0,touch1,touch2,H]
      rw [F]
      simp
    · have H := hAll.mpr rfl
      have F : fullRows P g=Finset.univ := by
        ext k
        fin_cases k <;> simp [touch0,touch1,touch2,H]
      rw [F]
      simp

/-- Dependent array equality before taking the chart-local singleton signature. -/
theorem singleton_chart_sig_transport (u : Face → Point) (P : Fin 3 → Face → Point)
    (hP : P = incidentRows u) (g : ∀ k, Row (P k))
    (hi : ∀ k, AffineIndependent ℝ (P k))
    {all : Bool}
    (h1 : excess (u 0) (u 1)=0) (h2 : excess (u 0) (u 2)=0)
    (h3 : excess (u 0) (u 3)≤0)
    (hAll : (excess (u 0) (u 3)=0) ↔ all=true) :
    Sig P g 2 3 (if all then 3 else 1) := by
  subst P
  exact singleton_chart_sig u g hi h1 h2 h3 hAll

end HearingTetrahedra.ContactTypes
