import HearingTetrahedra.ContactTypes.Triangles

/-!
# Complementary diameters and the normalized comparison

The strict comparison takes the attained minimum of the scaled alternating row, including when
one or both insertions are inside.

Two-positive diameter charts.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths WithLp
open scoped BigOperators RealInnerProductSpace

/-- The midpoint radius is the norm of either half of the endpoint displacement. -/
theorem half_norm (Z : Point) : ‖(1/2:ℝ) • Z‖=‖Z‖/2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]; ring

/-- The comparison without normalization follows from the normalized one after a dilation of the four points. -/
theorem diameter_gap_physical (D : CumulativeOrders.FourDiameterComparison) {X Z Y : Point} {r : ℝ}
    (hi : AffineIndependent ℝ (![0,X,Z,Y] : Face → Point))
    (hx : ‖X-(1/2:ℝ) • Z‖≤‖Z‖/2) (hy : ‖Y-(1/2:ℝ) • Z‖≤‖Z‖/2)
    (hr : CumulativeOrders.MinimumRadius (CumulativeOrders.cumulativeOrders Z X Y 2) r) : r<‖Z‖/2 := by
  have hn : 0<‖Z‖ := norm_pos_iff.mpr (hi.injective.ne (by decide : (2:Face)≠0))
  let c := ‖Z‖⁻¹
  have hc : 0<c := inv_pos.mpr hn
  have unit : c*‖Z‖=1 := inv_mul_cancel₀ hn.ne'
  have nZ : ‖c • Z‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,unit]
  let f : Point →ₗ[ℝ] Point := c • LinearMap.id
  have fi : Function.Injective f.toAffineMap := by
    intro x y he
    change c • x = c • y at he
    have := congrArg (fun p : Point => c⁻¹ • p) he
    simpa only [smul_smul,inv_mul_cancel₀ hc.ne',one_smul] using this
  have scaled : AffineIndependent ℝ (![0,c • X,c • Z,c • Y] : Face → Point) := by
    have eqf : f.toAffineMap ∘ (![0,X,Z,Y] : Face → Point) = ![0,c • X,c • Z,c • Y] := by
      funext i
      fin_cases i <;> simp [f,Function.comp_apply,Matrix.cons_val]
    rw [←eqf]
    exact hi.map' f.toAffineMap fi
  have test (U : Point) (hU : ‖U-(1/2:ℝ) • Z‖≤‖Z‖/2) :
      ‖c • U-(1/2:ℝ) • (c • Z)‖ ≤ 1/2 := by
    rw [smul_comm (1/2:ℝ) c Z,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    calc _ ≤ c*(‖Z‖/2) := mul_le_mul_of_nonneg_left hU hc.le
         _ = 1/2 := by rw [←mul_div_assoc,unit]
  have e : (fun i => c • CumulativeOrders.cumulativeOrders Z X Y 2 i) = CumulativeOrders.cumulativeOrders (c • Z) (c • X) (c • Y) 2 := by
    funext i; fin_cases i <;> simp [CumulativeOrders.cumulativeOrders,smul_sub,Matrix.cons_val]
  have H := D _ _ _ _ nZ scaled (test X hx) (test Y hy) (e ▸ hr.smul_pos hc)
  by_contra! hf
  have hh := mul_le_mul_of_nonneg_left hf hc.le
  rw [←mul_div_assoc,unit] at hh
  exact (not_lt_of_ge hh) H

/-- Four vertices in a midpoint ball with the two diametrical endpoints give
midpoint weights, even when the other two points touch. -/
theorem midpoint_fields {X Z Y : Point} (hx : ‖X-(1/2:ℝ) • Z‖≤‖Z‖/2)
    (hy : ‖Y-(1/2:ℝ) • Z‖≤‖Z‖/2) (g : Row (![0,X,Z,Y] : Face → Point)) :
    g.radius=‖Z‖/2 ∧ mean (![0,X,Z,Y] : Face → Point) g.weight=(1/2:ℝ) • Z := by
  let M := (1/2:ℝ) • Z
  have n0 : ‖(0:Point)-M‖=‖Z‖/2 := by simpa [M] using half_norm Z
  have n2 : ‖Z-M‖=‖Z‖/2 := by
    rw [show Z-M=M by dsimp [M]; module]; exact half_norm Z
  have encl : CumulativeOrders.Encloses (![0,X,Z,Y] : Face → Point) M (‖Z‖/2) := by
    intro i; fin_cases i
    · exact n0.le
    · exact hx
    · exact n2.le
    · exact hy
  have lo : ‖Z‖ ≤ g.radius+g.radius := by
    let C := mean (![0,X,Z,Y] : Face → Point) g.weight
    have he := norm_sub_le (Z-C) (0-C)
    rw [sub_sub_sub_cancel_right,sub_zero] at he
    exact he.trans (add_le_add (g.encloses 2) (g.encloses 0))
  have upper := g.minimum.2 M _ encl
  have eqr : g.radius=‖Z‖/2 := by linarith
  exact ⟨eqr,g.center_eq (eqr.symm ▸ encl)⟩

/-- The four-on-sphere test in a saturated-or-unsaturated partition chart.
Both grouped rows have the same two excesses. -/
theorem pair_reading (D : CumulativeOrders.FourDiameterComparison) {X Z Y : Point}
    (hi : AffineIndependent ℝ (![0,X,Z,Y] : Face → Point))
    (hx : ‖X-(1/2:ℝ) • Z‖≤‖Z‖/2) (hy : ‖Y-(1/2:ℝ) • Z‖≤‖Z‖/2)
    (g : ∀ k, Row (CumulativeOrders.cumulativeOrders Z X Y k)) :
    FullAtMax (CumulativeOrders.cumulativeOrders Z X Y) g ↔
      ‖X-(1/2:ℝ) • Z‖=‖Z‖/2 ∧ ‖Y-(1/2:ℝ) • Z‖=‖Z‖/2 := by
  let M := (1/2:ℝ) • Z
  have sy : ‖(Z-Y)-M‖=‖Y-M‖ := by
    rw [show (Z-Y)-M=-(Y-M) by dsimp [M]; module,norm_neg]
  obtain ⟨r0,c0⟩ := midpoint_fields hx hy (g 0)
  obtain ⟨r1,c1⟩ := midpoint_fields hx (sy.trans_le hy) (g 1)
  have r2 := diameter_gap_physical D hi hx hy (g 2).minimum
  constructor
  · rintro ⟨k,hm,hp⟩
    fin_cases k
    · have hX := hp 1
      have hY := hp 3
      change ‖X-mean (![0,X,Z,Y] : Face → Point) (g 0).weight‖=(g 0).radius at hX
      change ‖Y-mean (![0,X,Z,Y] : Face → Point) (g 0).weight‖=(g 0).radius at hY
      rw [c0,r0] at hX hY
      exact ⟨hX,hY⟩
    · have hX := hp 1
      have h3 := hp 3
      change ‖X-mean (![0,X,Z,Z-Y] : Face → Point) (g 1).weight‖=(g 1).radius at hX
      change ‖Z-Y-mean (![0,X,Z,Z-Y] : Face → Point) (g 1).weight‖=(g 1).radius at h3
      rw [c1,r1] at hX h3
      exact ⟨hX,sy.symm.trans h3⟩
    · have hh := hm 0
      change (g 0).radius ≤ (g 2).radius at hh
      linarith
  · rintro ⟨H,K⟩
    refine ⟨0,?_,?_⟩
    · intro i
      fin_cases i <;> simp_all
      all_goals exact r2.le
    · intro i
      change ‖(![0,X,Z,Y] : Face → Point) i - mean (![0,X,Z,Y] : Face → Point) (g 0).weight‖=(g 0).radius
      rw [c0,r0]
      fin_cases i
      · simpa using half_norm Z
      · exact H
      · change ‖Z-M‖=‖Z‖/2
        rw [show Z-M=M by dsimp [M]; module]
        exact half_norm Z
      · exact K

/-- Inverse transfer of either partition predicate to a full winner. -/
theorem Pair.four_on {v : Face → Point} (hv : AffineIndependent ℝ v)
    (D : CumulativeOrders.FourDiameterComparison) {zero : Bool} (h : Pair v zero) : FourOn v := by
  classical
  obtain ⟨σ,hx,hy,_⟩ := h
  let g := fun i => Classical.choice (row_exists (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) i))
  apply (chart_reading v hv σ g).1.mpr
  exact (pair_reading D (areaChart_independent v hv σ) hx.le hy.le g).mpr ⟨hx,hy⟩

/-- A normalized diagonal support produces either the zero or the nonzero
numerator label without presupposing a particular four-contact witness. -/
theorem pair_of_midpoint {v : Face → Point} (hv : AffineIndependent ℝ v)
    (D : CumulativeOrders.FourDiameterComparison) (h : FourOn v) (σ : Equiv.Perm Face)
    (w : Row (supportChart (steps v) σ))
    (hM : mean (supportChart (steps v) σ) w.weight=(1/2:ℝ) • supportChart (steps v) σ 2)
    (hr : w.radius=‖supportChart (steps v) σ 2‖/2) :
    Pair v true ∨ Pair v false := by
  classical
  let g := fun i => Classical.choice (row_exists (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) i))
  have hx := w.encloses 1; have hy := w.encloses 3
  rw [hM,hr] at hx hy
  have H := (pair_reading D (areaChart_independent v hv σ) hx hy g).mp
    ((chart_reading v hv σ g).1.mp h)
  by_cases z : numerator (supportChart (steps v) σ)=0
  · exact Or.inl ⟨σ,H.1,H.2,iff_of_true z rfl⟩
  · exact Or.inr ⟨σ,H.1,H.2,iff_of_false z (by decide)⟩

end HearingTetrahedra.ContactTypes
