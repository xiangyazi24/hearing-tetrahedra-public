import HearingTetrahedra.ContactTypes.SupportCharts

/-!
# Orbit of the three cumulative rows under arbitrary face permutations

The adjacent generators and their signed translations are those of BallsOrder; the relation
below retains their vertex maps.

Signed row and vertex maps.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths WithLp
open scoped BigOperators RealInnerProductSpace

/-- An order relation remembers all three row indices, all twelve vertex
indices, and the signed translations, not just the three radii. -/
def OrderRel (p q : Fin 3 → Face → Point) : Prop :=
  ∃ π : Equiv.Perm (Fin 3), ∀ j, ∃ (e : ℝ) (t : Point) (τ : Equiv.Perm Face),
    |e|=1 ∧ ∀ i, q j i = e • p (π j) (τ i) + t

/-- Identity transport of all three charts. -/
theorem OrderRel.refl (p : Fin 3 → Face → Point) : OrderRel p p := by
  refine ⟨Equiv.refl _,fun _ => ⟨1,0,Equiv.refl _,by norm_num,?_⟩⟩
  intro i
  simp

/-- Composition keeps the semidirect-product translation. -/
theorem OrderRel.trans {p q s : Fin 3 → Face → Point} (h : OrderRel p q)
    (g : OrderRel q s) : OrderRel p s := by
  obtain ⟨π,hπ⟩ := h
  obtain ⟨κ,hκ⟩ := g
  refine ⟨κ.trans π,?_⟩
  intro j
  obtain ⟨a,t,τ,ha,H⟩ := hπ (κ j)
  obtain ⟨b,y,υ,hb,K⟩ := hκ j
  refine ⟨b*a,b • t+y,υ.trans τ,?_,?_⟩
  · rw [abs_mul,ha,hb,one_mul]
  · intro i
    rw [K,H,smul_add,smul_smul,add_assoc] ; rfl

/-- A swap of neighboring face labels: the three generators are checked
on the defining cumulative rows (BallsOrder, adjacent-swap calculation). -/
private theorem orderRel_generator (u : Face → Point) (hu : u 0+u 1+u 2+u 3=0)
    (i : Fin 3) : OrderRel (CumulativeOrders.cumulativeOrdersOfSteps u)
      (CumulativeOrders.cumulativeOrdersOfSteps (u ∘ Equiv.swap i.castSucc i.succ)) := by
  have hlast : u 3 = -(u 0 + u 1 + u 2) := eq_neg_of_add_eq_zero_right hu
  fin_cases i
  · change OrderRel (CumulativeOrders.cumulativeOrdersOfSteps u) (CumulativeOrders.cumulativeOrdersOfSteps (u ∘ Equiv.swap 0 1))
    refine ⟨Equiv.swap 0 1, ?_⟩
    intro j
    fin_cases j
    · exact ⟨-1, u 0 + u 1, Equiv.swap 0 2, by norm_num, by
        intro k
        fin_cases k <;> simp [CumulativeOrders.cumulativeOrdersOfSteps, CumulativeOrders.cumulativeOrders,
          Equiv.swap_apply_def, Matrix.cons_val] <;> abel⟩
    · refine ⟨-1, u 0 + u 1, Equiv.swap 0 2, by norm_num, ?_⟩
      intro k
      fin_cases k <;> simp [CumulativeOrders.cumulativeOrdersOfSteps, CumulativeOrders.cumulativeOrders,
        Equiv.swap_apply_def, Matrix.cons_val] <;> abel
    · refine ⟨-1, u 0 + u 1 + u 2, (Equiv.swap 0 3).trans (Equiv.swap 1 2),
        by norm_num, ?_⟩
      intro k
      fin_cases k <;> simp [CumulativeOrders.cumulativeOrdersOfSteps, CumulativeOrders.cumulativeOrders,
        Equiv.swap_apply_def, Matrix.cons_val] <;> abel
  · change OrderRel (CumulativeOrders.cumulativeOrdersOfSteps u) (CumulativeOrders.cumulativeOrdersOfSteps (u ∘ Equiv.swap 1 2))
    refine ⟨Equiv.swap 1 2, ?_⟩
    intro j
    fin_cases j
    · refine ⟨-1, u 0, (Equiv.swap 0 1).trans (Equiv.swap 2 3), by norm_num, ?_⟩
      intro k
      fin_cases k <;> simp [CumulativeOrders.cumulativeOrdersOfSteps, CumulativeOrders.cumulativeOrders,
        Equiv.swap_apply_def, Matrix.cons_val]
      abel
    · refine ⟨1, 0, Equiv.refl _, by norm_num, ?_⟩
      intro k
      fin_cases k <;> simp [CumulativeOrders.cumulativeOrdersOfSteps, CumulativeOrders.cumulativeOrders,
        Equiv.swap_apply_def, Matrix.cons_val]
      abel
    · refine ⟨1, 0, Equiv.refl _, by norm_num, ?_⟩
      intro k
      fin_cases k <;> simp [CumulativeOrders.cumulativeOrdersOfSteps, CumulativeOrders.cumulativeOrders,
        Equiv.swap_apply_def, Matrix.cons_val]
      abel
  · change OrderRel (CumulativeOrders.cumulativeOrdersOfSteps u) (CumulativeOrders.cumulativeOrdersOfSteps (u ∘ Equiv.swap 2 3))
    refine ⟨Equiv.swap 0 1, ?_⟩
    intro j
    fin_cases j
    · refine ⟨1, 0, Equiv.refl _, by norm_num, ?_⟩
      intro k
      fin_cases k <;> simp [CumulativeOrders.cumulativeOrdersOfSteps, CumulativeOrders.cumulativeOrders,
        Equiv.swap_apply_def, Matrix.cons_val, hlast]
    · refine ⟨1, 0, Equiv.refl _, by norm_num, ?_⟩
      intro k
      fin_cases k <;> simp [CumulativeOrders.cumulativeOrdersOfSteps, CumulativeOrders.cumulativeOrders,
        Equiv.swap_apply_def, Matrix.cons_val, hlast]
    · refine ⟨-1, u 0, (Equiv.swap 0 1).trans (Equiv.swap 2 3), by norm_num, ?_⟩
      intro k
      fin_cases k <;> simp [CumulativeOrders.cumulativeOrdersOfSteps, CumulativeOrders.cumulativeOrders,
        Equiv.swap_apply_def, Matrix.cons_val, hlast]
      abel

/-- Every face relabeling acts on the three arrays by explicit signed charts.
Induction on adjacent swaps, not enumeration of support configurations. -/
theorem orderRel_perm (u : Face → Point) (hu : u 0+u 1+u 2+u 3=0)
    (σ : Equiv.Perm Face) :
    OrderRel (CumulativeOrders.cumulativeOrdersOfSteps u) (CumulativeOrders.cumulativeOrdersOfSteps (u ∘ σ)) := by
  refine Submonoid.induction_of_closure_eq_top_right (M := Equiv.Perm Face)
    (motive := fun ρ => OrderRel (CumulativeOrders.cumulativeOrdersOfSteps u) (CumulativeOrders.cumulativeOrdersOfSteps (u ∘ ρ)))
    (Equiv.Perm.mclosure_swap_castSucc_succ 3) σ ?_ ?_
  · exact OrderRel.refl _
  · intro ρ _ hψ hρ
    obtain ⟨i,rfl⟩ := hψ
    apply hρ.trans (orderRel_generator (u ∘ ρ) ?_ i)
    simpa only [Fin.sum_univ_four, Function.comp_apply, hu] using Equiv.sum_comp ρ u

/-- Pull an arbitrary row back through a signed translation. Affine independence
is only required on the ORIGINAL row, where it is already proved. -/
theorem Row.reindexed_fields {p q : Face → Point} (h : Row p) (g : Row q)
    (ip : AffineIndependent ℝ p) (τ : Equiv.Perm Face) {e : ℝ} (t : Point)
    (he : |e|=1) (hq : ∀ i, q i=e • p (τ i)+t) :
    g.radius=h.radius ∧ g.weight=h.weight ∘ τ ∧
    ∀ i, ‖q i-mean q g.weight‖=‖p (τ i)-mean p h.weight‖ := by
  have hsq : e*e=1 := by
    have hh := congrArg (fun x:ℝ => x^2) he
    simpa [sq_abs,pow_two] using hh
  have back (i : Face) : p i=e • q (τ.symm i) + -(e • t) := by
    rw [hq,τ.apply_symm_apply,smul_add,smul_smul,hsq,one_smul]
    abel
  let g' := g.reindex τ.symm (-(e • t)) he back
  have eqw := h.weight_eq ip g'
  have hw : g.weight=h.weight ∘ τ := by
    funext i
    have := congrFun eqw (τ i)
    simpa [g',Row.reindex,Function.comp_apply] using this.symm
  refine ⟨g'.minimum.unique h.minimum, hw, ?_⟩
  intro i
  rw [hw]
  exact norm_reindex h τ t he hq i

/-- Full certificate transport for any independently chosen target array,
including losers, zeros and zero-weight contacts. -/
theorem chart_fields (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (g : ∀ k, Row (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k)) :
    ∃ π : Equiv.Perm (Fin 3), ∀ k, ∃ τ : Equiv.Perm Face,
      (g k).radius=(certificate v (π k)).radius ∧
      (g k).weight=(certificate v (π k)).weight ∘ τ ∧ ∀ i,
      ‖CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k i -
          mean (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k) (g k).weight‖ =
      ‖points v (π k) (τ i) - mean (points v (π k)) (certificate v (π k)).weight‖ := by
  have bal : steps v 0+steps v 1+steps v 2+steps v 3=0 := by
    have hb := congrArg (toLp 2) (AreaNormals.outward_balance v (Equiv.refl Face))
    simpa only [steps,Equiv.refl_apply,toLp_add,toLp_zero] using hb
  obtain ⟨π,H⟩ := orderRel_perm (steps v) bal σ
  refine ⟨π,?_⟩
  intro k
  obtain ⟨e,t,τ,he,hq⟩ := H k
  exact ⟨τ,(certificate v (π k)).reindexed_fields (g k)
    (points_affineIndependent v hv (π k)) τ t he hq⟩

end HearingTetrahedra.ContactTypes
